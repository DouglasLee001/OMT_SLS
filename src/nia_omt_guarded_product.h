#pragma once
#include "nia_omt_bound_polynomial.h"
// Standalone necessary source-bound relaxation. No model/optimality API.
#include <z3++.h>
#include <gmpxx.h>
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <functional>
#include <iomanip>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
#include <fcntl.h>
#include <sys/stat.h>
#include <unistd.h>

namespace nia {
struct OmtGuardedProductResult {
    bool applicable=false;
    z3::check_result answer=z3::unknown;
    uint64_t queries=0,cuts=0,monomials=0,pair_scans=0;
    double setup_seconds=0,generation_seconds=0,check_seconds=0,seconds=0;
    std::string reason,actual_query_smt2,certificate_json,query_path,certificate_path;
};
namespace guarded_product_detail {
struct Mapping {Monomial variables;std::string name;z3::expr symbol;Mapping(Monomial m,std::string n,z3::expr s):variables(std::move(m)),name(std::move(n)),symbol(std::move(s)){};};
inline std::vector<Mapping> mapping(z3::context& context,const Source& source,const Closure& closure,const Budget& budget){
    size_t prefix_id=0;std::string prefix;
    for(;;){budget.check();prefix="nia_guarded_product_"+std::to_string(prefix_id++)+"_";bool collision=false;for(const auto& variable:source.variables)if(variable.first.find(prefix)!=std::string::npos){collision=true;break;}if(!collision)break;}
    std::vector<Monomial> inventory(closure.inventory.begin(),closure.inventory.end());std::sort(inventory.begin(),inventory.end(),[](const auto& a,const auto& b){return a.size()!=b.size()?a.size()<b.size():a<b;});
    std::vector<Mapping> result;for(const auto& m:inventory){budget.check();auto name=prefix+std::to_string(result.size());result.emplace_back(m,name,context.real_const(name.c_str()));}return result;
}
inline z3::expr lift(z3::context& context,const Polynomial& poly,const std::map<Monomial,z3::expr>& symbols,const Budget& budget){
    z3::expr_vector terms(context);for(const auto& term:poly){budget.check();auto coefficient=context.real_val(term.second.get_str().c_str());terms.push_back(term.first.empty()?coefficient:coefficient*symbols.at(term.first));}return terms.empty()?context.real_val(0):z3::sum(terms);
}
inline z3::expr_vector build(z3::context& context,const z3::expr_vector& hard,const Source& source,const Polynomial& bound_poly,const Closure& closure,const std::vector<Mapping>& mappings,const Budget& budget){
    std::map<Monomial,z3::expr> symbols;for(const auto& m:mappings)symbols.emplace(m.variables,m.symbol);
    std::vector<z3::expr> atoms;Check check=[&](){budget.check();};for(const auto& atom:source.atoms){budget.check();atoms.push_back(atom.relation==Z3_OP_EQ?lift(context,atom.difference,symbols,budget)==context.real_val(0):lift(context,normalized(atom.relation,atom.difference,true,check),symbols,budget)>=context.real_val(0));}
    std::unordered_map<unsigned,z3::expr> booleans;
    for(const auto& node:source.order)if(node.is_bool()){
        budget.check();const auto id=node.id();const auto kind=node.decl().decl_kind();auto found=source.atom_ids.find(id);
        if(found!=source.atom_ids.end())booleans.emplace(id,atoms.at(found->second));
        else if(node.is_true()||node.is_false())booleans.emplace(id,node);
        else if(kind==Z3_OP_NOT)booleans.emplace(id,!booleans.at(node.arg(0).id()));
        else{z3::expr_vector children(context);for(unsigned i=0;i<node.num_args();++i)children.push_back(booleans.at(node.arg(i).id()));booleans.emplace(id,kind==Z3_OP_AND?z3::mk_and(children):z3::mk_or(children));}
    }
    const auto own=lift(context,bound_poly,symbols,budget)>=context.real_val(0);z3::expr_vector assertions(context);for(unsigned i=0;i<hard.size();++i)assertions.push_back(booleans.at(hard[i].id()));assertions.push_back(own);
    auto guard=[&](const Fact& fact){auto value=fact.atom==source.atoms.size()?own:atoms.at(fact.atom);return fact.positive?value:!value;};
    for(const auto& cut:closure.cuts){budget.check();const auto polynomial=lift(context,cut.product,symbols,budget);assertions.push_back(cut.equality?z3::implies(atoms.at(cut.atom),polynomial==context.real_val(0)):z3::implies(guard(closure.facts.at(cut.left))&&guard(closure.facts.at(cut.right)),polynomial>=context.real_val(0)));}
    return assertions;
}
inline void json_guard(std::ostringstream& out,const Budget& budget){budget.check();require(out.tellp()>=0&&static_cast<uint64_t>(out.tellp())<=max_artifact,"native certificate byte cap");}
inline std::string certificate(const z3::expr_vector& hard,const z3::expr& objective,bool minimize,const mpz_class& best,const Source& source,const Closure& closure,const std::vector<Mapping>& mappings,const OmtGuardedProductResult& result,const Budget& budget){
    std::ostringstream out;out<<"{\"schema\":\"native-source-guarded-product-bound-v1\",\"source_hard\":[";
    for(unsigned i=0;i<hard.size();++i){json_guard(out,budget);if(i)out<<',';out<<quoted(hard[i].to_string());}
    out<<"],\"original_objective\":"<<quoted(objective.to_string())<<",\"direction\":"<<quoted(minimize?"min":"max")<<",\"own_best\":"<<quoted(best.get_str())<<",\"used_integer_names\":[";
    bool first=true;for(const auto& variable:source.variables){json_guard(out,budget);if(!first)out<<',';first=false;out<<quoted(variable.first);}out<<"],\"used_bool_names\":[],\"monomials\":[";
    for(size_t i=0;i<mappings.size();++i){json_guard(out,budget);if(i)out<<',';out<<"{\"name\":"<<quoted(mappings[i].name)<<",\"variables\":[";for(size_t j=0;j<mappings[i].variables.size();++j){if(j)out<<',';out<<quoted(mappings[i].variables[j]);}out<<"]}";}
    out<<"],\"cuts\":[";
    auto fact=[&](size_t index){const auto& value=closure.facts.at(index);out<<"{\"atom\":"<<quoted(value.atom==source.atoms.size()?"@bound":source.atoms.at(value.atom).text)<<",\"polarity\":"<<(value.positive?"true":"false")<<'}';};
    for(size_t i=0;i<closure.cuts.size();++i){json_guard(out,budget);if(i)out<<',';const auto& cut=closure.cuts[i];if(cut.equality)out<<"{\"kind\":\"equality_times_variable\",\"atom\":"<<quoted(source.atoms.at(cut.atom).text)<<",\"variable\":"<<quoted(cut.variable)<<'}';else{out<<"{\"kind\":\"nonnegative_product\",\"left\":";fact(cut.left);out<<",\"right\":";fact(cut.right);out<<'}';}}
    out<<"],\"query_path\":"<<quoted(result.query_path)<<",\"actual_query_smt2\":"<<quoted(result.actual_query_smt2)<<",\"truncations\":[";
    for(size_t i=0;i<closure.truncations.size();++i){if(i)out<<',';out<<quoted(closure.truncations[i]);}out<<"]}";json_guard(out,budget);return out.str();
}
inline void remove_owned(const std::string& path,const struct stat& owned){struct stat current{};if(::lstat(path.c_str(),&current)==0&&current.st_dev==owned.st_dev&&current.st_ino==owned.st_ino)::unlink(path.c_str());}
inline void persist(const std::string& path,const std::string& text,const Budget& budget){
    budget.check();int fd=::open(path.c_str(),O_WRONLY|O_CREAT|O_EXCL,0600);if(fd<0)throw std::runtime_error("cannot create requested guarded-product artifact without overwrite");struct stat owned{};if(::fstat(fd,&owned)!=0){::close(fd);throw std::runtime_error("cannot identify guarded-product artifact");}
    try{size_t offset=0;while(offset<text.size()){budget.check();const auto n=::write(fd,text.data()+offset,std::min<size_t>(65536,text.size()-offset));if(n<=0)throw std::runtime_error("cannot write guarded-product artifact");offset+=static_cast<size_t>(n);}if(::close(fd)!=0){fd=-1;throw std::runtime_error("cannot finish guarded-product artifact");}fd=-1;budget.check();}
    catch(...){if(fd>=0)::close(fd);remove_owned(path,owned);throw;}
}
inline void verify_file(const std::string& path,const std::string& expected,const Budget& budget){
    budget.check();require(!std::filesystem::is_symlink(path),"guarded-product artifact became symlink");std::ifstream in(path,std::ios::binary);require(bool(in),"missing guarded-product artifact");char buffer[65536];size_t offset=0;
    while(in){budget.check();in.read(buffer,sizeof(buffer));const auto count=static_cast<size_t>(in.gcount());require(offset+count<=expected.size()&&expected.compare(offset,count,buffer,count)==0,"guarded-product artifact changed");offset+=count;}require(in.eof()&&offset==expected.size(),"guarded-product artifact incomplete");budget.check();
}
inline void reject_late(OmtGuardedProductResult& result,bool late){if(late){result.answer=z3::unknown;result.reason="guarded-product deadline reached";}}
inline void run(z3::context& context,const z3::expr_vector& hard,const z3::expr& objective,bool minimize,const std::string& exact_best,const std::string& artifact_stem,OmtGuardedProductResult& result,const Budget& budget){
    budget.check();require(&hard.ctx()==&context&&&objective.ctx()==&context,"original ASTs must share supplied context");require(objective.is_int(),"original objective must be Int");
    const auto best=decimal(exact_best,[&](){budget.check();});Source source(budget);source.parse(hard,objective);const auto own=bound(source.polynomials.at(objective.id()),minimize,best,[&](){budget.check();});result.applicable=true;
    const auto generation_began=Clock::now();auto closure=select(source,own,budget);result.generation_seconds=std::chrono::duration<double>(Clock::now()-generation_began).count();result.pair_scans=closure.pairs;
    auto mappings=mapping(context,source,closure,budget);auto assertions=build(context,hard,source,own,closure,mappings,budget);z3::solver query(context,"QF_LRA");query.add(assertions);budget.check();
    result.cuts=closure.cuts.size();result.monomials=mappings.size();result.actual_query_smt2="(set-logic QF_LRA)\n"+query.to_smt2();require(result.actual_query_smt2.size()<=max_artifact,"actual query byte cap");
    if(!artifact_stem.empty()){const auto stem=std::filesystem::absolute(artifact_stem).lexically_normal().string();result.query_path=stem+".smt2";result.certificate_path=stem+".json";}
    result.certificate_json=certificate(hard,objective,minimize,best,source,closure,mappings,result,budget);
    if(!artifact_stem.empty()){persist(result.query_path,result.actual_query_smt2,budget);persist(result.certificate_path,result.certificate_json,budget);}
    budget.check();const auto milliseconds=static_cast<unsigned>(std::max(1.,std::min(4294967294.,1000.*budget.remaining())));query.set("timeout",milliseconds);result.setup_seconds=budget.elapsed();++result.queries;const auto check_began=Clock::now();
    z3::check_result answer=z3::unknown;try{answer=query.check();result.check_seconds=std::chrono::duration<double>(Clock::now()-check_began).count();}catch(...){result.check_seconds=std::chrono::duration<double>(Clock::now()-check_began).count();throw;}
    budget.check();if(!artifact_stem.empty()){verify_file(result.query_path,result.actual_query_smt2,budget);verify_file(result.certificate_path,result.certificate_json,budget);}budget.check();
    result.reason=answer==z3::unsat?"necessary full-source relaxation UNSAT; incumbent feasibility is caller responsibility":answer==z3::sat?"Real monomial relaxation SAT only; no original model":query.reason_unknown();result.answer=answer;
}
} // namespace guarded_product_detail
// Uses full unchanged original ASTs. Finite allowance only. SAT never returns a
// source model. A valid original incumbent is separately required for A2.
inline OmtGuardedProductResult solve_omt_guarded_product(z3::context& context,const z3::expr_vector& full_original_hard,const z3::expr& original_objective,bool minimize,const std::string& exact_best,double seconds,const std::string& artifact_stem={}){
    using namespace guarded_product_detail;OmtGuardedProductResult result;Budget budget(seconds);
    try{require(std::isfinite(seconds)&&seconds>0&&seconds<=1200,"guarded-product requires finite seconds in(0,1200]");run(context,full_original_hard,original_objective,minimize,exact_best,artifact_stem,result,budget);}
    catch(const Expired&){result.answer=z3::unknown;result.reason="guarded-product deadline reached";}
    catch(const Unsupported& error){result.applicable=false;result.answer=z3::unknown;result.reason=error.what();}
    catch(const std::exception& error){result.answer=z3::unknown;result.reason=std::string("guarded-product error: ")+error.what();}
    catch(...){result.answer=z3::unknown;result.reason="guarded-product unknown error";}
    // run()'s solver, parser caches and GMP work arrays are destroyed before
    // this final check, so their cleanup cannot turn a late answer into UNSAT.
    result.seconds=budget.elapsed();if(std::isfinite(seconds)&&seconds>0)reject_late(result,!(budget.remaining()>0));return result;
}
} // namespace nia
