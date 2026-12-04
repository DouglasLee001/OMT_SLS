#include "nia_omt_bound_certificate.h"
#include "nia_omt_bound_polynomial.h"
#include "nia_omt_bound_quadratic.h"
#include "nia_omt_certificate_column_generation.h"
#include "nia_omt_certificate_quotient.h"
#include "nia_omt_certificate_terms.h"
#include "nia_omt_source_gram.h"
#include <algorithm>
#include <cmath>
#include <iomanip>
#include <limits>
#include <numeric>
#include <random>
#include <set>
#include <sstream>
#include <tuple>
#include <unordered_set>

namespace nia {
namespace {
namespace gp = guarded_product_detail;
namespace qd = bound_quadratic_detail;
namespace cq = certificate_quotient;
using Poly = gp::Polynomial;
using Mono = gp::Monomial;
using Point = std::map<std::string, std::string>;
using Premise = certificate_terms::Premise;
using Basis = certificate_terms::Basis;
using certificate_terms::poly_json;
using certificate_terms::strings_json;
using certificate_terms::basis_json;
constexpr size_t max_record = 4 * 1024 * 1024;
constexpr size_t max_terms = 4096;
constexpr unsigned generated_source_degree_limit = 3;
using Check = OmtBoundCertificate::Checkpoint;
struct CertificateCapacity : std::runtime_error { using std::runtime_error::runtime_error; };
void tick(const Check& check) { if (check) check(); }
std::string poly_key(const Poly& p) {
    return certificate_terms::polynomial_key(p);
}
std::string fingerprint(const std::vector<std::string>& values) {
    uint64_t value=UINT64_C(14695981039346656037);
    for(const auto& text:values){for(unsigned char c:text){value^=c;value*=UINT64_C(1099511628211);}value^=255;value*=UINT64_C(1099511628211);}
    std::ostringstream out;out<<std::hex<<std::setw(16)<<std::setfill('0')<<value;return out.str();
}
std::set<std::string> variables(const Poly& p) {
    std::set<std::string> out; for (const auto& t : p) out.insert(t.first.begin(), t.first.end()); return out;
}
mpz_class ceiling(const mpq_class& q) { mpz_class n; mpz_cdiv_q(n.get_mpz_t(),q.get_num_mpz_t(),q.get_den_mpz_t()); return n; }
mpz_class floor_value(const mpq_class& q) { mpz_class n; mpz_fdiv_q(n.get_mpz_t(),q.get_num_mpz_t(),q.get_den_mpz_t()); return n; }
bool evaluate(const Poly& p, const Point& point, mpq_class& answer) {
    answer=0;
    try {
        for (const auto& t : p) { mpq_class v=t.second;
            for (const auto& name : t.first) { auto at=point.find(name); if(at==point.end())return false; v*=qd::rational(at->second); qd::guard(v); }
            answer+=v; qd::guard(answer);
        }
        return true;
    } catch (const qd::Unsupported&) { return false; }
}
// Deliberately small bounded JSON reader. Duplicate keys, duplicate monomials,
// excessive depth and nonintegral indices are rejected, not silently repaired.
struct Json {
    char kind=0; std::string scalar; std::vector<Json> array; std::map<std::string,Json> object;
    const Json& at(const std::string& k) const { auto p=object.find(k);gp::require(kind=='o'&&p!=object.end(),"certificate JSON field missing");return p->second; }
    std::string str() const {gp::require(kind=='s',"certificate JSON string expected");return scalar;}
    size_t index() const {gp::require(kind=='n'&&!scalar.empty()&&scalar.size()<10,"certificate JSON index expected");size_t n=0;for(char c:scalar){gp::require(c>='0'&&c<='9',"certificate JSON index expected");n=n*10+size_t(c-'0');}return n;}
};
struct Reader {
    const std::string& input; size_t pos=0,nodes=0; Check check;
    void ws(){while(pos<input.size()&&(input[pos]==' '||input[pos]=='\n'||input[pos]=='\r'||input[pos]=='\t'))++pos;}
    void expect(char c){ws();gp::require(pos<input.size()&&input[pos++]==c,"malformed certificate JSON");}
    unsigned hex(){gp::require(pos+4<=input.size(),"invalid certificate Unicode");unsigned n=0;for(unsigned i=0;i<4;++i){char c=input[pos++];unsigned v=c>='0'&&c<='9'?unsigned(c-'0'):c>='a'&&c<='f'?unsigned(c-'a'+10):c>='A'&&c<='F'?unsigned(c-'A'+10):16;gp::require(v<16,"invalid certificate Unicode");n=n*16+v;}return n;}
    static void utf8(std::string& s,unsigned c){if(c<128)s.push_back(char(c));else if(c<2048){s.push_back(char(192|(c>>6)));s.push_back(char(128|(c&63)));}else if(c<65536){s.push_back(char(224|(c>>12)));s.push_back(char(128|((c>>6)&63)));s.push_back(char(128|(c&63)));}else{s.push_back(char(240|(c>>18)));s.push_back(char(128|((c>>12)&63)));s.push_back(char(128|((c>>6)&63)));s.push_back(char(128|(c&63)));}}
    std::string string(){expect('"');std::string s;while(pos<input.size()){tick(check);unsigned char c=input[pos++];if(c=='"')return s;gp::require(c>=32,"invalid certificate string");if(c!='\\'){s.push_back(char(c));continue;}gp::require(pos<input.size(),"invalid certificate escape");char e=input[pos++];if(e=='"'||e=='\\'||e=='/')s.push_back(e);else if(e=='n')s.push_back('\n');else if(e=='r')s.push_back('\r');else if(e=='t')s.push_back('\t');else if(e=='b')s.push_back('\b');else if(e=='f')s.push_back('\f');else if(e=='u'){unsigned code=hex();if(code>=0xd800&&code<=0xdbff){gp::require(pos+2<=input.size()&&input[pos++]=='\\'&&input[pos++]=='u',"invalid Unicode surrogate");unsigned tail=hex();gp::require(tail>=0xdc00&&tail<=0xdfff,"invalid Unicode surrogate");code=65536+(code-0xd800)*1024+tail-0xdc00;}else gp::require(code<0xdc00||code>0xdfff,"invalid Unicode surrogate");utf8(s,code);}else throw gp::Unsupported("invalid certificate escape");}throw gp::Unsupported("unterminated certificate string");}
    Json value(unsigned depth=0){tick(check);ws();gp::require(depth<32&&++nodes<200000&&pos<input.size(),"certificate JSON capacity");Json v;char c=input[pos];if(c=='"'){v.kind='s';v.scalar=string();return v;}if(c=='{'||c=='['){++pos;v.kind=c=='{'?'o':'a';ws();const char end=c=='{'?'}':']';if(pos<input.size()&&input[pos]==end){++pos;return v;}for(;;){if(c=='{'){auto key=string();expect(':');gp::require(v.object.emplace(key,value(depth+1)).second,"duplicate certificate JSON field");}else v.array.push_back(value(depth+1));ws();gp::require(pos<input.size(),"unterminated certificate JSON");if(input[pos++]==end)break;gp::require(input[pos-1]==',',"malformed certificate JSON separator");}return v;}v.kind='n';while(pos<input.size()&&input[pos]>='0'&&input[pos]<='9')v.scalar.push_back(input[pos++]);gp::require(!v.scalar.empty(),"unsupported certificate JSON value");return v;}
    Json parse(){gp::require(input.size()<=max_record,"certificate record cap");auto v=value();ws();gp::require(pos==input.size(),"trailing certificate JSON");return v;}
};
std::vector<std::string> read_strings(const Json& value){gp::require(value.kind=='a'&&value.array.size()<=8192,"certificate string array cap");std::vector<std::string> out;for(const auto&v:value.array)out.push_back(v.str());return out;}
unsigned record_source_degree_limit(const Json& record){
    auto at=record.object.find("source_degree_limit");
    // The old source fact table omitted cubic relations. Reconstruct that same
    // table for a legacy record rather than silently changing its vocabulary.
    if(at==record.object.end())return 2;
    gp::require(at->second.kind=='n'&&(at->second.scalar=="2"||at->second.scalar=="3"),"invalid certificate source degree limit");
    return at->second.scalar=="2"?2:3;
}
Poly read_poly(const Json& value,const Check& check){gp::require(value.kind=='a'&&value.array.size()<=4096,"certificate polynomial cap");Poly out;for(const auto&t:value.array){tick(check);auto monomial=read_strings(t.at("monomial"));gp::require(monomial.size()<=3&&std::is_sorted(monomial.begin(),monomial.end()),"invalid certificate monomial");auto coefficient=gp::decimal(t.at("coefficient").str(),check);gp::require(coefficient!=0&&out.emplace(monomial,coefficient).second,"noncanonical certificate polynomial");}return out;}
std::string json_text(const Json& value) {
    if(value.kind=='s')return gp::quoted(value.scalar);
    if(value.kind=='n')return value.scalar;
    std::ostringstream out;
    if(value.kind=='a'){out<<'[';for(size_t i=0;i<value.array.size();++i){if(i)out<<',';out<<json_text(value.array[i]);}out<<']';}
    else {gp::require(value.kind=='o',"invalid internal JSON kind");out<<'{';bool first=true;for(const auto&item:value.object){if(!first)out<<',';first=false;out<<gp::quoted(item.first)<<':'<<json_text(item.second);}out<<'}';}
    return out.str();
}
// The formula itself is always guaranteed. AND contributes the union of its
// children's guaranteed facts; OR contributes their intersection. Opaque and
// negative compound formulae contribute no naked arithmetic descendants.
struct CommonFacts {
    Check check;std::map<unsigned,std::vector<z3::expr>> cache;size_t scanned=0;
    explicit CommonFacts(const Check& value):check(value){}
    std::vector<z3::expr> get(const z3::expr& e,unsigned depth=0){
        tick(check);gp::require(depth<=256&&++scanned<=200000,"common-fact source capacity");auto old=cache.find(e.id());if(old!=cache.end())return old->second;
        std::vector<z3::expr> out{e};std::set<unsigned> ids{e.id()};
        if(e.is_app()&&e.decl().decl_kind()==Z3_OP_AND){for(auto child:e.args())for(auto fact:get(child,depth+1))if(ids.insert(fact.id()).second)out.push_back(fact);}
        else if(e.is_app()&&e.decl().decl_kind()==Z3_OP_OR&&e.num_args()){
            auto common=get(e.arg(0),depth+1);
            for(unsigned i=1;i<e.num_args()&&!common.empty();++i){std::set<unsigned> present;for(auto fact:get(e.arg(i),depth+1))present.insert(fact.id());common.erase(std::remove_if(common.begin(),common.end(),[&](const z3::expr&fact){return !present.count(fact.id());}),common.end());}
            for(auto fact:common)if(ids.insert(fact.id()).second)out.push_back(fact);
        }
        gp::require(out.size()<=8192,"common-fact inventory capacity");cache.emplace(e.id(),out);return out;
    }
};
struct Scope {
    Poly objective;
    std::vector<Premise> premises;
    std::map<std::string,z3::expr> symbols;
};
std::vector<size_t> unique_premises(const Scope&scope,const Check&check){
    std::vector<size_t>order;std::set<std::string>seen;
    for(size_t id=0;id<scope.premises.size();++id){check();const auto&p=scope.premises[id];
        if(seen.insert(std::string(p.equality?"e:":"n:")+poly_key(p.poly)).second)order.push_back(id);}
    return order;
}
struct DefinitionDependencies {
    std::map<std::string,unsigned> distance;
    std::set<size_t> definitions;
    std::vector<std::set<std::string>> premise_variables;
};
DefinitionDependencies definition_dependencies(const Scope&scope,const std::vector<size_t>&order,
        const std::vector<std::pair<std::string,unsigned>>&roots,const Check&check){
    DefinitionDependencies result;
    result.premise_variables.resize(scope.premises.size());
    std::map<std::string,std::vector<size_t>>neighbors;std::vector<std::string>agenda;
    for(const auto&root:roots)if(result.distance.emplace(root.first,root.second).second)agenda.push_back(root.first);
    for(size_t id:order){check();result.premise_variables[id]=variables(scope.premises[id].poly);
        if(scope.premises[id].equality)for(const auto&name:result.premise_variables[id])neighbors[name].push_back(id);}
    for(size_t next=0;next<agenda.size();++next){
        check();const auto name=agenda[next];const auto depth=result.distance.at(name);auto at=neighbors.find(name);if(at==neighbors.end())continue;
        for(size_t id:at->second){const auto&poly=scope.premises[id].poly;auto linear=poly.find(Mono{name});
            if(linear==poly.end()||linear->second==0)continue;
            bool isolated=true;for(const auto&term:poly){check();if(term.first!=Mono{name}&&std::find(term.first.begin(),term.first.end(),name)!=term.first.end()){isolated=false;break;}}
            if(!isolated)continue;result.definitions.insert(id);
            for(const auto&other:result.premise_variables[id])if(result.distance.emplace(other,depth+1).second)agenda.push_back(other);
        }
    }
    return result;
}
void merge_symbols(Scope& out,const gp::Source& source){for(const auto& item:source.variables){auto at=out.symbols.find(item.first);gp::require(at==out.symbols.end()||z3::eq(at->second,item.second),"ambiguous certificate source name");if(at==out.symbols.end())out.symbols.emplace(item.first,item.second);}}
Scope parse_scope(z3::context& c,const z3::expr_vector& hard,const z3::expr& objective,bool minimize,
                  const z3::expr_vector* region,const gp::Budget& budget,const Check& check,unsigned source_degree_limit){
    Scope out;z3::expr_vector empty(c);gp::Source objective_source(budget,source_degree_limit);objective_source.parse(empty,objective);merge_symbols(out,objective_source);
    out.objective=objective_source.polynomials.at(objective.id());if(!minimize)out.objective=gp::scale(out.objective,-1,check);
    CommonFacts facts(check);
    auto append=[&](const z3::expr_vector& list,const std::string& origin){for(unsigned i=0;i<list.size();++i)for(auto original:facts.get(list[i])){
        tick(check);auto e=original;bool positive=true;
        if(e.is_false()){gp::require(out.premises.size()<1024,"certificate premise cap");out.premises.push_back({e.to_string(),false,gp::constant(-1),origin,i});continue;}
        while(e.is_app()&&e.decl().decl_kind()==Z3_OP_NOT){positive=!positive;e=e.arg(0);}
        if(!e.is_app()||!gp::comparison(e.decl().decl_kind())||e.num_args()!=2||!e.arg(0).is_int()||!e.arg(1).is_int())continue;
        const auto relation=e.decl().decl_kind();if(relation==Z3_OP_EQ&&!positive)continue;
        try{z3::expr_vector one(c);one.push_back(e);gp::Source parsed(budget,source_degree_limit);parsed.parse(one,c.int_val(0));auto difference=parsed.atoms.front().difference;merge_symbols(out,parsed);Poly p=relation==Z3_OP_EQ?difference:gp::normalized(relation,difference,positive,check);gp::require(out.premises.size()<1024,"certificate premise cap");out.premises.push_back({original.to_string(),relation==Z3_OP_EQ,std::move(p),origin,i});}
        catch(const gp::Unsupported&){/* An unsupported guaranteed fact is not a premise. */}
    }};
    append(hard,"source_common");if(region)append(*region,"guard_common");
    return out;
}
bool nonnegative_atom_kind(const std::string& kind){
    return kind=="constant"||kind=="inequality"||kind=="affine_combination"||
           kind=="square"||kind=="integer_adjacent"||kind=="psd";
}
Poly checked_product_polynomial(const std::vector<Basis>& atoms,const Check& check){
    gp::require(atoms.size()==2||atoms.size()==3,"product requires two or three factors");
    size_t degree=0;
    for(const auto&atom:atoms){tick(check);gp::require(nonnegative_atom_kind(atom.kind)&&!atom.equality,"product factor must be an atomic nonnegative basis");degree+=gp::degree(atom.poly);}
    // Validate every raw degree before multiplying, even if an atom is zero.
    gp::require(degree<=3,"product factor degree sum exceeds three");
    Poly p=atoms.front().poly;
    for(size_t i=1;i<atoms.size();++i)p=gp::multiply(p,atoms[i].poly,check,3);
    return p;
}
Basis product_basis(const Scope& scope,const std::vector<size_t>& factors,const Check& check,bool list_record){
    gp::require(factors.size()==2||factors.size()==3,"product requires two or three factors");
    gp::require(!list_record||std::is_sorted(factors.begin(),factors.end()),"product factors must be nondecreasing");
    std::vector<Basis> atoms;
    for(size_t id:factors){tick(check);gp::require(id<scope.premises.size()&&!scope.premises[id].equality,"invalid nonnegative product premise");Basis atom;atom.kind="inequality";atom.premise=id;atom.poly=scope.premises[id].poly;atoms.push_back(std::move(atom));}
    Basis b;b.kind="product";b.poly=checked_product_polynomial(atoms,check);
    if(list_record)b.factors=factors;
    else{gp::require(factors.size()==2,"legacy product requires two factors");b.left=factors[0];b.right=factors[1];}
    return b;
}
Basis factor_product_basis(const std::vector<Basis>& atoms,const Check& check){
    gp::require(std::is_sorted(atoms.begin(),atoms.end(),[](const Basis&a,const Basis&b){return poly_key(a.poly)<poly_key(b.poly);}),"factor_terms must be in nondecreasing polynomial-key order");
    Basis b;b.kind="product";b.factor_terms=atoms;b.poly=checked_product_polynomial(atoms,check);return b;
}
Basis equality_multiple_basis(const Scope& scope,size_t premise,const Mono& multiplier,const Check& check){
    gp::require(premise<scope.premises.size()&&scope.premises[premise].equality,"nonzero premise used as equality");
    gp::require(multiplier.size()<=2&&std::is_sorted(multiplier.begin(),multiplier.end()),"invalid equality multiplier");
    for(const auto&name:multiplier){tick(check);gp::require(scope.symbols.count(name),"unknown multiplier variable");}
    gp::require(gp::degree(scope.premises[premise].poly)+multiplier.size()<=3,"equality multiple degree exceeds three");
    Basis b;b.kind="equality_multiple";b.equality=true;b.premise=premise;b.multiplier=multiplier;
    b.poly=multiplier.empty()?scope.premises[premise].poly:gp::multiply(scope.premises[premise].poly,Poly{{multiplier,1}},check,3);
    return b;
}
Poly adjacent(const Poly& form,const mpz_class& k,const Check& check){return gp::multiply(gp::add(form,gp::constant(-k),1,check),gp::add(form,gp::constant(mpz_class(-k-1)),1,check),check,2);}
Poly psd_plane(const Poly& q,const Point& point,const Check& check,qd::VerifiedSupportKernelCache& kernels){
    auto verified=kernels.get(q,check);gp::require(bool(verified),"invalid PSD certificate basis");
    std::vector<mpq_class> values;
    for(const auto&name:verified->variables()){auto at=point.find(name);gp::require(at!=point.end(),"missing PSD support coordinate");values.push_back(qd::rational(at->second));}
    return verified->plane(values,check).consequence;
}
Basis read_basis(const Json& value,const Scope& scope,const Check& check,qd::VerifiedSupportKernelCache& kernels,bool allow_product=true){
    Basis b;b.kind=value.at("kind").str();
    gp::require(!value.object.count("factor_terms")||b.kind=="product","factor_terms requires product kind");
    gp::require(!value.object.count("combination")||b.kind=="affine_combination","combination requires an affine basis");
    if(!allow_product){
        gp::require(nonnegative_atom_kind(b.kind),"recursive product or free equality factor forbidden");
        std::set<std::string> allowed{"kind","polynomial","coefficient"};
        if(b.kind=="inequality")allowed.insert("premise");
        if(b.kind=="affine_combination")allowed.insert("combination");
        if(b.kind=="square"||b.kind=="integer_adjacent")allowed.insert("form");
        if(b.kind=="integer_adjacent")allowed.insert("k");
        if(b.kind=="psd"){allowed.insert("quadratic");allowed.insert("point");}
        for(const auto&field:value.object)gp::require(allowed.count(field.first),"unsupported field in atomic product factor");
        auto coefficient=value.object.find("coefficient");
        if(coefficient!=value.object.end())gp::require((coefficient->second.kind=='s'||coefficient->second.kind=='n')&&coefficient->second.scalar=="1","product factor coefficient must be canonical unit1");
    }
    auto index=[&](const std::string& name){size_t i=value.at(name).index();gp::require(i<scope.premises.size(),"certificate premise index out of range");return i;};
    if(b.kind=="constant")b.poly=gp::constant(1);
    else if(b.kind=="inequality"){b.premise=index("premise");gp::require(!scope.premises[b.premise].equality,"equality used as nonnegative premise");b.poly=scope.premises[b.premise].poly;}
    else if(b.kind=="affine_combination"){
        const auto& combination=value.at("combination");
        gp::require(combination.kind=='a'&&!combination.array.empty()&&combination.array.size()<=scope.premises.size(),
                    "invalid affine combination size");
        certificate_terms::AffineWeights weights;
        for(const auto& entry:combination.array){
            tick(check);
            gp::require(entry.kind=='o'&&entry.object.size()==2&&entry.at("premise").kind=='n',"invalid affine combination entry");
            weights.emplace_back(entry.at("premise").index(),gp::decimal(entry.at("weight").str(),check));
        }
        b=certificate_terms::affine_combination(scope.premises,std::move(weights),check);
    }
    else if(b.kind=="equality_multiple")b=equality_multiple_basis(scope,index("premise"),read_strings(value.at("multiplier")),check);
    else if(b.kind=="product"){
        auto list=value.object.find("factors"),terms=value.object.find("factor_terms");
        if(terms!=value.object.end()){
            gp::require(list==value.object.end()&&!value.object.count("left")&&!value.object.count("right"),"ambiguous product factor encodings");
            gp::require(terms->second.kind=='a'&&(terms->second.array.size()==2||terms->second.array.size()==3),"factor_terms requires two or three atomic factors");
            std::vector<Basis> atoms;for(const auto&term:terms->second.array)atoms.push_back(read_basis(term,scope,check,kernels,false));
            b=factor_product_basis(atoms,check);
        }else if(list!=value.object.end()){
            gp::require(!value.object.count("left")&&!value.object.count("right"),"ambiguous product factor encodings");
            gp::require(list->second.kind=='a'&&(list->second.array.size()==2||list->second.array.size()==3),"product requires two or three factors");
            std::vector<size_t> factors;
            for(const auto& factor:list->second.array){auto id=factor.index();gp::require(factor.scalar=="0"||factor.scalar.front()!='0',"noncanonical product factor index");factors.push_back(id);}
            b=product_basis(scope,factors,check,true);
        }else b=product_basis(scope,{index("left"),index("right")},check,false);
    }
    else if(b.kind=="square"||b.kind=="integer_adjacent"){
        b.form=read_poly(value.at("form"),check);gp::require(gp::degree(b.form)<=1,"certificate affine form required");for(const auto& name:variables(b.form))gp::require(scope.symbols.count(name),"unknown form variable");
        if(b.kind=="square")b.poly=gp::multiply(b.form,b.form,check,2);else {b.k=gp::decimal(value.at("k").str(),check);b.poly=adjacent(b.form,b.k,check);}
    }else if(b.kind=="psd"){
        b.quadratic=read_poly(value.at("quadratic"),check);const auto& point=value.at("point");gp::require(point.kind=='o'&&point.object.size()<=64,"PSD point cap");for(const auto& p:point.object){gp::require(scope.symbols.count(p.first),"unknown PSD variable");b.point.emplace(p.first,qd::rational(p.second.str()).get_str());}b.poly=psd_plane(b.quadratic,b.point,check,kernels);
    }else throw gp::Unsupported("unknown certificate basis constructor");
    gp::require(b.poly==read_poly(value.at("polynomial"),check),"certificate basis expansion mismatch");b.vars=variables(b.poly);return b;
}
struct Interval {bool lo=false,hi=false;mpz_class lower=0,upper=0;};
bool axis_fact(const Premise& p,std::string& name,Interval& b){
    if(gp::degree(p.poly)>1)return false;mpz_class a=0,c=0;bool have=false;
    for(const auto&t:p.poly)if(t.first.empty())c=t.second;else {if(have)return false;name=t.first[0];a=t.second;have=true;}
    if(!have||a==0)return false;
    if(p.equality){mpz_class n=-c;if(!mpz_divisible_p(n.get_mpz_t(),a.get_mpz_t()))return false;b.lo=b.hi=true;b.lower=b.upper=n/a;return true;}
    mpz_class n=-c;if(a>0){b.lo=true;mpz_cdiv_q(b.lower.get_mpz_t(),n.get_mpz_t(),a.get_mpz_t());}
    else {b.hi=true;mpz_fdiv_q(b.upper.get_mpz_t(),n.get_mpz_t(),a.get_mpz_t());}return true;
}
} // namespace

struct OmtBoundCertificate::Impl {
    z3::context& context;z3::expr_vector hard;z3::expr objective;bool minimize;
    OmtBoundCertificateOptions options;
    mutable qd::VerifiedSupportKernelCache quadratic_kernels;
    std::vector<std::string> source_text;
    std::string last_certificate;
    std::string waiting_key, objective_syntax_failure;
    unsigned waiting_steps=0;
    bool objective_syntax_checked=false;
    explicit Impl(z3::context& c,const z3::expr_vector& h,const z3::expr& obj,bool min,const OmtBoundCertificateOptions& opt)
        :context(c),hard(c),objective(obj),minimize(min),options(opt),quadratic_kernels(opt.reuse&&opt.cache_verified_quadratics){
        if(&h.ctx()!=&c||&obj.ctx()!=&c||!obj.is_int())throw std::invalid_argument("certificate requires one context and integer objective");
        for(auto e:h){hard.push_back(e);source_text.push_back(e.to_string());}
        options.max_templates=std::min(options.max_templates,256u);
        options.max_candidates=std::min(options.max_candidates,options.backend==OmtCertificateBackend::source_gram?12288u:2048u);
        options.max_observations=std::min(options.max_observations,64u);
        if(options.backend==OmtCertificateBackend::source_gram){
            if(!OmtBoundCertificate::source_gram_available())throw std::invalid_argument("source Gram backend requires a public SoPlex build");
            if(options.selection!=OmtCertificateSelection::structural&&options.selection!=OmtCertificateSelection::trajectory)
                throw std::invalid_argument("source Gram backend requires structural or trajectory selection");
            if(options.catalog!=OmtCertificateCatalog::truncated)throw std::invalid_argument("source Gram uses its dynamic source catalog");
            if(!options.max_templates||!options.max_candidates)throw std::invalid_argument("source Gram caller capacities must be positive");
        }
    }
    std::vector<std::string> guards(const z3::expr_vector* region)const{std::vector<std::string> out;if(region){gp::require(&region->ctx()==&context,"certificate region context mismatch");for(auto e:*region)out.push_back(e.to_string());}return out;}
    z3::expr_vector parse_guards(const std::vector<std::string>& texts,const Check& check)const{
        z3::func_decl_vector decls(context);z3::sort_vector sorts(context);std::set<unsigned> seen,declared;std::vector<z3::expr> pending{objective};for(auto e:hard)pending.push_back(e);
        while(!pending.empty()){tick(check);auto e=pending.back();pending.pop_back();if(!seen.insert(e.id()).second||!e.is_app())continue;if(e.decl().decl_kind()==Z3_OP_UNINTERPRETED&&declared.insert(e.decl().id()).second)decls.push_back(e.decl());for(auto a:e.args())pending.push_back(a);}
        std::ostringstream input;for(const auto&t:texts){gp::require(t.size()<=65536,"certificate guard size cap");input<<"(assert "<<t<<")\n";}return context.parse_string(input.str().c_str(),sorts,decls);
    }
    bool guard_implied(const z3::expr_vector& stored,const z3::expr_vector* region,const gp::Budget& budget,const Check& check,unsigned source_degree_limit)const{
        if(stored.empty())return true;auto current=guards(region),old=guards(&stored);if(current==old)return true;
        const auto available=parse_scope(context,hard,objective,minimize,region,budget,check,source_degree_limit);
        std::set<std::string> literals;std::map<std::string,Interval> domains;
        for(const auto&p:available.premises){literals.insert(p.expression);std::string name;Interval b;if(axis_fact(p,name,b)){auto&d=domains[name];if(b.lo&&(!d.lo||b.lower>d.lower)){d.lo=true;d.lower=b.lower;}if(b.hi&&(!d.hi||b.upper<d.upper)){d.hi=true;d.upper=b.upper;}}}
        for(const auto&d:domains)if(d.second.lo&&d.second.hi&&d.second.lower>d.second.upper)return true;
        z3::expr_vector empty(context);auto wanted=parse_scope(context,empty,context.int_val(0),true,&stored,budget,check,source_degree_limit);
        // Arbitrary/unsupported stored guards must not disappear merely because
        // the premise collector ignored them. Each original guard must either
        // match an available literal or be a single recognized axis fact.
        for(auto e:stored){tick(check);if(literals.count(e.to_string()))continue;z3::expr_vector one(context);one.push_back(e);auto fact=parse_scope(context,empty,context.int_val(0),true,&one,budget,check,source_degree_limit);if(fact.premises.size()!=1||fact.premises[0].expression!=e.to_string())return false;std::string name;Interval b;if(!axis_fact(fact.premises[0],name,b))return false;auto at=domains.find(name);if(at==domains.end()||(b.lo&&(!at->second.lo||at->second.lower<b.lower))||(b.hi&&(!at->second.hi||at->second.upper>b.upper)))return false;}
        return true;
    }
    bool guaranteed(const z3::expr& formula,const z3::expr_vector* region,const Check& check)const{
        CommonFacts facts(check);for(auto root:hard)for(auto fact:facts.get(root))if(z3::eq(fact,formula))return true;
        if(region)for(auto root:*region)for(auto fact:facts.get(root))if(z3::eq(fact,formula))return true;return false;
    }
    std::unique_ptr<z3::expr> guaranteed_text(const std::string& text,const z3::expr_vector* region,const Check& check)const{
        // Resolve a recorded source formula to its original AST. Z3's pretty
        // printer may flatten associative Boolean nodes on a parse round trip;
        // reparsing must not silently change the split's branch structure.
        CommonFacts facts(check);for(auto root:hard)for(auto fact:facts.get(root))if(fact.to_string()==text)return std::make_unique<z3::expr>(fact);
        if(region)for(auto root:*region)for(auto fact:facts.get(root))if(fact.to_string()==text)return std::make_unique<z3::expr>(fact);return {};
    }
    bool verify_record(const std::string& text,const z3::expr_vector* region,const Check& check,
                       std::string* bound=nullptr,std::vector<std::string>* support=nullptr,
                       bool* infeasible=nullptr,unsigned depth=0)const{
        gp::require(!region || &region->ctx()==&context,"certificate region context mismatch");
        Reader reader{text,0,0,check};const auto record=reader.parse();
        const auto schema=record.at("schema").str();
        gp::require(schema=="omt-polynomial-bound-certificate-v2"||schema=="omt-polynomial-bound-cover-v2","certificate schema mismatch");
        const auto source_degree_limit=record_source_degree_limit(record);
        gp::require(read_strings(record.at("source_assertions"))==source_text&&record.at("objective").str()==objective.to_string()&&record.at("direction").str()==(minimize?"min":"max"),"certificate source identity mismatch");
        gp::Budget unlimited(std::numeric_limits<double>::infinity());const auto stored_text=read_strings(record.at("guard"));z3::expr_vector stored(context);
        if(stored_text==guards(region)){if(region)for(auto e:*region)stored.push_back(e);}else stored=parse_guards(stored_text,check);
        gp::require(guard_implied(stored,region,unlimited,check,source_degree_limit),"certificate guard not implied by current scope");
        if(schema=="omt-polynomial-bound-cover-v2"){
            z3::expr_vector empty(context);gp::Source objective_source(unlimited,source_degree_limit);objective_source.parse(empty,objective);
            gp::require(depth==0&&record.at("rule").str()=="or_cover","nested or malformed OR cover");
            auto original=guaranteed_text(record.at("split").str(),&stored,check);gp::require(bool(original),"cover split is not a guaranteed source formula");auto split=*original;
            gp::require(split.is_app()&&split.decl().decl_kind()==Z3_OP_OR&&split.num_args()>0,"cover split is not a guaranteed OR");
            const auto&children=record.at("children");gp::require(children.kind=='a'&&!children.array.empty()&&children.array.size()<=16,"incomplete or oversized OR cover");
            std::vector<std::string> expected_leaves,actual_leaves;
            auto flatten=[&](const z3::expr& formula,std::vector<std::string>&leaves){std::vector<z3::expr>pending{formula};while(!pending.empty()){tick(check);auto e=pending.back();pending.pop_back();if(e.is_app()&&e.decl().decl_kind()==Z3_OP_OR&&e.num_args()>0){for(unsigned n=e.num_args();n>0;--n)pending.push_back(e.arg(n-1));}else leaves.push_back(e.to_string());gp::require(leaves.size()+pending.size()<=8192,"OR flatten capacity");}};
            flatten(split,expected_leaves);
            bool all_conflict=true;mpq_class lower;std::set<std::string>used;
            for(size_t i=0;i<children.array.size();++i){tick(check);const auto&child=children.array[i];auto child_guard=read_strings(child.at("guard"));gp::require(child_guard.size()==stored_text.size()+1&&std::equal(stored_text.begin(),stored_text.end(),child_guard.begin()),"OR child guard prefix mismatch");gp::require(child.at("schema").str()=="omt-polynomial-bound-certificate-v2","OR child must be primitive");
                auto parsed=parse_guards({child_guard.back()},check);gp::require(parsed.size()==1,"invalid complete OR alternative");z3::expr alternative=parsed[0];std::vector<z3::expr>pending{split};
                while(!pending.empty()){auto e=pending.back();pending.pop_back();if(e.to_string()==child_guard.back()){alternative=e;break;}if(e.is_app()&&e.decl().decl_kind()==Z3_OP_OR)for(auto a:e.args())pending.push_back(a);}
                flatten(alternative,actual_leaves);
                z3::expr_vector child_region(context);for(auto e:stored)child_region.push_back(e);child_region.push_back(alternative);std::string child_lower;std::vector<std::string>child_support;bool conflict=false;
                verify_record(json_text(child),&child_region,check,&child_lower,&child_support,&conflict,depth+1);
                used.insert(child_support.begin(),child_support.end());if(!conflict){const auto value=qd::rational(child_lower);if(all_conflict||value<lower)lower=value;all_conflict=false;}
            }
            gp::require(actual_leaves==expected_leaves,"OR children omit, reorder or duplicate source alternatives");
            if(all_conflict)gp::require(record.at("normalized_lower_bound").str().empty()&&record.at("integer_lower_bound").str().empty(),"conflicting cover claims numeric bound");
            else gp::require(qd::rational(record.at("normalized_lower_bound").str())==lower&&record.at("integer_lower_bound").str()==ceiling(lower).get_str(),"cover minimum lower bound mismatch");
            if(infeasible)*infeasible=all_conflict;if(bound)*bound=all_conflict?std::string():lower.get_str();if(support)support->assign(used.begin(),used.end());return true;
        }
        const auto rule=record.at("rule").str();const bool conflict=rule=="conflict_leaf";gp::require(conflict||rule=="polynomial_bound","unknown primitive proof rule");
        const auto raw_scope=parse_scope(context,hard,objective,minimize,&stored,unlimited,check,source_degree_limit);auto scope=raw_scope;scope.premises.clear();
        const auto&premises=record.at("premises");gp::require(premises.kind=='a'&&premises.array.size()<=1024,"certificate premise inventory cap");
        for(const auto&p:premises.array){tick(check);const auto&origin=p.at("provenance");const auto kind=origin.at("kind").str();const auto index=origin.at("index").index();const auto poly=read_poly(p.at("polynomial"),check);bool found=false;
            for(const auto&candidate:raw_scope.premises)if(candidate.provenance_kind==kind&&candidate.provenance_index==index&&candidate.expression==p.at("expression").str()&&p.at("relation").str()==(candidate.equality?"eq":"ge")&&candidate.poly==poly){scope.premises.push_back(candidate);found=true;break;}
            gp::require(found,"certificate common-fact provenance mismatch");
        }
        mpq_class lower=0;
        if(conflict)gp::require(record.at("target").str()=="-1"&&record.at("normalized_lower_bound").str().empty()&&record.at("integer_lower_bound").str().empty(),"invalid conflict target or numeric claim");
        else {lower=qd::rational(record.at("normalized_lower_bound").str());gp::require(ceiling(lower).get_str()==record.at("integer_lower_bound").str(),"certificate ceiling mismatch");}
        const auto& terms=record.at("terms");gp::require(terms.kind=='a'&&terms.array.size()<=256,"certificate support cap");
        std::map<Mono,mpq_class> sum;std::set<std::string> used;
        for(const auto& term:terms.array){tick(check);auto b=read_basis(term,scope,check,quadratic_kernels);auto weight=qd::rational(term.at("coefficient").str());gp::require(weight!=0&&(b.equality||weight>0),"invalid certificate coefficient sign");for(const auto&t:b.poly){sum[t.first]+=weight*t.second;qd::guard(sum[t.first]);}used.insert(b.vars.begin(),b.vars.end());}
        if(conflict)sum[{}]+=1;else {for(const auto&t:scope.objective)sum[t.first]-=t.second;sum[{}]+=lower;}
        for(const auto&t:sum)gp::require(t.second==0,"certificate polynomial identity mismatch");
        if(infeasible)*infeasible=conflict;if(bound)*bound=conflict?std::string():lower.get_str();if(support)support->assign(used.begin(),used.end());return true;
    }
    std::vector<Basis> candidates(const Scope& scope,const OmtProofHandoffHints& hints,const Check& check,
                                  OmtBoundCertificateStats* stats=nullptr)const{
        // A language capacity must count distinct mathematical objects, not
        // repeated source syntax. Keep the first exact-source representative
        // as provenance; all certificate verification still uses original IDs.
        auto premise_order=unique_premises(scope,check);
        if(stats)stats->unique_premises=premise_order.size();
        const unsigned unrelated=std::numeric_limits<unsigned>::max();
        std::vector<std::pair<std::string,unsigned>> roots;
        const auto original_variables=variables(scope.objective);
        for(const auto&name:original_variables)roots.emplace_back(name,0);
        // A conditional proof must retain the facts that distinguish its
        // region. This structural context is shared by every selector.
        for(size_t id:premise_order)if(scope.premises[id].provenance_kind=="guard_common")for(const auto&name:variables(scope.premises[id].poly))roots.emplace_back(name,1);
        const auto dependencies=definition_dependencies(scope,premise_order,roots,check);
        const auto&distance=dependencies.distance;const auto&definitions=dependencies.definitions;const auto&premise_variables=dependencies.premise_variables;
        auto depth_of=[&](const std::string&name){auto at=distance.find(name);return at==distance.end()?unrelated:at->second;};
        auto direct_objective=[&](const Poly& p){
            // Preserve explicit scalar bounds on the whole objective before
            // unrelated rows, including quadratic objectives without an alias.
            mpq_class ratio;bool have=false;size_t nonconstant=0;
            for(const auto&t:scope.objective)if(!t.first.empty()){check();auto at=p.find(t.first);if(at==p.end())return false;mpq_class current(at->second,t.second);current.canonicalize();if(!have){ratio=current;have=true;}else if(current!=ratio)return false;++nonconstant;}
            if(!have||ratio==0)return false;size_t actual=0;for(const auto&t:p)if(!t.first.empty())++actual;return actual==nonconstant;
        };
        std::vector<bool> direct(scope.premises.size());std::vector<unsigned> premise_depth(scope.premises.size(),unrelated);
        for(size_t id:premise_order){direct[id]=direct_objective(scope.premises[id].poly);for(const auto&name:premise_variables[id])premise_depth[id]=std::min(premise_depth[id],depth_of(name));if(stats&&(direct[id]||definitions.count(id)))++stats->objective_anchors;}
        std::stable_sort(premise_order.begin(),premise_order.end(),[&](size_t a,size_t b){
            const auto rank=[&](size_t id){return std::make_tuple(direct[id]?0:1,premise_depth[id],definitions.count(id)?0:scope.premises[id].equality?1:2,scope.premises[id].poly.size(),id);};return rank(a)<rank(b);});
        std::vector<std::string> variable_order;for(const auto&v:scope.symbols)variable_order.push_back(v.first);
        std::stable_sort(variable_order.begin(),variable_order.end(),[&](const auto&a,const auto&b){return std::make_pair(depth_of(a),a)<std::make_pair(depth_of(b),b);});
        std::vector<std::vector<Basis>> categories(6);std::set<std::string> keys;
        auto put=[&](unsigned group,Basis b){tick(check);if(b.poly.empty())return;auto key=std::string(b.equality?"e:":"n:")+poly_key(b.poly);if(keys.insert(key).second){b.vars=variables(b.poly);categories[group].push_back(std::move(b));}};
        Basis constant;constant.kind="constant";constant.poly=gp::constant(1);put(0,std::move(constant));
        std::vector<size_t> inequalities,equalities;
        for(size_t i:premise_order){Basis b;if(scope.premises[i].equality)b=equality_multiple_basis(scope,i,{},check);else{b.premise=i;b.poly=scope.premises[i].poly;b.kind="inequality";}put(0,std::move(b));(scope.premises[i].equality?equalities:inequalities).push_back(i);}
        // Every policy receives this same candidate language and coordinate
        // bank. Only selecting a bounded subset below depends on the policy.
        std::vector<Point> points;std::set<std::string> point_keys;
        auto add_point=[&](const Point& input){if(points.size()>=24)return;Point point;try{for(const auto&p:input)if(scope.symbols.count(p.first))point.emplace(p.first,qd::rational(p.second).get_str());}catch(const qd::Unsupported&){return;}std::ostringstream key;for(const auto&p:point)key<<p.first.size()<<':'<<p.first<<p.second.size()<<':'<<p.second;if(point_keys.insert(key.str()).second)points.push_back(std::move(point));};
        // Availability selects one coordinate universe for every bank entry.
        // A partial source projection stays partial; native aliases and scalar
        // metadata cannot fill its missing original-source coordinates.
        auto source_point=[](const Point& native,const OmtProofSourceObservation& source)->const Point&{
            return source.status=="available"?source.values:native;
        };
        add_point({});add_point(source_point(hints.variable_values,hints.incumbent_source_observation));add_point(hints.relaxation_values);
        for(size_t i=0;i<std::max({hints.blocked_moves.size(),hints.support_points.size(),hints.repair_states.size()});++i){
            if(i<hints.blocked_moves.size()){const auto&frame=hints.blocked_moves[i];add_point(source_point(frame.values,frame.source_observation));}
            if(i<hints.repair_states.size()){const auto&frame=hints.repair_states[i];add_point(source_point(frame.values,frame.source_observation));}
            if(i<hints.support_points.size()){
                const auto& point=hints.support_points[i];bool duplicate=false;
                for(const auto& frame:hints.blocked_moves)if(point==frame.values){duplicate=true;break;}
                // A legacy copy of an observed raw boundary frame must not
                // reinsert its native partial point after choosing its source.
                if(!duplicate)add_point(point);
            }
        }
        std::vector<Poly> forms;std::set<std::string> form_keys;
        auto add_form=[&](const Poly& p,size_t capacity){if(forms.size()<capacity&&form_keys.insert(poly_key(p)).second)forms.push_back(p);};
        for(const auto&name:variable_order)add_form(Poly{{Mono{name},1}},128);
        for(size_t id:premise_order)if(gp::degree(scope.premises[id].poly)==1)add_form(scope.premises[id].poly,192);
        for(const auto&form:forms){tick(check);Basis square;square.kind="square";square.form=form;square.poly=gp::multiply(form,form,check,2);put(1,std::move(square));std::set<mpz_class> roots{0};for(const auto& point:points){mpq_class value;if(evaluate(form,point,value)){auto root=floor_value(value);roots.insert(root);roots.insert(mpz_class(root-1));}}for(const auto&root:roots){if(categories[2].size()>=1024)break;Basis b;b.kind="integer_adjacent";b.form=form;b.k=root;b.poly=adjacent(form,root,check);put(2,std::move(b));}}
        std::vector<std::pair<size_t,size_t>> products;size_t scans=0;
        for(size_t a=0;a<inequalities.size()&&scans<8192;++a)for(size_t b=a;b<inequalities.size()&&scans<8192;++b){check();++scans;auto l=inequalities[a],r=inequalities[b];if(gp::degree(scope.premises[l].poly)+gp::degree(scope.premises[r].poly)<=3)products.emplace_back(l,r);}
        std::stable_sort(products.begin(),products.end(),[&](const auto&a,const auto&b){auto rank=[&](const auto&p){const bool cross=scope.premises[p.first].provenance_kind!=scope.premises[p.second].provenance_kind;const auto degree=gp::degree(scope.premises[p.first].poly)+gp::degree(scope.premises[p.second].poly);return std::make_pair(cross?0:1,degree==3?0:1);};return rank(a)<rank(b);});
        size_t next_binary=0;
        for(;next_binary<products.size()&&categories[3].size()<512;++next_binary){const auto&pair=products[next_binary];put(3,product_basis(scope,{pair.first,pair.second},check,false));}
        // This old clip defines only the compatibility prefix and its equality
        // ranking. The common product language is extended below, after every
        // old category has kept its first exact-source representative.
        const size_t legacy_product_count=categories[3].size();size_t product_scans=scans;
        std::set<Mono> product_monomials;for(const auto&b:categories[3])for(const auto&t:b.poly)if(t.first.size()>=2)product_monomials.insert(t.first);
        struct EqMultiple{size_t premise;std::string variable;unsigned matched=0,missing=0;};std::vector<EqMultiple> multiples;scans=0;
        for(size_t id:equalities)if(gp::degree(scope.premises[id].poly)<3)for(const auto&name:variable_order){if(++scans>8192)break;check();EqMultiple choice{id,name};for(const auto&t:scope.premises[id].poly){auto m=t.first;m.push_back(name);std::sort(m.begin(),m.end());if(m.size()>=2){if(product_monomials.count(m))++choice.matched;else ++choice.missing;}}multiples.push_back(std::move(choice));}
        std::stable_sort(multiples.begin(),multiples.end(),[](const auto&a,const auto&b){return std::make_tuple(a.matched?0:1,a.missing,-int(a.matched))<std::make_tuple(b.matched?0:1,b.missing,-int(b.matched));});
        for(const auto&choice:multiples){if(categories[4].size()>=256)break;put(4,equality_multiple_basis(scope,choice.premise,{choice.variable},check));}
        const size_t legacy_equality_multiple_count=categories[4].size();size_t equality_scans=scans;
        std::vector<Poly> quadratics;if(gp::degree(scope.objective)==2)quadratics.push_back(scope.objective);
        for(size_t id:premise_order)if(gp::degree(scope.premises[id].poly)==2){quadratics.push_back(scope.premises[id].poly);quadratics.push_back(gp::scale(scope.premises[id].poly,-1,check));}
        std::set<std::string> seen_q;
        for(const auto&q:quadratics){tick(check);if(seen_q.size()>=24)break;qd::PsdQuadratic psd;if(!qd::exact_psd(q,psd,check)||!seen_q.insert(poly_key(psd.polynomial)).second)continue;for(const auto&point:points){if(categories[5].size()>=128)break;Basis b;b.kind="psd";b.quadratic=psd.polynomial;std::vector<mpq_class> coords;for(const auto&name:psd.variables){auto at=point.find(name);auto value=at==point.end()?mpq_class(0):qd::rational(at->second);b.point.emplace(name,value.get_str());coords.push_back(value);}b.poly=qd::support_plane(psd,coords,check).consequence;put(5,std::move(b));}}
        if(stats)stats->psd_forms=seen_q.size();
        // One product constructor and one common capacity cover the remaining
        // binary products and affine triples. Discovery scans are shared with
        // the original binary enumeration, and no premise is taken from an OR
        // branch unless that complete alternative is already the region guard.
        std::vector<Basis> extra_products;
        auto product_room=[&](){return legacy_product_count+extra_products.size()<4096;};
        auto append_product=[&](const std::vector<size_t>& factors,bool list_record){
            tick(check);auto b=product_basis(scope,factors,check,list_record);if(b.poly.empty())return;
            const auto key=std::string("n:")+poly_key(b.poly);
            if(keys.insert(key).second){b.vars=variables(b.poly);extra_products.push_back(std::move(b));}
        };
        for(;next_binary<products.size()&&product_room();++next_binary){const auto&pair=products[next_binary];append_product({pair.first,pair.second},false);}
        std::vector<size_t> affine;
        for(size_t id:inequalities)if(gp::degree(scope.premises[id].poly)==1)affine.push_back(id);
        std::sort(affine.begin(),affine.end());
        for(size_t a=0;a<affine.size()&&product_room()&&product_scans<8192;++a)
            for(size_t b=a;b<affine.size()&&product_room()&&product_scans<8192;++b)
                for(size_t c=b;c<affine.size()&&product_room()&&product_scans<8192;++c){tick(check);++product_scans;append_product({affine[a],affine[b],affine[c]},true);}
        // Complete the existing degree-three equality-module fragment without
        // changing old representatives or their interleaved catalog order.
        // Bare equalities stay in category0; the original category4 capacity
        // and its discovery allowance are shared by linear/quadratic multiples.
        std::vector<Basis> extra_equality_multiples;
        auto equality_room=[&](){return legacy_equality_multiple_count+extra_equality_multiples.size()<256;};
        for(size_t id:equalities)if(gp::degree(scope.premises[id].poly)==1)
            for(size_t a=0;a<variable_order.size()&&equality_room()&&equality_scans<8192;++a)
                for(size_t b=a;b<variable_order.size()&&equality_room()&&equality_scans<8192;++b){
                    tick(check);++equality_scans;Mono multiplier{variable_order[a],variable_order[b]};std::sort(multiplier.begin(),multiplier.end());
                    auto basis=equality_multiple_basis(scope,id,multiplier,check);if(basis.poly.empty())continue;
                    const auto key=std::string("e:")+poly_key(basis.poly);
                    if(keys.insert(key).second){basis.vars=variables(basis.poly);extra_equality_multiples.push_back(std::move(basis));}
                }
        // The controlled factory variant retains every column generated by
        // this same recipe. Its internal language limits remain explicit;
        // this is not a claim to enumerate all polynomial proofs of degree3.
        const size_t catalog_limit=options.catalog==OmtCertificateCatalog::complete_factory
            ?std::numeric_limits<size_t>::max():size_t(options.max_candidates);
        // Multiplication has one checked meaning for source facts and global
        // integer/PSD atoms. A source affine nonnegative factor may multiply
        // any certified quadratic atom. These products supply the localizing
        // constraints absent from an unweighted quadratic cone.
        //
        // Keep the old finite catalog as a prefix. New products use the SAME
        // 8192 discovery allowance, rather than a separate solver or allowance.
        // The old4096 clip applies to the retained source-product prefix; the
        // stronger language can contain up to8192 distinct products in total.
        std::vector<Basis> weighted_products;
        size_t old_count=extra_products.size()+extra_equality_multiples.size();
        for(const auto& group:categories)old_count+=group.size();
        if(old_count<catalog_limit){
            size_t round=0;bool have=true;
            while(have&&product_scans<8192){
                have=false;
                for(unsigned group:{1u,2u,5u}){
                    if(round>=categories[group].size())continue;
                    have=true;const auto& atom=categories[group][round];
                    if(gp::degree(atom.poly)!=2)continue;
                    for(size_t id:affine){
                        tick(check);if(product_scans>=8192)break;++product_scans;
                        Basis premise;premise.kind="inequality";premise.premise=id;premise.poly=scope.premises[id].poly;
                        std::vector<Basis> factors{std::move(premise),atom};
                        std::sort(factors.begin(),factors.end(),[](const Basis&a,const Basis&b){return poly_key(a.poly)<poly_key(b.poly);});
                        auto b=factor_product_basis(factors,check);if(b.poly.empty())continue;
                        const auto key=std::string("n:")+poly_key(b.poly);
                        if(keys.insert(key).second){b.vars=variables(b.poly);weighted_products.push_back(std::move(b));}
                    }
                }
                ++round;
            }
        }
        if(stats){stats->weighted_product_candidates_max=weighted_products.size();stats->product_discovery_scans_max=product_scans;
            stats->product_discovery_limit_reached=product_scans>=8192?1:0;}
        std::vector<Basis> out;for(size_t round=0;out.size()<catalog_limit;++round){bool found=false;for(auto&group:categories)if(round<group.size()&&out.size()<catalog_limit){out.push_back(std::move(group[round]));found=true;}if(!found)break;}
        for(auto& b:extra_products){if(out.size()>=catalog_limit)break;out.push_back(std::move(b));}
        for(auto& b:extra_equality_multiples){if(out.size()>=catalog_limit)break;out.push_back(std::move(b));}
        for(auto& b:weighted_products){if(out.size()>=catalog_limit)break;out.push_back(std::move(b));}
        return out;
    }
    enum class ConeGoal { closing, weak, conflict };
    struct Observation {
        Point coordinates;std::string origin,bank;bool complete=false;
        const OmtProofFrame* frame=nullptr;size_t legacy_order=0;std::string distinct_key;
        bool source_projected=false;
    };
    std::vector<Observation> observations(const Scope&scope,const std::vector<Basis>&pool,const OmtProofHandoffHints&hints,
                                          const mpz_class&incumbent,bool conflict,OmtBoundCertificateStats&stats,
                                          const Check&check)const{
        std::vector<Observation>eligible;std::set<std::string>required=variables(scope.objective);for(const auto&b:pool)required.insert(b.vars.begin(),b.vars.end());
        std::vector<const Point*>legacy_support;
        for(const auto&point:hints.support_points){bool duplicate=false;for(const auto&frame:hints.blocked_moves)if(point==frame.values){duplicate=true;break;}if(!duplicate)legacy_support.push_back(&point);}
        stats.boundary_available+=hints.blocked_moves.size()+legacy_support.size();stats.repair_available+=hints.repair_states.size();size_t order=0;
        for(const auto*bank:{&hints.blocked_moves,&hints.repair_states})for(const auto&f:*bank){
            if(f.source_observation.status=="available")++stats.source_observations_available;
            else{++stats.source_observations_unavailable;if(f.source_observation.status=="resource_exhausted")++stats.source_observations_resource_exhausted;}
        }
        auto add=[&](const Point&input,const std::string&origin,const std::string&bank,const OmtProofFrame*frame){
            // Availability selects a coordinate universe, never a source fact.
            // Missing original-p coordinates in an available projection remain
            // rejected; native raw objective/Bool metadata cannot fill them.
            const bool projected=frame&&frame->source_observation.status=="available";
            const Point&coordinates=projected?frame->source_observation.values:input;
            check();Point native;bool valid=true;for(const auto&name:required){auto at=coordinates.find(name);if(at==coordinates.end())continue;try{auto q=qd::rational(at->second);if(origin=="trajectory"&&q.get_den()!=1){valid=false;break;}native.emplace(name,q.get_str());}catch(const qd::Unsupported&){valid=false;break;}}
            mpq_class value;if(!valid||!evaluate(scope.objective,native,value)){++stats.observations_incomplete;if(projected)++stats.source_observations_incomplete;return;}
            const bool complete=native.size()==required.size();if(complete)++stats.observations_complete;else ++stats.observations_partial;
            // The source objective is independently evaluated here. Native
            // frame scalars and Boolean observations never substitute for it.
            if(!conflict&&value>mpq_class(incumbent-1)){++stats.observations_stale;return;}
            if(bank=="boundary")++stats.boundary_eligible;else if(bank=="repair")++stats.repair_eligible;
            if(origin=="trajectory"){if(projected)++stats.source_observations_eligible;else ++stats.native_observations_eligible;}
            if(origin=="trajectory"&&((options.observation_scope==OmtCertificateObservationScope::boundary&&bank!="boundary")||(options.observation_scope==OmtCertificateObservationScope::repair&&bank!="repair"))){++stats.observation_scope_filtered;return;}
            std::ostringstream key;key<<(projected?"source_projected;":"native;");for(const auto&v:coordinates)key<<'i'<<v.first.size()<<':'<<v.first<<v.second.size()<<':'<<v.second;
            if(frame)for(const auto&v:(projected?frame->source_observation.boolean_values:frame->boolean_values))key<<'b'<<v.first.size()<<':'<<v.first<<':'<<(v.second?1:0);
            eligible.push_back({std::move(native),origin,bank,complete,frame,order++,key.str(),projected});
        };
        if(options.selection==OmtCertificateSelection::trajectory){
            for(const auto&frame:hints.blocked_moves){++stats.blocked_moves;add(frame.values,"trajectory","boundary",&frame);}
            for(const auto*point:legacy_support)add(*point,"trajectory","boundary",nullptr);
            for(const auto&frame:hints.repair_states)add(frame.values,"trajectory","repair",&frame);
        }
        if(options.selection==OmtCertificateSelection::relaxation&&!hints.relaxation_values.empty())add(hints.relaxation_values,"relaxation","relaxation",nullptr);
        // V2 sequence is an actual capture order. V1 has no timestamp and
        // keeps its stable legacy order; no synthetic sequence is invented.
        std::stable_sort(eligible.begin(),eligible.end(),[](const Observation&a,const Observation&b){const bool am=a.frame&&a.frame->metadata_present,bm=b.frame&&b.frame->metadata_present;if(am!=bm)return am;if(am&&a.frame->sequence!=b.frame->sequence)return a.frame->sequence>b.frame->sequence;return a.legacy_order<b.legacy_order;});
        std::set<std::string>seen;std::vector<Observation>result;for(auto&point:eligible){check();if(!seen.insert(point.distinct_key).second)continue;if(result.size()>=options.max_observations){++stats.observation_capacity_dropped;continue;}if(point.bank=="boundary")++stats.boundary_selected;else if(point.bank=="repair")++stats.repair_selected;if(point.origin=="trajectory"){if(point.source_projected)++stats.source_observations_selected;else ++stats.native_observations_selected;}result.push_back(std::move(point));}
        return result;
    }
    std::vector<size_t> select(const std::vector<Basis>& pool,const Scope& scope,const Check& check)const{
        std::vector<size_t> order(pool.size());std::iota(order.begin(),order.end(),0);const auto objective_variables=variables(scope.objective);
        auto structural=[&](size_t id){const auto&b=pool[id];bool touches=false;for(const auto&v:b.vars)if(objective_variables.count(v)){touches=true;break;}return std::make_tuple(touches?0:1,(b.kind=="inequality"||b.kind=="equality_multiple")?0:1,b.poly.size(),gp::degree(b.poly),id);};
        std::stable_sort(order.begin(),order.end(),[&](size_t a,size_t b){return structural(a)<structural(b);});
        if(options.selection==OmtCertificateSelection::random){std::mt19937 random(options.seed);std::shuffle(order.begin(),order.end(),random);}
        return order;
    }
    using Functional=std::map<Mono,mpq_class>;
    // All objects here are rational values, owned by one source/guard plan.
    // Only one complete plan is retained at a time; failed construction is
    // never published. The original catalog and its IDs remain authoritative.
    struct QuotientFrame {
        std::vector<Mono> rows;
        std::map<Mono,size_t> row_ids;
        std::vector<size_t> equalities;
        cq::Factor factor;
        const std::vector<Basis>* pool_owner=nullptr;
        mutable std::vector<std::shared_ptr<const cq::Vector>> columns;
        mutable size_t retained_cells=0,retained_bytes=0,cached_columns=0;
        mutable bool projection_cache_saturated=false;
        size_t reserved_cells()const {return retained_cells-factor.retained_cells();}
        size_t reserved_bytes()const {return retained_bytes-factor.retained_bytes();}
        cq::Vector vector(const Poly& p,const Check& check)const {
            cq::Vector out;for(const auto&t:p){tick(check);auto at=row_ids.find(t.first);
                gp::require(at!=row_ids.end(),"quotient row missing from fixed source plan");
                if(t.second!=0)out.emplace(at->second,t.second);}return out;
        }
        Functional functional(const cq::Vector& w,const Check& check)const {
            Functional out;for(const auto&t:w){tick(check);gp::require(t.first<rows.size(),"invalid lifted quotient row");if(t.second!=0)out.emplace(rows[t.first],t.second);}return out;
        }
    };
    struct QuotientCache {const void* owner=nullptr;std::shared_ptr<const QuotientFrame> frame;};
    static void quotient_cache_metrics(const QuotientFrame& frame,OmtBoundCertificateStats& stats){
        stats.quotient_rows_max=std::max<uint64_t>(stats.quotient_rows_max,frame.rows.size());
        stats.quotient_rank_max=std::max<uint64_t>(stats.quotient_rank_max,frame.factor.rank());
        stats.quotient_equalities_max=std::max<uint64_t>(stats.quotient_equalities_max,frame.equalities.size());
        stats.quotient_cells_max=std::max<uint64_t>(stats.quotient_cells_max,frame.retained_cells);
        stats.quotient_bytes_max=std::max<uint64_t>(stats.quotient_bytes_max,frame.retained_bytes);
        stats.quotient_cached_columns_max=std::max<uint64_t>(stats.quotient_cached_columns_max,frame.cached_columns);
    }
    cq::Vector quotient_project(const QuotientFrame& frame,const Poly& polynomial,
                                 const Check& check,OmtBoundCertificateStats& stats)const{
        const auto began=gp::Clock::now();++stats.quotient_project_calls;
        auto elapsed=[&](){stats.quotient_project_microseconds+=uint64_t(std::chrono::duration<double>(gp::Clock::now()-began).count()*1000000);};
        try{
            auto result=frame.factor.project(frame.vector(polynomial,check),check,frame.reserved_cells(),frame.reserved_bytes());
            const auto bytes=cq::vector_storage_bytes(result);tick(check);
            stats.quotient_projected_cells_max=std::max<uint64_t>(stats.quotient_projected_cells_max,result.size());
            stats.quotient_projected_bytes_max=std::max<uint64_t>(stats.quotient_projected_bytes_max,bytes);
            elapsed();return result;
        }catch(const cq::Resource&e){elapsed();++stats.quotient_projection_failures;throw CertificateCapacity(std::string("quotient projection: ")+e.what());}
        catch(...){elapsed();++stats.quotient_projection_failures;throw;}
    }
    std::shared_ptr<const cq::Vector> quotient_column(const QuotientFrame& frame,
            const std::vector<Basis>& pool,size_t id,const Check& check,OmtBoundCertificateStats& stats)const{
        tick(check);gp::require(frame.pool_owner==&pool&&id<pool.size()&&!pool[id].equality,"quotient projection owner/column mismatch");
        if(frame.columns[id]){++stats.quotient_project_hits;quotient_cache_metrics(frame,stats);return frame.columns[id];}
        auto value=std::make_shared<const cq::Vector>(quotient_project(frame,pool[id].poly,check,stats));
        // A deterministic saturating memo, never a capacity-dependent language
        // restriction. Half the original kernel quota remains for helper work.
        const size_t bytes=cq::vector_storage_bytes(*value)+sizeof(cq::Vector)+128;
        constexpr size_t cache_cells=32768,cache_bytes=16*1024*1024;
        if(!frame.projection_cache_saturated&&frame.retained_cells<=cache_cells&&frame.retained_bytes<=cache_bytes&&
           value->size()<=cache_cells-frame.retained_cells&&bytes<=cache_bytes-frame.retained_bytes){
            frame.columns[id]=value;frame.retained_cells+=value->size();frame.retained_bytes+=bytes;++frame.cached_columns;
        }else{
            if(!frame.projection_cache_saturated){frame.projection_cache_saturated=true;++stats.quotient_cache_saturations;}
            ++stats.quotient_project_bypasses;
        }
        quotient_cache_metrics(frame,stats);tick(check);return value;
    }
    static void vector_add(cq::Vector& out,const cq::Vector& value,const mpq_class& scale,const Check& check){
        for(const auto&t:value){tick(check);mpq_class q=t.second*scale;qd::guard(q);
            auto at=out.find(t.first);if(at!=out.end()){q+=at->second;qd::guard(q);}
            if(q==0){if(at!=out.end())out.erase(at);}else out[t.first]=std::move(q);}
    }
    static mpq_class applied(const Functional&w,const Poly&p,const Check&check){mpq_class result=0;for(const auto&t:p){tick(check);auto at=w.find(t.first);if(at!=w.end()){result+=at->second*t.second;qd::guard(result);}}return result;}
    static mpq_class at_one(const Functional&w){auto at=w.find(Mono{});return at==w.end()?mpq_class(0):at->second;}
    bool verify_separator(const Functional&w,const std::vector<size_t>&active,const std::vector<Basis>&pool,
                          size_t constant,ConeGoal goal,const Poly&target,const Check&check)const{
        for(const auto&v:w)qd::guard(v.second);
        for(size_t id:active){auto value=applied(w,pool[id].poly,check);if(pool[id].equality||(goal==ConeGoal::weak&&id==constant)){if(value!=0)return false;}else if(value<0)return false;}
        const auto one=at_one(w),cost=applied(w,target,check);
        if(goal==ConeGoal::closing)return one>=0&&cost<=0&&one-cost==1;
        if(goal==ConeGoal::conflict)return one==1;
        return one==0&&cost==-1;
    }
    struct Separator {
        z3::check_result answer=z3::unknown;Functional values;std::string origin="generic_dual",reason;
        Point point,synthetic_completion;std::vector<std::string>unknown_variables;bool native_complete=false;const OmtProofFrame*frame=nullptr;std::string bank;
        bool source_projected=false;
    };
    Separator seed_separator(const Observation&point,const Scope&scope,const std::vector<Basis>&pool,
                             size_t constant,ConeGoal goal,const Poly&target,OmtBoundCertificateStats&stats,
                             const Check&check)const{
        Separator result;if(goal==ConeGoal::weak)return result;
        std::set<Mono>inventory{{}};for(const auto&b:pool)for(const auto&t:b.poly)inventory.insert(t.first);
        for(const auto&t:scope.objective)inventory.insert(t.first);for(const auto&t:target)inventory.insert(t.first);
        Point completed=point.coordinates;std::set<std::string>required=variables(scope.objective);for(const auto&b:pool)required.insert(b.vars.begin(),b.vars.end());
        for(const auto&name:required)if(!completed.count(name)){completed.emplace(name,"0");result.synthetic_completion.emplace(name,"0");result.unknown_variables.push_back(name);}
        mpq_class objective_value;gp::require(evaluate(scope.objective,point.coordinates,objective_value),"seed objective missing native coordinate");
        mpq_class cost;gp::require(evaluate(target,completed,cost),"seed completion target failure");
        if(goal==ConeGoal::closing&&cost>0){result.reason="observation above current strict target";return result;}
        const mpq_class denominator=goal==ConeGoal::closing?mpq_class(1)-cost:mpq_class(1);
        for(const auto&m:inventory){check();mpq_class value=1;for(const auto&name:m){auto at=completed.find(name);gp::require(at!=completed.end(),"seed completion coordinate missing");value*=qd::rational(at->second);qd::guard(value);}value/=denominator;if(value!=0)result.values.emplace(m,value);}
        ++stats.dual_verifications;const std::vector<size_t>no_active;
        if(!verify_separator(result.values,no_active,pool,constant,goal,target,check)){++stats.dual_verification_failures;result.reason="seed target normalization failed";return result;}
        result.answer=z3::sat;result.origin=point.origin;result.point=point.coordinates;result.native_complete=result.unknown_variables.empty();result.frame=point.frame;result.bank=point.bank;result.source_projected=point.source_projected;if(point.bank=="boundary")++stats.boundary_used;else if(point.bank=="repair")++stats.repair_used;if(point.origin=="trajectory"){if(point.source_projected)++stats.source_observations_used;else ++stats.native_observations_used;}
        if(result.native_complete)++stats.evaluation_separators;else ++stats.seed_zero_completed;
        return result;
    }
    z3::check_result support_check(z3::solver&solver,gp::Budget&budget,const Check&check,
                                  OmtBoundCertificateStats&stats,const std::string&key){
        if(key!=waiting_key){waiting_key=key;waiting_steps=0;}
        for(;;){check();const double step=std::ldexp(.25,int(std::min(waiting_steps,5u)));const double milliseconds=std::floor(1000*std::min(step,budget.remaining()));if(milliseconds<1)throw gp::Expired{};
            solver.set("timeout",unsigned(std::min(milliseconds,4294967294.)));++stats.support_checks;auto answer=solver.check();check();
            if(answer!=z3::unknown){waiting_steps=0;if(answer==z3::unsat)++stats.support_unsat;return answer;}
            ++stats.support_unknown;++stats.coefficient_unknown;++waiting_steps;if(waiting_steps>=6||budget.remaining()<=.25)return answer;++stats.coefficient_retries;
        }
    }
    z3::check_result linear_check(z3::solver&solver,gp::Budget&budget,const Check&check,
                                  OmtBoundCertificateStats&stats,bool dual,const std::string&key){
        if(key!=waiting_key){waiting_key=key;waiting_steps=0;}
        for(;;){tick(check);const double step=std::ldexp(.25,int(std::min(waiting_steps,5u)));const double milliseconds=std::floor(1000*std::min(step,budget.remaining()));if(milliseconds<1)throw gp::Expired{};solver.set("timeout",unsigned(std::min(milliseconds,4294967294.)));if(dual)++stats.dual_checks;else ++stats.coefficient_checks;auto answer=solver.check();tick(check);
            if(answer!=z3::unknown){waiting_steps=0;return answer;}++stats.coefficient_unknown;if(dual)++stats.dual_unknown;++waiting_steps;if(waiting_steps>=6||budget.remaining()<=.25)return answer;++stats.coefficient_retries;
        }
    }
    Separator generic_separator(const std::vector<size_t>&active,const std::vector<Basis>&pool,size_t constant,
                                 ConeGoal goal,const Poly&target,gp::Budget&budget,const Check&check,
                                 OmtBoundCertificateStats&stats,const std::string&key){
        Separator result;std::set<Mono>rows{{}};for(size_t id:active)for(const auto&t:pool[id].poly)rows.insert(t.first);for(const auto&t:target)rows.insert(t.first);if(rows.size()>4096)throw CertificateCapacity("restricted dual row capacity exhausted");
        z3::solver solver(context,"QF_LRA");solver.set("random_seed",0u);std::map<Mono,z3::expr>coefficients;size_t count=0;for(const auto&m:rows)coefficients.emplace(m,context.real_const(("omt_exact_dual_"+std::to_string(count++)).c_str()));
        auto dot=[&](const Poly&p){z3::expr sum=context.real_val(0);for(const auto&t:p){auto at=coefficients.find(t.first);if(at!=coefficients.end())sum=sum+context.real_val(t.second.get_str().c_str())*at->second;}return sum;};
        for(size_t id:active){auto value=dot(pool[id].poly);if(pool[id].equality||(goal==ConeGoal::weak&&id==constant))solver.add(value==0);else solver.add(value>=0);}
        auto one=coefficients.at(Mono{});auto cost=dot(target);
        if(goal==ConeGoal::closing){solver.add(one>=0);solver.add(cost<=0);solver.add(one-cost==1);}else if(goal==ConeGoal::conflict)solver.add(one==1);else {solver.add(one==0);solver.add(cost==-1);}
        result.answer=linear_check(solver,budget,check,stats,true,key);
        if(result.answer!=z3::sat){result.reason=result.answer==z3::unknown?solver.reason_unknown():"exact separating dual infeasible";return result;}
        auto model=solver.get_model();for(const auto&v:coefficients){tick(check);auto value=model.eval(v.second,true);gp::require(value.is_numeral(),"nonnumeral exact dual coordinate");auto q=qd::rational(Z3_get_numeral_string(context,value));if(q!=0)result.values.emplace(v.first,q);}
        ++stats.dual_verifications;if(!verify_separator(result.values,active,pool,constant,goal,target,check)){++stats.dual_verification_failures;result.answer=z3::unknown;result.reason="exact dual verification failed";result.values.clear();}
        return result;
    }
    struct RestrictedMasterResult {
        z3::check_result answer=z3::unknown;
        std::vector<mpq_class> weights;
        std::vector<size_t> expanded_support;
        std::vector<mpq_class> expanded_weights;
        mpq_class lower=0;
        std::string reason;
    };
    RestrictedMasterResult restricted_master(const std::vector<size_t>& selected,const std::vector<Basis>&pool,
            size_t constant,ConeGoal goal,const Poly&target,const mpz_class&normalized_best,
            gp::Budget&budget,const Check&check,OmtBoundCertificateStats&stats,const std::string&key){
        RestrictedMasterResult result;
        gp::require(!selected.empty()&&std::is_sorted(selected.begin(),selected.end())&&
                    std::adjacent_find(selected.begin(),selected.end())==selected.end()&&
                    selected.back()<pool.size()&&std::binary_search(selected.begin(),selected.end(),constant),
                    "invalid restricted master support");
        stats.selected_templates=selected.size();stats.restricted_master_variables_max=std::max<uint64_t>(stats.restricted_master_variables_max,selected.size());
        z3::solver solver(context,"QF_LRA");solver.set("random_seed",0u);
        std::vector<z3::expr>coefficients;size_t constant_position=0;std::set<Mono>rows{{}};
        for(const auto&t:target)rows.insert(t.first);
        for(size_t j=0;j<selected.size();++j){
            check();const size_t id=selected[j];coefficients.push_back(context.real_const(("omt_restricted_coefficient_"+std::to_string(j)).c_str()));
            if(id==constant)constant_position=j;
            if(id==constant&&goal==ConeGoal::closing)solver.add(coefficients.back()>0);
            else if(!(id==constant&&goal==ConeGoal::weak)&&!pool[id].equality)solver.add(coefficients.back()>=0);
            for(const auto&t:pool[id].poly)rows.insert(t.first);
        }
        if(rows.size()>4096)throw CertificateCapacity("restricted master row capacity exhausted");
        for(const auto&m:rows){check();z3::expr sum=context.real_val(0);
            for(size_t j=0;j<selected.size();++j){auto at=pool[selected[j]].poly.find(m);if(at!=pool[selected[j]].poly.end())sum=sum+coefficients[j]*context.real_val(at->second.get_str().c_str());}
            auto at=target.find(m);solver.add(sum==context.real_val(at==target.end()?"0":at->second.get_str().c_str()));
        }
        result.answer=linear_check(solver,budget,check,stats,false,key);
        if(result.answer!=z3::sat){if(result.answer==z3::unknown)result.reason=solver.reason_unknown();return result;}
        auto model=solver.get_model();for(const auto&coefficient:coefficients){check();auto value=model.eval(coefficient,true);
            gp::require(value.is_numeral(),"nonnumeral restricted coefficient");result.weights.push_back(qd::rational(Z3_get_numeral_string(context,value)));}
        // Both support selectors consume the same independently checked RMP.
        // Infeasibility still needs a separately verified separating functional.
        for(size_t j=0;j<selected.size();++j){const auto id=selected[j];const auto&weight=result.weights[j];
            if(id==constant&&goal==ConeGoal::closing)gp::require(weight>0,"nonpositive closing slack");
            else if(!(id==constant&&goal==ConeGoal::weak)&&!pool[id].equality)gp::require(weight>=0,"negative nonnegative-column coefficient");}
        for(const auto&m:rows){check();mpq_class sum=0;
            for(size_t j=0;j<selected.size();++j){auto at=pool[selected[j]].poly.find(m);if(at!=pool[selected[j]].poly.end()){sum+=result.weights[j]*at->second;qd::guard(sum);}}
            auto at=target.find(m);gp::require(sum==(at==target.end()?mpq_class(0):mpq_class(at->second)),"restricted master exact identity mismatch");}
        if(goal==ConeGoal::closing){const mpq_class epsilon=std::min(result.weights[constant_position],mpq_class(1));
            result.lower=mpq_class(normalized_best-1)+epsilon;result.weights[constant_position]-=epsilon;}
        else if(goal==ConeGoal::weak){result.lower=std::min(result.weights[constant_position],mpq_class(normalized_best));result.weights[constant_position]-=result.lower;}
        return result;
    }
    RestrictedMasterResult quotient_master(const std::vector<size_t>& active,const std::vector<Basis>& pool,
            const QuotientFrame& frame,size_t constant,ConeGoal goal,const Poly& target,
            const mpz_class& normalized_best,gp::Budget& budget,const Check& check,
            OmtBoundCertificateStats& stats,const std::string& key){
        RestrictedMasterResult result;std::vector<size_t> selected;
        for(size_t id:active){check();gp::require(id<pool.size(),"invalid quotient active column");if(!pool[id].equality)selected.push_back(id);}
        gp::require(std::binary_search(selected.begin(),selected.end(),constant),"quotient constant column missing");
        stats.selected_templates=selected.size();stats.restricted_master_variables_max=std::max<uint64_t>(stats.restricted_master_variables_max,selected.size());
        z3::solver solver(context,"QF_LRA");solver.set("random_seed",0u);std::vector<z3::expr> coefficients;size_t constant_position=0;
        std::map<size_t,z3::expr> sums;
        for(size_t j=0;j<selected.size();++j){check();const size_t id=selected[j];
            coefficients.push_back(context.real_const(("omt_quotient_coefficient_"+std::to_string(j)).c_str()));
            if(id==constant)constant_position=j;
            if(id==constant&&goal==ConeGoal::closing)solver.add(coefficients.back()>0);
            else if(!(id==constant&&goal==ConeGoal::weak))solver.add(coefficients.back()>=0);
            const auto projected=quotient_column(frame,pool,id,check,stats);
            for(const auto&t:*projected){check();auto at=sums.find(t.first);
                if(at==sums.end())at=sums.emplace(t.first,context.real_val(0)).first;
                at->second=at->second+coefficients.back()*context.real_val(t.second.get_str().c_str());}
        }
        {
            // Projected B vectors die at the end of each iteration unless
            // admitted to the bounded memo; only Z3 coefficient sums remain.
            const auto projected_target=quotient_project(frame,target,check,stats);
            for(const auto&t:projected_target)if(!sums.count(t.first))sums.emplace(t.first,context.real_val(0));
            for(const auto&row:sums){check();auto at=projected_target.find(row.first);
                solver.add(row.second==context.real_val(at==projected_target.end()?"0":at->second.get_str().c_str()));}
        }
        sums.clear();
        result.answer=linear_check(solver,budget,check,stats,false,key);
        if(result.answer!=z3::sat){if(result.answer==z3::unknown)result.reason=solver.reason_unknown();return result;}
        auto model=solver.get_model();std::vector<mpq_class> values;const auto original_target=frame.vector(target,check);
        auto residual=original_target;std::map<size_t,mpq_class> expanded;
        for(size_t j=0;j<selected.size();++j){check();const size_t id=selected[j];auto value=model.eval(coefficients[j],true);
            gp::require(value.is_numeral(),"nonnumeral quotient coefficient");auto q=qd::rational(Z3_get_numeral_string(context,value));
            if(id==constant&&goal==ConeGoal::closing)gp::require(q>0,"nonpositive quotient closing slack");
            else if(!(id==constant&&goal==ConeGoal::weak))gp::require(q>=0,"negative quotient cone coefficient");
            values.push_back(q);if(q!=0){expanded[id]=q;vector_add(residual,frame.vector(pool[id].poly,check),-q,check);}
        }
        // Recovery uses original column IDs. A zero quotient alone is never
        // accepted, including the inconsistent-equalities case Q(1)=0.
        cq::Vector beta;
        try{beta=frame.factor.recover(residual,check,frame.reserved_cells(),frame.reserved_bytes());}
        catch(const cq::Resource&e){++stats.quotient_recovery_failures;throw CertificateCapacity(std::string("quotient original-source recovery: ")+e.what());}
        catch(...){++stats.quotient_recovery_failures;throw;}
        for(const auto&t:beta){check();gp::require(t.first<frame.equalities.size(),"invalid recovered equality index");expanded[frame.equalities[t.first]]+=t.second;}
        cq::Vector identity;for(const auto&t:expanded){check();vector_add(identity,frame.vector(pool[t.first].poly,check),t.second,check);}
        gp::require(identity==original_target,"quotient original-space identity mismatch");
        const auto delta=values[constant_position];
        if(goal==ConeGoal::closing){const auto epsilon=std::min(delta,mpq_class(1));result.lower=mpq_class(normalized_best-1)+epsilon;expanded[constant]-=epsilon;}
        else if(goal==ConeGoal::weak){result.lower=std::min(delta,mpq_class(normalized_best));expanded[constant]-=result.lower;}
        result.weights.resize(active.size(),0);
        for(const auto&t:expanded)if(t.second!=0){result.expanded_support.push_back(t.first);result.expanded_weights.push_back(t.second);}
        // The generic CG loop requires one weight per active ID. Publication
        // instead uses the separately retained, fully recovered support.
        for(size_t j=0;j<active.size();++j){auto at=expanded.find(active[j]);if(at!=expanded.end())result.weights[j]=at->second;}
        return result;
    }
    Separator quotient_separator(const std::vector<size_t>& active,const std::vector<Basis>& pool,
            const QuotientFrame& frame,size_t constant,ConeGoal goal,const Poly& target,
            gp::Budget& budget,const Check& check,OmtBoundCertificateStats& stats,const std::string& key){
        Separator result;
        z3::solver solver(context,"QF_LRA");solver.set("random_seed",0u);std::map<size_t,z3::expr> coordinates;
        auto dot=[&](const cq::Vector& v){auto sum=context.real_val(0);for(const auto&t:v){tick(check);auto at=coordinates.find(t.first);
            if(at==coordinates.end())at=coordinates.emplace(t.first,context.real_const(("omt_quotient_dual_"+std::to_string(t.first)).c_str())).first;
            sum=sum+context.real_val(t.second.get_str().c_str())*at->second;}return sum;};
        for(size_t id:active)if(!pool[id].equality){const auto projected=quotient_column(frame,pool,id,check,stats);auto value=dot(*projected);
            if(goal==ConeGoal::weak&&id==constant)solver.add(value==0);else solver.add(value>=0);}
        // The coordinate domain is still exactly the union of nonzero free
        // rows in q(active B,target,1), with the same zero extension elsewhere.
        const auto one=dot(*quotient_column(frame,pool,constant,check,stats));
        const auto cost=dot(quotient_project(frame,target,check,stats));
        if(goal==ConeGoal::closing){solver.add(one>=0);solver.add(cost<=0);solver.add(one-cost==1);}
        else if(goal==ConeGoal::conflict)solver.add(one==1);
        else {solver.add(one==0);solver.add(cost==-1);}
        result.answer=linear_check(solver,budget,check,stats,true,key);
        if(result.answer!=z3::sat){result.reason=result.answer==z3::unknown?solver.reason_unknown():"quotient separator infeasible";return result;}
        cq::Vector z;auto model=solver.get_model();for(const auto&t:coordinates){check();auto value=model.eval(t.second,true);
            gp::require(value.is_numeral(),"nonnumeral quotient dual coordinate");auto q=qd::rational(Z3_get_numeral_string(context,value));if(q!=0)z.emplace(t.first,q);}
        try{result.values=frame.functional(frame.factor.lift(z,check,frame.reserved_cells(),frame.reserved_bytes()),check);}
        catch(const cq::Resource&e){++stats.quotient_lift_failures;throw CertificateCapacity(std::string("quotient dual lift: ")+e.what());}
        catch(...){++stats.quotient_lift_failures;throw;}
        result.origin="quotient_dual";
        ++stats.dual_verifications;bool valid=verify_separator(result.values,active,pool,constant,goal,target,check);
        for(size_t id:frame.equalities)if(applied(result.values,pool[id].poly,check)!=0)valid=false;
        if(!valid){++stats.dual_verification_failures;result.answer=z3::unknown;result.values.clear();result.reason="lifted quotient separator verification failed";}
        return result;
    }
    std::string record(const Scope& scope,const z3::expr_vector* region,const std::vector<Basis>& pool,const std::vector<size_t>& selected,const std::vector<mpq_class>& weights,const mpq_class& lower,bool conflict=false)const{
        gp::require(weights.size()==selected.size(),"certificate selected weight dimension");
        std::vector<certificate_terms::WeightedTerm> terms;
        for(size_t i=0;i<selected.size();++i)if(weights[i]!=0)terms.emplace_back(&pool.at(selected[i]),weights[i]);
        return certificate_terms::polynomial_record(source_text,objective.to_string(),minimize,guards(region),scope.premises,terms,lower,conflict,generated_source_degree_limit);
    }
    struct NodePlan {
        z3::expr_vector guard;Scope scope;std::vector<Basis> pool;
        std::vector<std::string> keys;std::string pool_fingerprint;
        OmtBoundCertificateStats language;
        std::shared_ptr<QuotientCache> quotient_cache;
        explicit NodePlan(z3::context& c):guard(c){}
    };
    std::shared_ptr<const QuotientFrame> quotient_frame(const NodePlan& node,const Check& check,
                                                       OmtBoundCertificateStats& stats)const {
        tick(check);
        if(node.quotient_cache&&node.quotient_cache->owner==&node&&node.quotient_cache->frame){
            ++stats.quotient_cache_hits;quotient_cache_metrics(*node.quotient_cache->frame,stats);return node.quotient_cache->frame;
        }
        if(node.quotient_cache){node.quotient_cache->frame.reset();node.quotient_cache->owner=nullptr;}
        const auto began=gp::Clock::now();
        auto elapsed=[&](){stats.quotient_build_microseconds+=uint64_t(std::chrono::duration<double>(gp::Clock::now()-began).count()*1000000);};
        try{
            auto frame=std::make_shared<QuotientFrame>();std::set<Mono> rows{{}};
            for(const auto&t:node.scope.objective)rows.insert(t.first);
            for(const auto&b:node.pool)for(const auto&t:b.poly){tick(check);rows.insert(t.first);}
            if(rows.size()>4096)throw CertificateCapacity("quotient source row capacity exhausted");
            frame->rows.assign(rows.begin(),rows.end());
            std::sort(frame->rows.begin(),frame->rows.end(),[](const Mono&a,const Mono&b){return a.size()!=b.size()?a.size()>b.size():a<b;});
            for(size_t i=0;i<frame->rows.size();++i)frame->row_ids.emplace(frame->rows[i],i);
            std::vector<cq::Vector> h;
            for(size_t i=0;i<node.pool.size();++i)if(node.pool[i].equality)frame->equalities.push_back(i);
            std::stable_sort(frame->equalities.begin(),frame->equalities.end(),[&](size_t a,size_t b){return node.pool[a].poly.size()<node.pool[b].poly.size();});
            for(size_t id:frame->equalities)h.push_back(frame->vector(node.pool[id].poly,check));
            try{frame->factor=cq::Factor::build(rows.size(),h,check);}
            catch(const cq::Resource&e){++stats.quotient_factor_failures;throw CertificateCapacity(std::string("quotient factor construction: ")+e.what());}
            catch(...){++stats.quotient_factor_failures;throw;}
            // Record a completed factor immediately, independently of later
            // memo/work failures. No complete projected B matrix is built.
            ++stats.quotient_factor_builds;
            stats.quotient_rows_max=std::max<uint64_t>(stats.quotient_rows_max,rows.size());
            stats.quotient_rank_max=std::max<uint64_t>(stats.quotient_rank_max,frame->factor.rank());
            stats.quotient_equalities_max=std::max<uint64_t>(stats.quotient_equalities_max,frame->equalities.size());
            std::vector<cq::Vector>().swap(h);
            frame->pool_owner=&node.pool;
            frame->retained_cells=frame->factor.retained_cells();
            frame->retained_bytes=frame->factor.retained_bytes()+sizeof(QuotientFrame)+
                node.pool.size()*sizeof(std::shared_ptr<const cq::Vector>)+2*frame->equalities.size()*sizeof(size_t);
            for(const auto&m:frame->rows){tick(check);frame->retained_bytes+=2*sizeof(Mono)+sizeof(size_t)+128;for(const auto&name:m)frame->retained_bytes+=2*(sizeof(std::string)+name.size()+1);}
            if(frame->retained_bytes>32*1024*1024)throw CertificateCapacity("quotient frame metadata capacity exhausted");
            frame->columns.resize(node.pool.size());
            if(frame->retained_cells>32768||frame->retained_bytes>16*1024*1024){frame->projection_cache_saturated=true;++stats.quotient_cache_saturations;}
            quotient_cache_metrics(*frame,stats);tick(check);++stats.quotient_builds;elapsed();
            if(node.quotient_cache){node.quotient_cache->owner=&node;node.quotient_cache->frame=frame;}
            return frame;
        }catch(...){elapsed();++stats.quotient_frame_failures;throw;}
    }
    std::unique_ptr<NodePlan> plan_node(const z3::expr_vector* region,const OmtProofHandoffHints& hints,
                                      const gp::Budget& budget,const Check& check,
                                      const std::shared_ptr<QuotientCache>& cache)const{
        auto plan=std::make_unique<NodePlan>(context);if(region)for(auto e:*region)plan->guard.push_back(e);
        plan->quotient_cache=cache;
        plan->scope=parse_scope(context,hard,objective,minimize,&plan->guard,budget,check,generated_source_degree_limit);
        plan->pool=candidates(plan->scope,hints,check,&plan->language);
        for(const auto&b:plan->pool)plan->keys.push_back(std::string(b.equality?"e:":"n:")+poly_key(b.poly));
        plan->pool_fingerprint=fingerprint(plan->keys);return plan;
    }
    std::unique_ptr<z3::expr> planned_split(const NodePlan& root,bool conflict,const Check& check)const{
        std::vector<std::pair<std::string,unsigned>>roots;for(const auto&name:variables(root.scope.objective))roots.emplace_back(name,0);
        const auto dependencies=definition_dependencies(root.scope,unique_premises(root.scope,check),roots,check);
        std::set<std::string>relevant;for(const auto&entry:dependencies.distance)relevant.insert(entry.first);
        CommonFacts facts(check);
        std::unique_ptr<z3::expr> best;size_t best_overlap=0;
        auto inspect=[&](const z3::expr& e){if(!e.is_app()||e.decl().decl_kind()!=Z3_OP_OR||!e.num_args()||e.num_args()>16)return;
            std::set<std::string> overlap;std::vector<z3::expr> pending{e};std::set<unsigned> seen;
            while(!pending.empty()){tick(check);auto term=pending.back();pending.pop_back();if(!seen.insert(term.id()).second||!term.is_app())continue;if(term.is_int()&&term.is_const()&&term.decl().decl_kind()==Z3_OP_UNINTERPRETED&&relevant.count(term.decl().name().str()))overlap.insert(term.decl().name().str());for(auto child:term.args())pending.push_back(child);}
            if(overlap.empty()&&!conflict)return;if(!best||overlap.size()>best_overlap||(overlap.size()==best_overlap&&e.num_args()<best->num_args())){best=std::make_unique<z3::expr>(e);best_overlap=overlap.size();}
        };
        for(auto e:hard)for(auto fact:facts.get(e))inspect(fact);for(auto e:root.guard)for(auto fact:facts.get(e))inspect(fact);return best;
    }
    static void accumulate(OmtBoundCertificateStats& to,const OmtBoundCertificateStats& from){
#define OMT_ADD_STAT(field) to.field+=from.field
        OMT_ADD_STAT(candidates);OMT_ADD_STAT(selected_templates);OMT_ADD_STAT(used_templates);OMT_ADD_STAT(coefficient_checks);OMT_ADD_STAT(coefficient_unknown);
        OMT_ADD_STAT(column_expansions);OMT_ADD_STAT(core_columns);OMT_ADD_STAT(coefficient_retries);OMT_ADD_STAT(syntax_cache_hits);
        OMT_ADD_STAT(unique_premises);OMT_ADD_STAT(objective_anchors);OMT_ADD_STAT(psd_forms);OMT_ADD_STAT(planned_regions);OMT_ADD_STAT(conflict_goals);OMT_ADD_STAT(verified_conflicts);OMT_ADD_STAT(cover_attempts);
        to.restricted_master_variables_max=std::max(to.restricted_master_variables_max,from.restricted_master_variables_max);
        OMT_ADD_STAT(dual_checks);OMT_ADD_STAT(dual_unknown);OMT_ADD_STAT(dual_verifications);OMT_ADD_STAT(dual_verification_failures);
        OMT_ADD_STAT(observations_partial);OMT_ADD_STAT(partial_lift_separators);OMT_ADD_STAT(evaluation_separators);OMT_ADD_STAT(observations_complete);OMT_ADD_STAT(observations_incomplete);OMT_ADD_STAT(observations_stale);OMT_ADD_STAT(observations_derived);
        OMT_ADD_STAT(priced_columns);OMT_ADD_STAT(no_eligible_columns);OMT_ADD_STAT(active_capacity_stops);
        OMT_ADD_STAT(support_checks);OMT_ADD_STAT(support_unknown);OMT_ADD_STAT(support_unsat);OMT_ADD_STAT(support_replacements);OMT_ADD_STAT(support_removed_columns);OMT_ADD_STAT(support_capacity_increases);
        OMT_ADD_STAT(support_cuts);OMT_ADD_STAT(seed_cuts);OMT_ADD_STAT(learned_cuts);OMT_ADD_STAT(duplicate_cuts);OMT_ADD_STAT(seed_zero_completed);
        OMT_ADD_STAT(boundary_available);OMT_ADD_STAT(repair_available);OMT_ADD_STAT(boundary_eligible);OMT_ADD_STAT(repair_eligible);OMT_ADD_STAT(boundary_selected);OMT_ADD_STAT(repair_selected);OMT_ADD_STAT(boundary_used);OMT_ADD_STAT(repair_used);OMT_ADD_STAT(observation_scope_filtered);OMT_ADD_STAT(observation_capacity_dropped);
        OMT_ADD_STAT(source_observations_available);OMT_ADD_STAT(source_observations_unavailable);OMT_ADD_STAT(source_observations_resource_exhausted);OMT_ADD_STAT(source_observations_incomplete);OMT_ADD_STAT(source_observations_eligible);OMT_ADD_STAT(source_observations_selected);OMT_ADD_STAT(source_observations_used);OMT_ADD_STAT(native_observations_eligible);OMT_ADD_STAT(native_observations_selected);OMT_ADD_STAT(native_observations_used);
        OMT_ADD_STAT(column_master_calls);OMT_ADD_STAT(column_pricing_calls);OMT_ADD_STAT(column_added);OMT_ADD_STAT(column_seed_sets);OMT_ADD_STAT(column_seed_duplicates);OMT_ADD_STAT(column_obstructions);
        to.weighted_product_candidates_max=std::max(to.weighted_product_candidates_max,from.weighted_product_candidates_max);
        to.product_discovery_scans_max=std::max(to.product_discovery_scans_max,from.product_discovery_scans_max);
        to.product_discovery_limit_reached=std::max(to.product_discovery_limit_reached,from.product_discovery_limit_reached);
        OMT_ADD_STAT(quotient_builds);OMT_ADD_STAT(quotient_cache_hits);OMT_ADD_STAT(quotient_build_microseconds);OMT_ADD_STAT(quotient_seed_covered);
        to.quotient_rows_max=std::max(to.quotient_rows_max,from.quotient_rows_max);
        to.quotient_rank_max=std::max(to.quotient_rank_max,from.quotient_rank_max);
        to.quotient_equalities_max=std::max(to.quotient_equalities_max,from.quotient_equalities_max);
        to.quotient_cells_max=std::max(to.quotient_cells_max,from.quotient_cells_max);
        OMT_ADD_STAT(quotient_factor_builds);OMT_ADD_STAT(quotient_project_calls);OMT_ADD_STAT(quotient_project_hits);OMT_ADD_STAT(quotient_project_bypasses);OMT_ADD_STAT(quotient_project_microseconds);OMT_ADD_STAT(quotient_cache_saturations);OMT_ADD_STAT(quotient_frame_failures);OMT_ADD_STAT(quotient_factor_failures);OMT_ADD_STAT(quotient_projection_failures);OMT_ADD_STAT(quotient_recovery_failures);OMT_ADD_STAT(quotient_lift_failures);
        to.quotient_bytes_max=std::max(to.quotient_bytes_max,from.quotient_bytes_max);
        to.quotient_cached_columns_max=std::max(to.quotient_cached_columns_max,from.quotient_cached_columns_max);
        to.quotient_projected_cells_max=std::max(to.quotient_projected_cells_max,from.quotient_projected_cells_max);
        to.quotient_projected_bytes_max=std::max(to.quotient_projected_bytes_max,from.quotient_projected_bytes_max);
        to.cut_size_max=std::max(to.cut_size_max,from.cut_size_max);
        OMT_ADD_STAT(blocked_moves);OMT_ADD_STAT(violated_premises);OMT_ADD_STAT(joint_violations);OMT_ADD_STAT(verifications);OMT_ADD_STAT(verification_failures);OMT_ADD_STAT(cache_hits);
        OMT_ADD_STAT(quadratic_kernel_checks);OMT_ADD_STAT(quadratic_kernel_hits);OMT_ADD_STAT(quadratic_kernel_bypasses);
        to.quadratic_kernel_entries_max=std::max(to.quadratic_kernel_entries_max,from.quadratic_kernel_entries_max);
        to.quadratic_kernel_cells_max=std::max(to.quadratic_kernel_cells_max,from.quadratic_kernel_cells_max);
        to.quadratic_kernel_bytes_max=std::max(to.quadratic_kernel_bytes_max,from.quadratic_kernel_bytes_max);
#undef OMT_ADD_STAT
    }
    std::string cover_record(const z3::expr_vector& region,const z3::expr& split,
                             const std::vector<OmtBoundCertificateResult>& children)const{
        bool all_conflict=true;mpq_class lower;
        for(const auto&child:children)if(!child.infeasible_region){auto value=qd::rational(child.normalized_lower_bound);if(all_conflict||value<lower)lower=value;all_conflict=false;}
        std::ostringstream out;out<<"{\"schema\":\"omt-polynomial-bound-cover-v2\",\"source_degree_limit\":"<<generated_source_degree_limit<<",\"rule\":\"or_cover\",\"source_assertions\":"<<strings_json(source_text)<<",\"objective\":"<<gp::quoted(objective.to_string())<<",\"direction\":"<<gp::quoted(minimize?"min":"max")<<",\"guard\":"<<strings_json(guards(&region))<<",\"split\":"<<gp::quoted(split.to_string())<<",\"normalized_lower_bound\":"<<gp::quoted(all_conflict?std::string():lower.get_str())<<",\"integer_lower_bound\":"<<gp::quoted(all_conflict?std::string():ceiling(lower).get_str())<<",\"children\":[";
        for(size_t i=0;i<children.size();++i){if(i)out<<',';out<<children[i].certificate_json;}out<<"]}";auto text=out.str();gp::require(text.size()<=max_record,"cover proof record cap");return text;
    }
    OmtBoundCertificateResult synthesize_primitive(const std::string&best,double seconds,const OmtProofHandoffHints&hints,const z3::expr_vector*region,const Check&external,const NodePlan&node,bool conflict){
        OmtBoundCertificateResult result;result.stats=node.language;if(conflict)++result.stats.conflict_goals;gp::Budget budget(seconds);auto check=[&](){tick(external);budget.check();};
        constexpr size_t trace_cap=1024*1024-4096;std::string trace_prefix;std::vector<std::string>trace_events;size_t trace_size=0;bool trace_truncated=false;
        auto indices=[](const std::vector<size_t>&ids){std::ostringstream out;out<<'[';for(size_t i=0;i<ids.size();++i){if(i)out<<',';out<<ids[i];}return out.str()+']';};
        auto point_json=[](const Point&point){std::ostringstream out;out<<'{';bool first=true;for(const auto&v:point){if(!first)out<<',';first=false;out<<gp::quoted(v.first)<<':'<<gp::quoted(v.second);}return out.str()+'}';};
        auto source_json=[&](const OmtProofSourceObservation&s){
            std::ostringstream out;out<<"{\"status\":"<<gp::quoted(s.status)<<",\"role\":"<<gp::quoted(s.role)<<",\"reason\":"<<gp::quoted(s.reason)
                <<",\"source_objective_available\":"<<(s.source_objective_available?"true":"false")<<",\"source_objective\":"<<gp::quoted(s.source_objective)
                <<",\"native_objective_available\":"<<(s.native_objective_available?"true":"false")<<",\"native_objective\":"<<gp::quoted(s.native_objective)
                <<",\"source_formula_checked\":"<<(s.source_formula_checked?"true":"false")<<",\"source_formula_satisfied\":"<<(s.source_formula_satisfied?"true":"false")
                <<",\"native_formula_checked\":"<<(s.native_formula_checked?"true":"false")<<",\"native_formula_satisfied\":"<<(s.native_formula_satisfied?"true":"false")
                <<",\"objective_agreement_checked\":"<<(s.objective_agreement_checked?"true":"false")<<",\"objective_agrees\":"<<(s.objective_agrees?"true":"false")<<",\"boolean_values\":{";
            bool first=true;for(const auto&v:s.boolean_values){check();if(!first)out<<',';first=false;out<<gp::quoted(v.first)<<':'<<(v.second?"true":"false");}out<<"},\"provenance\":{";
            first=true;for(const auto&p:s.provenance){check();if(!first)out<<',';first=false;out<<gp::quoted(p.first)<<":{\"method\":"<<gp::quoted(p.second.method)<<",\"native_name\":"<<gp::quoted(p.second.native_name)<<",\"native_binding_preserved\":"<<(p.second.native_binding_preserved?"true":"false")<<'}';}return out.str()+"}}";
        };
        auto trace_append=[&](std::string text){if(!options.record_pricing_trace||trace_truncated)return;if(trace_size+text.size()+128>trace_cap)trace_truncated=true;else{trace_size+=text.size()+1;trace_events.push_back(std::move(text));}};
        auto trace_finish=[&](){if(!options.record_pricing_trace)return;std::ostringstream out;if(trace_prefix.empty()){trace_truncated=true;out<<"{\"schema\":"<<gp::quoted(options.backend==OmtCertificateBackend::column_generation?"omt-column-generation-v1":"omt-support-ihs-v1")<<",\"events\":[";}else out<<trace_prefix;for(size_t i=0;i<trace_events.size();++i){if(i)out<<',';out<<trace_events[i];}out<<"],\"truncated\":"<<(trace_truncated?"true":"false")<<'}';result.pricing_trace_json=out.str();};
        try{
            gp::require(!std::isnan(seconds)&&seconds>0,"certificate requires positive allowance");check();const auto best_value=gp::decimal(best,check);const mpz_class normalized_best=minimize?best_value:mpz_class(-best_value);
            const auto&scope=node.scope;const auto&pool=node.pool;const auto&pool_keys=node.keys;result.stats.candidates=pool.size();result.candidate_pool_fingerprint=node.pool_fingerprint;
            gp::require(!pool.empty()&&(options.backend==OmtCertificateBackend::column_generation||options.max_templates>0),"empty certificate template selection");size_t constant=pool.size();for(size_t i=0;i<pool.size();++i)if(pool[i].kind=="constant"&&pool[i].poly==gp::constant(1)){constant=i;break;}gp::require(constant<pool.size(),"constant-one template missing from shared pool");
            auto points=observations(scope,pool,hints,normalized_best,conflict,result.stats,check);auto ranking=select(pool,scope,check);
            const bool column_generation=options.backend==OmtCertificateBackend::column_generation;
            std::shared_ptr<const QuotientFrame> quotient;
            if(column_generation&&std::any_of(pool.begin(),pool.end(),[](const Basis&b){return b.equality;})){
                quotient=quotient_frame(node,check,result.stats);
                // Equalities are implicit invariants of every restricted cone.
                // Keep their catalog IDs, without spending initial B slots.
                std::stable_partition(ranking.begin(),ranking.end(),[&](size_t id){return !pool[id].equality;});
            }
            const size_t selection_limit=column_generation?pool.size():std::min<size_t>(options.max_templates,pool.size());
            if(options.record_pricing_trace){
                std::ostringstream out;out<<"{\"schema\":"<<gp::quoted(column_generation?"omt-column-generation-v1":"omt-support-ihs-v1")<<",\"pool_fingerprint\":"<<gp::quoted(node.pool_fingerprint)<<",\"guard\":"<<strings_json(guards(region))<<",\"normalized_incumbent\":"<<gp::quoted(normalized_best.get_str())<<",\"objective_polynomial\":"<<poly_json(scope.objective)<<",\"constant_index\":"<<constant<<",\"template_capacity\":"<<selection_limit<<",\"capacity_policy\":"<<gp::quoted(column_generation?"monotone_catalog":"fixed_K")<<",\"observation_scope\":"<<gp::quoted(options.observation_scope==OmtCertificateObservationScope::boundary?"boundary":options.observation_scope==OmtCertificateObservationScope::repair?"repair":"combined")<<",\"observation_capacity\":"<<options.max_observations<<",\"columns\":[";
                for(size_t i=0;i<pool.size();++i){check();if(i)out<<',';out<<"{\"index\":"<<i<<",\"equality\":"<<(pool[i].equality?"true":"false")<<",\"polynomial\":"<<poly_json(pool[i].poly)<<'}';if(size_t(out.tellp())>trace_cap-128){trace_truncated=true;break;}}
                out<<"],\"events\":[";trace_prefix=out.str();trace_size=trace_prefix.size();if(trace_size>trace_cap-128){trace_prefix=std::string("{\"schema\":")+gp::quoted(column_generation?"omt-column-generation-v1":"omt-support-ihs-v1")+",\"events\":[";trace_size=trace_prefix.size();trace_truncated=true;}
            }
            ConeGoal goal=conflict?ConeGoal::conflict:ConeGoal::closing;bool found=false,oracle_unknown=false;mpq_class lower;std::vector<mpq_class>weights;std::vector<size_t>selected;
            for(;;){
                check();const char*goal_name=goal==ConeGoal::closing?"closing":goal==ConeGoal::weak?"weak":"conflict";
                const Poly target=goal==ConeGoal::conflict?gp::constant(-1):goal==ConeGoal::closing?gp::add(scope.objective,gp::constant(mpz_class(1-normalized_best)),1,check):scope.objective;
                if(column_generation){
                    std::vector<size_t> recovered_support;std::vector<mpq_class> recovered_weights;
                    auto key_for=[&](const std::vector<size_t>&active){std::ostringstream out;out<<node.pool_fingerprint<<'|'<<strings_json(guards(region))<<'|'<<normalized_best<<'|'<<goal_name;for(size_t id:active)out<<'|'<<id;return out.str();};
                    auto price=[&](const Separator&separator,bool seed,const std::vector<size_t>&active){
                        check();gp::require(verify_separator(separator.values,seed?std::vector<size_t>{}:active,pool,constant,goal,target,check),"column-generation exact functional verification failed");
                        std::vector<size_t>eligible;std::vector<mpq_class>prices;
                        for(size_t id=0;id<pool.size();++id){auto value=applied(separator.values,pool[id].poly,check);
                            if(quotient&&pool[id].equality)gp::require(value==0,"quotient functional does not annihilate a full-pool equality");
                            if(pool[id].equality?value!=0:value<0){eligible.push_back(id);prices.push_back(value);}}
                        for(size_t id:active)gp::require(!std::binary_search(eligible.begin(),eligible.end(),id),"column-generation price includes active column");
                        result.stats.priced_columns+=eligible.size();result.stats.cut_size_max=std::max<uint64_t>(result.stats.cut_size_max,eligible.size());
                        if(eligible.empty())++result.stats.no_eligible_columns;
                        if(options.record_pricing_trace&&!trace_truncated){std::ostringstream out;out<<"{\"event\":"<<gp::quoted(seed?"seed_columns":"price")<<",\"goal\":"<<gp::quoted(goal_name)<<",\"origin\":"<<gp::quoted(separator.origin)<<",\"failed_support\":"<<indices(active)<<",\"functional\":[";bool first=true;
                            for(const auto&v:separator.values){check();if(!first)out<<',';first=false;out<<"{\"monomial\":"<<strings_json(v.first)<<",\"value\":"<<gp::quoted(v.second.get_str())<<'}';}
                            out<<"],\"eligible\":[";for(size_t i=0;i<eligible.size();++i){if(i)out<<',';out<<"{\"index\":"<<eligible[i]<<",\"price\":"<<gp::quoted(prices[i].get_str())<<'}';}
                            out<<"],\"complete_pricing\":true,\"applied_as\":"<<gp::quoted(seed?"initial_columns":"separating_columns");
                            if(seed){out<<",\"observation\":{\"coordinate_space\":"<<gp::quoted(separator.source_projected?"source_projected":separator.origin=="relaxation"?"relaxation":"native")
                                <<",\"completion\":"<<gp::quoted(separator.source_projected?(separator.native_complete?"source_complete":"source_zero_completed"):(separator.native_complete?"native_complete":"native_zero_completed"))
                                <<','<<gp::quoted(separator.source_projected?"source_point":"native_point")<<':'<<point_json(separator.point)
                                <<",\"unknown_variables\":"<<strings_json(separator.unknown_variables)<<",\"synthetic_completion\":"<<point_json(separator.synthetic_completion);
                                if(separator.frame){const auto&f=*separator.frame;out<<",\"frame\":{\"bank\":"<<gp::quoted(separator.bank)<<",\"metadata_present\":"<<(f.metadata_present?"true":"false")<<",\"kind\":"<<gp::quoted(f.kind)<<",\"sequence\":"<<f.sequence<<",\"episode\":"<<f.episode<<",\"native_objective\":"<<gp::quoted(f.native_objective)<<",\"incumbent_at_capture\":"<<gp::quoted(f.incumbent_at_capture)<<",\"source_observation\":"<<source_json(f.source_observation)<<'}';}out<<'}';}
                            out<<'}';trace_append(out.str());}
                        return eligible;
                    };
                    OmtCertificateColumnGenerationOptions column_options(pool.size(),constant,ranking);
                    std::set<std::vector<size_t>>seed_keys;
                    if(goal!=ConeGoal::weak)for(const auto&point:points){check();auto separator=seed_separator(point,scope,pool,constant,goal,target,result.stats,check);
                        gp::require(separator.answer==z3::sat,"column-generation seed normalization failed");
                        // Such a seed's necessary support condition is already
                        // satisfied by an implicit H. Removing H from its cut
                        // would be unsound; it supplies no new B condition.
                        bool covered=false;if(quotient)for(size_t id:quotient->equalities)if(applied(separator.values,pool[id].poly,check)!=0){covered=true;break;}
                        if(covered){++result.stats.quotient_seed_covered;continue;}
                        auto eligible=price(separator,true,{});
                        if(!seed_keys.insert(eligible).second){++result.stats.column_seed_duplicates;continue;}
                        ++result.stats.column_seed_sets;column_options.seeds.push_back({true,std::move(eligible),"verified observation necessary support set"});}
                    OmtCertificateColumnGenerationCallbacks<mpq_class>callbacks;
                    callbacks.checkpoint=[&](){try{check();return true;}catch(const gp::Expired&){return false;}};
                    callbacks.master=[&](const std::vector<size_t>&active){OmtCertificateColumnMasterResult<mpq_class>answer;try{
                        auto master=quotient?quotient_master(active,pool,*quotient,constant,goal,target,normalized_best,budget,check,result.stats,key_for(active)+"|master"):
                            restricted_master(active,pool,constant,goal,target,normalized_best,budget,check,result.stats,key_for(active)+"|master");
                        if(options.record_pricing_trace){std::ostringstream out;out<<"{\"event\":\"master\",\"goal\":"<<gp::quoted(goal_name)<<",\"support\":"<<indices(active)<<",\"answer\":"<<gp::quoted(master.answer==z3::sat?"sat":master.answer==z3::unsat?"unsat":"unknown")<<'}';trace_append(out.str());}
                        answer.reason=master.reason;
                        if(master.answer==z3::sat){answer.status=OmtCertificateColumnMasterStatus::feasible;answer.weights=std::move(master.weights);lower=master.lower;
                            if(quotient){recovered_support=std::move(master.expanded_support);recovered_weights=std::move(master.expanded_weights);}}
                        else answer.status=master.answer==z3::unsat?OmtCertificateColumnMasterStatus::infeasible:OmtCertificateColumnMasterStatus::unknown;
                        return answer;
                        }catch(const gp::Expired&){answer.status=OmtCertificateColumnMasterStatus::resource;answer.reason="restricted master allowance exhausted";}
                        catch(const CertificateCapacity&e){answer.status=OmtCertificateColumnMasterStatus::resource;answer.reason=e.what();}
                        catch(const qd::Unsupported&){answer.status=OmtCertificateColumnMasterStatus::resource;answer.reason="restricted master exact rational capacity exhausted";}
                        catch(const cq::Resource&e){answer.status=OmtCertificateColumnMasterStatus::resource;answer.reason=e.what();}
                        return answer;};
                    callbacks.separate_and_price=[&](const std::vector<size_t>&active){OmtCertificateColumnPricingResult answer;try{
                        auto separator=quotient?quotient_separator(active,pool,*quotient,constant,goal,target,budget,check,result.stats,key_for(active)+"|dual"):
                            generic_separator(active,pool,constant,goal,target,budget,check,result.stats,key_for(active)+"|dual");
                        if(options.record_pricing_trace){std::ostringstream out;out<<"{\"event\":\"dual\",\"goal\":"<<gp::quoted(goal_name)<<",\"support\":"<<indices(active)<<",\"answer\":"<<gp::quoted(separator.answer==z3::sat?"sat":separator.answer==z3::unsat?"unsat":"unknown")<<'}';trace_append(out.str());}
                        if(separator.answer!=z3::sat){answer.reason="no verified exact separator: "+separator.reason;return answer;}
                        answer.eligible=price(separator,false,active);answer.status=OmtCertificateColumnPricingStatus::complete;
                        answer.reason=answer.eligible.empty()?"verified finite catalog cone obstruction":"verified complete pricing";return answer;
                        }catch(const gp::Expired&){answer.status=OmtCertificateColumnPricingStatus::resource;answer.reason="exact separator or full pricing allowance exhausted";}
                        catch(const CertificateCapacity&e){answer.status=OmtCertificateColumnPricingStatus::resource;answer.reason=e.what();}
                        catch(const qd::Unsupported&){answer.status=OmtCertificateColumnPricingStatus::resource;answer.reason="exact separator or pricing rational capacity exhausted";}
                        catch(const cq::Resource&e){answer.status=OmtCertificateColumnPricingStatus::resource;answer.reason=e.what();}
                        return answer;};
                    auto generated=run_omt_certificate_column_generation(column_options,callbacks);
                    selected=std::move(generated.active);result.stats.column_master_calls+=generated.master_calls;result.stats.column_pricing_calls+=generated.pricing_calls;
                    result.stats.column_added+=generated.added_columns;result.stats.column_expansions+=generated.added_columns;
                    if(generated.status==OmtCertificateColumnGenerationStatus::found){weights=std::move(generated.weights);found=true;
                        if(quotient){selected=std::move(recovered_support);weights=std::move(recovered_weights);}}
                    else if(generated.status==OmtCertificateColumnGenerationStatus::full_pool_obstruction){++result.stats.column_obstructions;result.reason=generated.reason;}
                    else {oracle_unknown=true;result.reason=generated.reason;if(generated.status==OmtCertificateColumnGenerationStatus::resource)result.resource_exhausted=true;}
                    if(found||oracle_unknown||goal!=ConeGoal::closing)break;
                    goal=ConeGoal::weak;continue;
                }
                const size_t capacity=selection_limit;std::vector<std::vector<size_t>>clauses;std::set<std::vector<size_t>>clause_keys;std::vector<size_t>previous_support;
                // This solver has only Boolean activation/cardinality formulas.
                // All learned clauses are goal-local and disappear on return.
                z3::solver support_solver(context);support_solver.set("random_seed",0u);std::map<size_t,z3::expr>activation;z3::expr_vector all_activation(context);
                for(size_t id:ranking){auto atom=context.bool_const((std::string("omt_support_")+goal_name+'_'+std::to_string(id)).c_str());activation.emplace(id,atom);all_activation.push_back(atom);}support_solver.add(activation.at(constant));
                if(options.record_pricing_trace){std::ostringstream out;out<<"{\"event\":\"goal\",\"goal\":"<<gp::quoted(goal_name)<<",\"initial_capacity\":"<<capacity<<'}';trace_append(out.str());}
                auto add_cut=[&](const Separator&separator,bool seed,const std::vector<size_t>&failed_support){
                    check();gp::require(verify_separator(separator.values,seed?std::vector<size_t>{}:failed_support,pool,constant,goal,target,check),"support cut exact verification failed");
                    std::vector<size_t>eligible;std::vector<mpq_class>prices;for(size_t id=0;id<pool.size();++id){auto price=applied(separator.values,pool[id].poly,check);if(pool[id].equality?price!=0:price<0){eligible.push_back(id);prices.push_back(price);}}
                    result.stats.priced_columns+=eligible.size();result.stats.cut_size_max=std::max<uint64_t>(result.stats.cut_size_max,eligible.size());
                    for(size_t id:failed_support)gp::require(!std::binary_search(eligible.begin(),eligible.end(),id),"learned support cut does not exclude failed support");
                    const bool duplicate=!eligible.empty()&&clause_keys.count(eligible);const char*disposition=eligible.empty()?"empty":duplicate?"duplicate":"added";
                    if(options.record_pricing_trace&&!trace_truncated){
                        std::ostringstream out;out<<"{\"event\":\"cut\",\"goal\":"<<gp::quoted(goal_name)<<",\"kind\":"<<gp::quoted(seed?"seed":"learned")<<",\"origin\":"<<gp::quoted(separator.origin)<<",\"failed_support\":"<<indices(failed_support)<<",\"functional\":[";bool first=true;
                        for(const auto&v:separator.values){check();if(!first)out<<',';first=false;out<<"{\"monomial\":"<<strings_json(v.first)<<",\"value\":"<<gp::quoted(v.second.get_str())<<'}';}
                        out<<"],\"eligible\":[";for(size_t i=0;i<eligible.size();++i){if(i)out<<',';out<<"{\"index\":"<<eligible[i]<<",\"price\":"<<gp::quoted(prices[i].get_str())<<'}';}out<<"],\"clause\":"<<indices(eligible)<<",\"disposition\":"<<gp::quoted(disposition);
                        if(seed){out<<",\"observation\":{\"coordinate_space\":"<<gp::quoted(separator.source_projected?"source_projected":separator.origin=="relaxation"?"relaxation":"native")
                            <<",\"completion\":"<<gp::quoted(separator.source_projected?(separator.native_complete?"source_complete":"source_zero_completed"):(separator.native_complete?"native_complete":"native_zero_completed"))
                            <<(separator.source_projected?",\"source_point\":":",\"native_point\":")<<point_json(separator.point)<<",\"unknown_variables\":"<<strings_json(separator.unknown_variables)<<",\"synthetic_completion\":"<<point_json(separator.synthetic_completion);
                            if(separator.origin=="trajectory"){out<<",\"frame\":{\"bank\":"<<gp::quoted(separator.bank)<<",\"metadata_present\":"<<(separator.frame&&separator.frame->metadata_present?"true":"false");if(separator.frame&&separator.frame->metadata_present){const auto&f=*separator.frame;out<<",\"kind\":"<<gp::quoted(f.kind)<<",\"sequence\":"<<f.sequence<<",\"episode\":"<<f.episode<<",\"native_objective\":"<<gp::quoted(f.native_objective)<<",\"incumbent_at_capture\":"<<gp::quoted(f.incumbent_at_capture)<<",\"native_boolean_values\":{";bool first_bool=true;for(const auto&v:f.boolean_values){if(!first_bool)out<<',';first_bool=false;out<<gp::quoted(v.first)<<':'<<(v.second?"true":"false");}out<<'}';}if(separator.frame)out<<",\"source_observation\":"<<source_json(separator.frame->source_observation);out<<'}';}out<<'}';}
                        out<<'}';trace_append(out.str());
                    }
                    if(eligible.empty()){++result.stats.no_eligible_columns;result.reason="finite full template cone has no identity for this goal";return false;}
                    if(duplicate){++result.stats.duplicate_cuts;gp::require(seed,"repeated non-progressing learned support cut");return true;}
                    clause_keys.insert(eligible);clauses.push_back(eligible);z3::expr_vector literals(context);for(size_t id:eligible)literals.push_back(activation.at(id));support_solver.add(z3::mk_or(literals));
                    ++result.stats.support_cuts;if(seed)++result.stats.seed_cuts;else ++result.stats.learned_cuts;return true;
                };
                bool goal_exhausted=false;
                // Seeds are necessary support conditions, not assertions about
                // source satisfiability and not separators of a current model.
                if(goal!=ConeGoal::weak)for(const auto&point:points){check();auto seed=seed_separator(point,scope,pool,constant,goal,target,result.stats,check);gp::require(seed.answer==z3::sat,"observation seed target verification failed");if(!add_cut(seed,true,{})){goal_exhausted=true;break;}}
                while(!goal_exhausted){
                    check();std::ostringstream support_key;support_key<<node.pool_fingerprint<<'|'<<strings_json(guards(region))<<'|'<<normalized_best<<'|'<<goal_name<<"|support|"<<capacity<<'|'<<clauses.size();
                    support_solver.push();support_solver.add(z3::atmost(all_activation,unsigned(capacity)));auto boolean_answer=support_check(support_solver,budget,check,result.stats,support_key.str());
                    std::vector<size_t>next_support;
                    if(boolean_answer==z3::sat){auto model=support_solver.get_model();for(size_t id=0;id<pool.size();++id){check();auto value=model.eval(activation.at(id),true);gp::require(value.is_true()||value.is_false(),"support Boolean model is not total");if(value.is_true())next_support.push_back(id);}}
                    support_solver.pop();std::vector<size_t>removed,added;std::set_difference(previous_support.begin(),previous_support.end(),next_support.begin(),next_support.end(),std::back_inserter(removed));std::set_difference(next_support.begin(),next_support.end(),previous_support.begin(),previous_support.end(),std::back_inserter(added));
                    if(options.record_pricing_trace){std::ostringstream out;out<<"{\"event\":\"support\",\"goal\":"<<gp::quoted(goal_name)<<",\"capacity\":"<<capacity<<",\"answer\":"<<gp::quoted(boolean_answer==z3::sat?"sat":boolean_answer==z3::unsat?"unsat":"unknown")<<",\"support\":"<<indices(next_support)<<",\"clauses\":"<<clauses.size()<<",\"removed\":"<<indices(boolean_answer==z3::sat?removed:std::vector<size_t>{})<<",\"added\":"<<indices(boolean_answer==z3::sat?added:std::vector<size_t>{})<<'}';trace_append(out.str());}
                    if(boolean_answer==z3::unknown){oracle_unknown=true;result.reason="support Boolean solve unknown: "+support_solver.reason_unknown();break;}
                    if(boolean_answer==z3::unsat){++result.stats.active_capacity_stops;result.reason="bounded support-IHS fixed capacity exhausted";goal_exhausted=true;break;}
                    gp::require(next_support.size()<=capacity&&std::binary_search(next_support.begin(),next_support.end(),constant),"invalid bounded support model");
                    for(const auto&clause:clauses){bool hit=false;for(size_t id:clause)if(std::binary_search(next_support.begin(),next_support.end(),id)){hit=true;break;}gp::require(hit,"support Boolean model misses necessary clause");}
                    if(!removed.empty()){++result.stats.support_replacements;result.stats.support_removed_columns+=removed.size();}previous_support=next_support;selected=std::move(next_support);
                    std::ostringstream key;key<<node.pool_fingerprint<<'|'<<strings_json(guards(region))<<'|'<<normalized_best<<'|'<<goal_name;for(size_t id:selected)key<<'|'<<id;
                    auto master=restricted_master(selected,pool,constant,goal,target,normalized_best,budget,check,result.stats,key.str()+"|master");
                    auto answer=master.answer;
                    if(options.record_pricing_trace){std::ostringstream out;out<<"{\"event\":\"master\",\"goal\":"<<gp::quoted(goal_name)<<",\"support\":"<<indices(selected)<<",\"answer\":"<<gp::quoted(answer==z3::sat?"sat":answer==z3::unsat?"unsat":"unknown")<<'}';trace_append(out.str());}
                    if(answer==z3::sat){weights=std::move(master.weights);lower=master.lower;found=true;break;}
                    if(answer==z3::unknown){oracle_unknown=true;result.reason="restricted coefficient solve unknown: "+master.reason;break;}
                    auto separator=generic_separator(selected,pool,constant,goal,target,budget,check,result.stats,key.str()+"|dual");
                    if(options.record_pricing_trace){std::ostringstream out;out<<"{\"event\":\"dual\",\"goal\":"<<gp::quoted(goal_name)<<",\"support\":"<<indices(selected)<<",\"answer\":"<<gp::quoted(separator.answer==z3::sat?"sat":separator.answer==z3::unsat?"unsat":"unknown")<<'}';trace_append(out.str());}
                    if(separator.answer!=z3::sat){oracle_unknown=true;result.reason="no verified exact separator: "+separator.reason;break;}
                    if(!add_cut(separator,false,selected)){goal_exhausted=true;break;}
                }
                if(found||oracle_unknown||goal!=ConeGoal::closing)break;
                goal=ConeGoal::weak;
            }
            result.stats.selected_templates=selected.size();std::vector<std::string>selected_keys;for(size_t id:selected)selected_keys.push_back(pool_keys[id]);result.selected_templates_fingerprint=fingerprint(selected_keys);
            if(!found)throw gp::Unsupported(result.reason);
            for(const auto&weight:weights)if(weight!=0)++result.stats.used_templates;
            if(result.stats.used_templates>256){result.resource_exhausted=true;throw gp::Unsupported("certificate serialization support capacity exhausted");}
            auto text=record(scope,region,pool,selected,weights,lower,conflict);++result.stats.verifications;std::string verified_bound;std::vector<std::string>support;
            if(!verify_record(text,region,check,&verified_bound,&support,&result.infeasible_region)){++result.stats.verification_failures;throw gp::Unsupported("certificate failed exact verification");}check();
            result.verified=true;result.normalized_lower_bound=verified_bound;result.integer_lower_bound=conflict?std::string():ceiling(lower).get_str();result.certificate_json=std::move(text);result.support_variables=std::move(support);result.reason=std::string(column_generation?"column-generation ":"support-IHS ")+(conflict?"negative-constant conflict identity verified":goal==ConeGoal::closing?"closing polynomial bound verified":"weaker polynomial bound verified");if(conflict)++result.stats.verified_conflicts;
        }catch(const gp::Expired&){result.reason="certificate allowance exhausted";result.verified=false;result.resource_exhausted=true;}
        catch(const CertificateCapacity&e){result.reason=e.what();result.verified=false;result.resource_exhausted=true;}
        catch(const cq::Resource&e){result.reason=e.what();result.verified=false;result.resource_exhausted=true;}
        catch(const cq::InvalidInput&e){result.reason=e.what();result.verified=false;}
        catch(const cq::NotInSpan&e){result.reason=e.what();result.verified=false;}
        catch(const gp::Unsupported&e){result.reason=e.what();result.verified=false;}
        catch(const qd::Unsupported&){result.reason="certificate exact rational capacity";result.verified=false;}
        catch(const z3::exception&e){result.reason=std::string("certificate Z3 error: ")+e.msg();result.verified=false;}
        if(!result.verified){result.infeasible_region=false;result.normalized_lower_bound.clear();result.integer_lower_bound.clear();result.certificate_json.clear();result.support_variables.clear();}
        trace_finish();try{check();}catch(const gp::Expired&){result.reason="certificate allowance exhausted";result.verified=false;result.resource_exhausted=true;result.infeasible_region=false;result.normalized_lower_bound.clear();result.integer_lower_bound.clear();result.certificate_json.clear();result.support_variables.clear();}result.seconds=budget.elapsed();return result;
    }
    OmtBoundCertificateResult run_source_gram(const std::string& best,double seconds,const OmtProofHandoffHints& hints,
                                  const z3::expr_vector* region,const Check& external,bool conflict_only){
        gp::Budget budget(seconds);OmtBoundCertificateResult out;bool external_interrupted=false;
        auto check=[&](){try{tick(external);}catch(...){external_interrupted=true;throw;}budget.check();};
        try{
            gp::require(!std::isnan(seconds)&&seconds>0,"source Gram requires positive allowance");check();
            gp::require(!conflict_only,"source Gram proposes global numeric bounds only");
            const auto raw=gp::decimal(best,check);const mpz_class target=minimize?raw:mpz_class(-raw);
            if(options.reuse&&!last_certificate.empty()){
                try{
                    std::string lower;std::vector<std::string>support;bool conflict=false;++out.stats.verifications;
                    verify_record(last_certificate,region,check,&lower,&support,&conflict);
                    if(!conflict&&ceiling(qd::rational(lower))>=target){
                        out.verified=true;out.normalized_lower_bound=lower;out.integer_lower_bound=ceiling(qd::rational(lower)).get_str();
                        out.certificate_json=last_certificate;out.support_variables=std::move(support);++out.stats.cache_hits;
                        out.pool_state="verified_cache";out.reason="verified global source Gram certificate reused";check();out.seconds=budget.elapsed();return out;
                    }
                }catch(const gp::Unsupported&){if(external_interrupted)throw;last_certificate.clear();++out.stats.verification_failures;}
                 catch(const qd::Unsupported&){if(external_interrupted)throw;last_certificate.clear();++out.stats.verification_failures;}
                 catch(const z3::exception&){if(external_interrupted)throw;last_certificate.clear();++out.stats.verification_failures;}
            }
            gp::require(!region||region->empty(),"source Gram synthesis requires an empty global guard");
            gp::require(hints.incumbent_source_observation.status=="available",
                        "source Gram requires its own current complete source incumbent");
            // Check the required source shape before parse_scope constructs
            // any temporary expressions in the ordinary solver's context.
            for (auto assertion : hard) {
                check();
                gp::require(source_gram::scalar_assertion(assertion),
                            "source Gram requires complete scalar source assertions");
            }
            auto scope=parse_scope(context,hard,objective,minimize,nullptr,budget,check,generated_source_degree_limit);
            gp::require(scope.premises.size()==hard.size(),"source Gram requires complete scalar source assertions");
            for(unsigned i=0;i<hard.size();++i){const auto&p=scope.premises[i];check();
                gp::require(p.provenance_kind=="source_common"&&p.provenance_index==i&&p.expression==hard[i].to_string(),
                            "source Gram cannot omit or replace an original assertion");}
#ifdef NIA_LS_USE_SOPLEX
            std::vector<std::string>variables;for(const auto&item:scope.symbols)variables.push_back(item.first);
            source_gram::Options config;config.max_columns=options.max_candidates;config.max_support=options.max_templates;
            config.reuse=options.reuse;config.trajectory=options.selection==OmtCertificateSelection::trajectory;
            config.max_source_probes=options.observation_scope==OmtCertificateObservationScope::incumbent?0:options.max_observations;
            config.use_boundary=options.observation_scope!=OmtCertificateObservationScope::repair;
            config.use_repair=options.observation_scope!=OmtCertificateObservationScope::boundary;
            config.diagnose_separation=options.record_pricing_trace;
            config.coefficient_cpu_seconds=std::min(8.,std::max(.001,budget.remaining()));
            auto proposal=source_gram::propose(scope.premises,variables,scope.objective,target,hints,config,check);
            const auto&s=proposal.statistics;out.pool_state="dynamic_source_gram";out.stats.planned_regions=1;
            out.stats.candidates=s.columns;out.stats.selected_templates=s.columns;out.stats.used_templates=s.support;
            out.stats.coefficient_checks=s.LP_calls;out.stats.coefficient_unknown=proposal.coefficient_unknown?1:0;
            out.stats.dual_verifications=s.checked_separators;
            out.stats.unique_premises=scope.premises.size();out.stats.restricted_master_variables_max=s.columns;out.reason=proposal.reason;
            if(options.record_pricing_trace){std::ostringstream trace;
                trace<<"{\"schema\":\"omt-source-Gram-operation-v1\",\"columns\":"<<s.columns<<",\"support\":"<<s.support
                     <<",\"rounds\":"<<s.rounds<<",\"LP_calls\":"<<s.LP_calls<<",\"LP_reuses\":"<<s.LP_reuses
                     <<",\"source_points\":"<<s.source_points<<",\"source_rank\":"<<s.source_rank<<",\"forms\":"<<s.forms
                     <<",\"adaptive_columns\":"<<s.adaptive_columns<<",\"projection_plans\":"<<s.projection_plans
                     <<",\"checked_separators\":"<<s.checked_separators
                     <<",\"projection_cells\":"<<s.projection_cells<<",\"projection_hits\":"<<s.projection_hits<<'}';out.pricing_trace_json=trace.str();}
            if(proposal.available){
                gp::require(proposal.normalized_lower==target,"source Gram proposal matches the current own target");
                std::vector<certificate_terms::WeightedTerm>terms;
                for(size_t i=0;i<proposal.terms.size();++i)terms.emplace_back(&proposal.terms[i],proposal.weights.at(i));
                auto text=certificate_terms::polynomial_record(source_text,objective.to_string(),minimize,{},scope.premises,terms,proposal.normalized_lower);
                ++out.stats.verifications;std::string lower;std::vector<std::string>support;bool conflict=false;
                try {
                    verify_record(text,region,check,&lower,&support,&conflict);check();
                    gp::require(!conflict&&qd::rational(lower)==target,"source Gram full-source numeric bound verified");
                } catch (...) {
                    ++out.stats.verification_failures;
                    throw;
                }
                out.verified=true;out.normalized_lower_bound=lower;out.integer_lower_bound=ceiling(qd::rational(lower)).get_str();
                out.certificate_json=std::move(text);out.support_variables=std::move(support);out.reason="source-model Gram polynomial identity verified";
                if(options.reuse)last_certificate=out.certificate_json;
            }
#else
            throw gp::Unsupported("source Gram backend was not compiled");
#endif
            check();
        }catch(const gp::Expired&){if(external_interrupted)throw;out.resource_exhausted=true;out.reason="source Gram allowance exhausted";out.verified=false;}
         catch(const gp::Unsupported&e){if(external_interrupted)throw;out.reason=e.what();out.verified=false;}
         catch(const qd::Unsupported&){if(external_interrupted)throw;out.reason="source Gram verification rational capacity";out.verified=false;}
         catch(const std::invalid_argument&e){if(external_interrupted)throw;out.reason=e.what();out.verified=false;}
         catch(const z3::exception&e){if(external_interrupted)throw;out.reason=e.msg();out.verified=false;}
        if(!out.verified){out.infeasible_region=false;out.normalized_lower_bound.clear();out.integer_lower_bound.clear();out.certificate_json.clear();out.support_variables.clear();}
        out.seconds=budget.elapsed();return out;
    }
    OmtBoundCertificateResult run(const std::string& best,double seconds,const OmtProofHandoffHints& hints,
                                  const z3::expr_vector* region,const Check& external,bool conflict_only=false){
        if(options.backend==OmtCertificateBackend::source_gram)return run_source_gram(best,seconds,hints,region,external,conflict_only);
        gp::Budget budget(seconds);auto check=[&](){tick(external);budget.check();};OmtBoundCertificateResult result,best_result;OmtBoundCertificateStats total;std::vector<std::string>activated,pricing_operations;std::string last_failed_primitive_reason;size_t pricing_size=0;bool pricing_truncated=false,interrupted_resource=false;
        auto consider=[&](const OmtBoundCertificateResult& value){
            if(!value.verified||(conflict_only&&!value.infeasible_region))return;
            if(!best_result.verified||value.infeasible_region||(!best_result.infeasible_region&&qd::rational(value.normalized_lower_bound)>qd::rational(best_result.normalized_lower_bound)))best_result=value;
        };
        try{
            gp::require(!std::isnan(seconds)&&seconds>0,"certificate requires positive allowance");check();auto incumbent=gp::decimal(best,check);mpz_class normalized_best=minimize?incumbent:mpz_class(-incumbent);
            if(!objective_syntax_failure.empty()){++total.syntax_cache_hits;throw gp::Unsupported("certificate objective syntax unsupported: "+objective_syntax_failure);}
            if(!objective_syntax_checked){try{z3::expr_vector empty(context);gp::Source source(budget,generated_source_degree_limit);source.parse(empty,objective);objective_syntax_checked=true;}catch(const gp::Unsupported&e){objective_syntax_failure=e.what();throw;}}
            auto quotient_cache=std::make_shared<QuotientCache>();
            auto root=plan_node(region,hints,budget,check,quotient_cache);auto split=planned_split(*root,conflict_only,check);std::vector<std::unique_ptr<NodePlan>> children;
            std::vector<std::string>planned{"root",strings_json(guards(&root->guard)),root->pool_fingerprint};
            if(split){planned.push_back(split->to_string());for(auto branch:split->args()){check();z3::expr_vector child_region(context);for(auto e:root->guard)child_region.push_back(e);child_region.push_back(branch);auto child=plan_node(&child_region,hints,budget,check,quotient_cache);planned.push_back(strings_json(guards(&child->guard)));planned.push_back(child->pool_fingerprint);children.push_back(std::move(child));}}
            result.candidate_pool_fingerprint=fingerprint(planned);total.planned_regions=1+children.size();
            result.pool_state="planned";
            if(options.progress_callback)options.progress_callback({result.pool_state,result.candidate_pool_fingerprint,total.planned_regions});
            check();
            auto closes=[&](const OmtBoundCertificateResult&value){return value.verified&&(value.infeasible_region||(!conflict_only&&gp::decimal(value.integer_lower_bound,check)>=normalized_best));};
            if(!last_certificate.empty()){
                try{OmtBoundCertificateResult cached;verify_record(last_certificate,&root->guard,check,&cached.normalized_lower_bound,&cached.support_variables,&cached.infeasible_region);cached.verified=true;cached.certificate_json=last_certificate;if(!cached.infeasible_region)cached.integer_lower_bound=ceiling(qd::rational(cached.normalized_lower_bound)).get_str();cached.reason="verified conditional certificate reused";consider(cached);if(closes(cached)){++total.cache_hits;result=best_result;result.candidate_pool_fingerprint=fingerprint(planned);result.pool_state="planned";result.stats=total;if(options.record_pricing_trace)result.pricing_trace_json=std::string("{\"schema\":")+gp::quoted(options.backend==OmtCertificateBackend::column_generation?"omt-column-generation-collection-v1":"omt-support-ihs-collection-v1")+",\"operations\":[],\"truncated\":false}";check();result.seconds=budget.elapsed();return result;}}
                catch(const gp::Unsupported&){}catch(const qd::Unsupported&){}catch(const z3::exception&){}
            }
            auto attempt=[&](const NodePlan& node,bool conflict){check();auto value=synthesize_primitive(best,budget.remaining(),hints,&node.guard,check,node,conflict);accumulate(total,value.stats);interrupted_resource=interrupted_resource||value.resource_exhausted;if(!value.verified)last_failed_primitive_reason=std::string(conflict?"conflict primitive: ":"bound primitive: ")+value.reason;activated.push_back(std::string(conflict?"conflict:":"bound:")+value.selected_templates_fingerprint);if(options.record_pricing_trace&&!value.pricing_trace_json.empty()){if(pricing_size+value.pricing_trace_json.size()+256<=1024*1024){pricing_size+=value.pricing_trace_json.size()+1;pricing_operations.push_back(value.pricing_trace_json);}else pricing_truncated=true;}return value;};
            OmtBoundCertificateResult root_value;
            if(!conflict_only){root_value=attempt(*root,false);consider(root_value);}
            if(!closes(root_value)){auto contradiction=attempt(*root,true);consider(contradiction);if(contradiction.verified)root_value=std::move(contradiction);}
            if(!closes(root_value)&&!children.empty()){
                ++total.cover_attempts;std::vector<OmtBoundCertificateResult>proofs;bool complete=true;
                for(const auto&node:children){
                    OmtBoundCertificateResult child;
                    if(!conflict_only)child=attempt(*node,false);
                    if(!closes(child)){auto contradiction=attempt(*node,true);if(contradiction.verified)child=std::move(contradiction);}
                    if(!child.verified||(conflict_only&&!child.infeasible_region)){complete=false;break;}proofs.push_back(std::move(child));
                }
                if(complete){check();auto text=cover_record(root->guard,*split,proofs);OmtBoundCertificateResult covered;++total.verifications;verify_record(text,&root->guard,check,&covered.normalized_lower_bound,&covered.support_variables,&covered.infeasible_region);if(!covered.infeasible_region)covered.integer_lower_bound=ceiling(qd::rational(covered.normalized_lower_bound)).get_str();covered.verified=true;covered.certificate_json=std::move(text);covered.reason=covered.infeasible_region?"one complete OR cover is infeasible":"one complete OR cover verifies a conditional lower bound";consider(covered);}
            }
            check();if(best_result.verified){auto pool_hash=result.candidate_pool_fingerprint;result=std::move(best_result);result.candidate_pool_fingerprint=pool_hash;result.pool_state="planned";last_certificate=result.certificate_json;}else result.reason=last_failed_primitive_reason.empty()?"no verified bound/conflict for complete planned scope":last_failed_primitive_reason;
        }catch(const gp::Expired&){result.verified=false;result.resource_exhausted=true;result.reason="compositional certificate allowance exhausted";}
        catch(const gp::Unsupported&e){result.verified=false;result.reason=e.what();}
        catch(const qd::Unsupported&){result.verified=false;result.reason="compositional certificate rational capacity";}
        catch(const z3::exception&e){result.verified=false;result.reason=std::string("compositional certificate Z3 error: ")+e.msg();}
        result.stats=total;result.resource_exhausted=result.resource_exhausted||interrupted_resource;result.selected_templates_fingerprint=fingerprint(activated);
        if(options.record_pricing_trace){std::ostringstream trace;trace<<"{\"schema\":"<<gp::quoted(options.backend==OmtCertificateBackend::column_generation?"omt-column-generation-collection-v1":"omt-support-ihs-collection-v1")<<",\"operations\":[";for(size_t i=0;i<pricing_operations.size();++i){if(i)trace<<',';trace<<pricing_operations[i];}trace<<"],\"truncated\":"<<(pricing_truncated?"true":"false")<<'}';result.pricing_trace_json=trace.str();}
        try{check();}catch(const gp::Expired&){result.verified=false;result.resource_exhausted=true;result.reason="compositional certificate allowance exhausted";}
        if(!result.verified){result.infeasible_region=false;result.normalized_lower_bound.clear();result.integer_lower_bound.clear();result.certificate_json.clear();result.support_variables.clear();}
        result.seconds=budget.elapsed();return result;
    }
};
namespace {
void add_kernel_metrics(OmtBoundCertificateStats& out,
        const qd::VerifiedSupportKernelCache::Stats& before,
        const qd::VerifiedSupportKernelCache::Stats& after){
    out.quadratic_kernel_checks=after.checks-before.checks;
    out.quadratic_kernel_hits=after.hits-before.hits;
    out.quadratic_kernel_bypasses=after.bypasses-before.bypasses;
    out.quadratic_kernel_entries_max=after.entries;
    out.quadratic_kernel_cells_max=after.cells;
    out.quadratic_kernel_bytes_max=after.bytes;
}
}
OmtBoundCertificate::OmtBoundCertificate(z3::context& c,const z3::expr_vector& h,const z3::expr& obj,bool min,const OmtBoundCertificateOptions& options):impl_(std::make_unique<Impl>(c,h,obj,min,options)){}
OmtBoundCertificate::~OmtBoundCertificate()=default;
bool OmtBoundCertificate::source_gram_available()noexcept{
#ifdef NIA_LS_USE_SOPLEX
    return true;
#else
    return false;
#endif
}
OmtBoundCertificateResult OmtBoundCertificate::run(const std::string& b,double s,const OmtProofHandoffHints& h,const z3::expr_vector* r,const Checkpoint& c){if(r && &r->ctx()!=&impl_->context)throw std::invalid_argument("certificate region cannot cross contexts");auto before=impl_->quadratic_kernels.stats();auto result=impl_->run(b,s,h,r,c);add_kernel_metrics(result.stats,before,impl_->quadratic_kernels.stats());return result;}
OmtBoundCertificateResult OmtBoundCertificate::run_conflict(double s,const OmtProofHandoffHints& h,const z3::expr_vector* r,const Checkpoint& c){if(r && &r->ctx()!=&impl_->context)throw std::invalid_argument("certificate region cannot cross contexts");auto before=impl_->quadratic_kernels.stats();auto result=impl_->run("0",s,h,r,c,true);add_kernel_metrics(result.stats,before,impl_->quadratic_kernels.stats());return result;}
bool OmtBoundCertificate::verify(const std::string& text,const z3::expr_vector* region,const Checkpoint& check)const{try{const auto safe=[&](){tick(check);};return impl_->verify_record(text,region,safe);}catch(const gp::Unsupported&){return false;}catch(const qd::Unsupported&){return false;}catch(const z3::exception&){return false;}}
OmtBoundCertificateResult OmtBoundCertificate::check_record(const std::string& text,const z3::expr_vector* region,const Checkpoint& check)const{
    const auto began=gp::Clock::now();OmtBoundCertificateResult out;auto before=impl_->quadratic_kernels.stats();
    try{const auto safe=[&](){tick(check);};++out.stats.verifications;impl_->verify_record(text,region,safe,&out.normalized_lower_bound,&out.support_variables,&out.infeasible_region);safe();if(!out.infeasible_region)out.integer_lower_bound=ceiling(qd::rational(out.normalized_lower_bound)).get_str();out.certificate_json=text;out.verified=true;out.reason=out.infeasible_region?"stored conflict independently reverified":"stored polynomial bound independently reverified";}
    catch(const gp::Unsupported&e){out.reason=e.what();++out.stats.verification_failures;}
    catch(const qd::Unsupported&){out.reason="stored bound rational capacity";++out.stats.verification_failures;}
    catch(const z3::exception&e){out.reason=e.msg();++out.stats.verification_failures;}
    if(!out.verified){out.infeasible_region=false;out.normalized_lower_bound.clear();out.integer_lower_bound.clear();out.certificate_json.clear();out.support_variables.clear();}
    add_kernel_metrics(out.stats,before,impl_->quadratic_kernels.stats());out.seconds=std::chrono::duration<double>(gp::Clock::now()-began).count();return out;
}
std::string OmtBoundCertificate::snapshot()const{return impl_->last_certificate;}
bool OmtBoundCertificate::restore(const std::string& text,const z3::expr_vector* region,const Checkpoint& check){if(!verify(text,region,check))return false;impl_->last_certificate=text;return true;}
} // namespace nia
