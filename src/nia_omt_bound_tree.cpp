#include "nia_omt_bound_tree.h"
#include "nia_omt_proof_handoff.h"
#include <gmpxx.h>
#include <algorithm>
#include <chrono>
#include <cmath>
#include <limits>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <unordered_set>
#include <utility>

namespace nia {
namespace {
struct Expired {};
struct Unsupported : std::runtime_error { using std::runtime_error::runtime_error; };
using Monomial = std::map<unsigned,unsigned>;
using Polynomial = std::map<Monomial,mpz_class>;
struct Domain { bool lower=false,upper=false;mpz_class lo,hi; };
struct Row { mpz_class constant;std::map<unsigned,mpz_class> coefficients; };
struct Restriction { unsigned variable; mpz_class lo,hi; };
struct Region { unsigned depth=0;std::vector<Restriction> bounds; };
mpz_class decimal(const std::string& text) {
    const size_t first = !text.empty() && text[0]=='-' ? 1 : 0;
    if(first==text.size() || text.size()>4096) throw std::invalid_argument("bound tree requires an exact integer");
    for(size_t i=first;i<text.size();++i) if(text[i]<'0'||text[i]>'9')
        throw std::invalid_argument("bound tree requires an exact integer");
    return mpz_class(text,10);
}
}
struct OmtBoundTree::Impl {
    z3::context& context;
    z3::expr_vector hard;
    z3::expr objective;
    bool minimize;
    bool prepared=false, initialized=false, analysis_supported=true;
    std::string signature,root_best,last_best;
    double allowance=0;
    std::chrono::steady_clock::time_point began;
    std::vector<z3::expr> variables,formula;
    std::map<unsigned,unsigned> variable_ids;
    std::map<unsigned,Polynomial> polynomial_cache;
    std::vector<Monomial> nonlinear;
    std::vector<Row> base_rows,rows;
    std::vector<Domain> root_domains;
    std::vector<Region> pending,closed;
    OmtBoundTreeStats counters;
    std::unique_ptr<z3::solver> active_solver;
    std::string active_key;
    OmtBoundTree::ProgressCallback progress;
    static constexpr size_t max_nodes=200000,max_closed=50000;
    Impl(z3::context& c,const z3::expr_vector& input,const z3::expr& f,bool direction)
        :context(c),hard(c),objective(f),minimize(direction) {
        if(&input.ctx()!=&c||&f.ctx()!=&c||!f.is_int())
            throw std::invalid_argument("bound tree context or integer objective mismatch");
        std::ostringstream out;out<<(minimize?'m':'M')<<' '<<input.size()<<'\n';
        for(unsigned i=0;i<input.size();++i){
            if(!input[i].is_bool())throw std::invalid_argument("bound tree hard formula must be Boolean");
            hard.push_back(input[i]);auto text=input[i].to_string();out<<text.size()<<':'<<text;
        }
        auto text=f.to_string();out<<text.size()<<':'<<text;
        // Text alone omits declarations' sorts. Include their exact printed
        // signatures and reject fresh declarations that print indistinguishably;
        // otherwise a cross-context continuation could alias different symbols.
        std::map<std::string,z3::func_decl> declarations;
        std::unordered_set<unsigned> seen;
        std::vector<z3::expr> todo{f};
        for(unsigned i=0;i<input.size();++i)todo.push_back(input[i]);
        while(!todo.empty()){
            auto e=todo.back();todo.pop_back();if(!seen.insert(e.id()).second||!e.is_app())continue;
            const auto declaration=e.decl();
            if(declaration.decl_kind()==Z3_OP_UNINTERPRETED){
                std::ostringstream key;auto name=declaration.name().str();key<<name.size()<<':'<<name<<'/'<<declaration.arity();
                for(unsigned i=0;i<declaration.arity();++i){auto sort=declaration.domain(i).to_string();key<<'/'<<sort.size()<<':'<<sort;}
                auto sort=declaration.range().to_string();key<<'/'<<sort.size()<<':'<<sort;
                auto at=declarations.find(key.str());
                if(at!=declarations.end()&&at->second.id()!=declaration.id())
                    throw std::invalid_argument("bound tree ambiguous source declaration");
                declarations.emplace(key.str(),declaration);
            }
            for(unsigned i=0;i<e.num_args();++i)todo.push_back(e.arg(i));
        }
        out<<'|'<<declarations.size();for(const auto& item:declarations)out<<'|'<<item.first.size()<<':'<<item.first;
        signature=out.str();
    }
    double remaining() const {return allowance-std::chrono::duration<double>(std::chrono::steady_clock::now()-began).count();}
    void check_time() const {if(!(remaining()>0))throw Expired{};}
    static unsigned degree(const Monomial& monomial) {
        unsigned d=0;for(const auto& power:monomial)d+=power.second;return d;
    }
    static void add(Polynomial& to,const Polynomial& from,const mpz_class& scale=1) {
        for(const auto& term:from){auto& coefficient=to[term.first];coefficient+=scale*term.second;
            if(coefficient==0)to.erase(term.first);}
    }
    Polynomial multiply(const Polynomial& a,const Polynomial& b) const {
        Polynomial product;
        for(const auto& x:a)for(const auto& y:b){
            check_time();Monomial powers=x.first;
            for(const auto& power:y.first)powers[power.first]+=power.second;
            if(degree(powers)>32)throw Unsupported("polynomial degree exceeds finite-cover construction limit");
            product[powers]+=x.second*y.second;
            if(product.size()>8192)throw Unsupported("polynomial expansion exceeds finite-cover construction limit");
        }
        for(auto p=product.begin();p!=product.end();)if(p->second==0)p=product.erase(p);else ++p;
        return product;
    }
    Polynomial polynomial(const z3::expr& expression) {
        check_time();const unsigned id=expression.id();
        auto found=polynomial_cache.find(id);if(found!=polynomial_cache.end())return found->second;
        if(!expression.is_int())throw Unsupported("finite cover supports integer polynomial arithmetic only");
        Polynomial answer;
        if(expression.is_numeral())answer[{}]=mpz_class(Z3_get_numeral_string(context,expression),10);
        else if(expression.is_const()&&expression.decl().decl_kind()==Z3_OP_UNINTERPRETED){
            auto position=variable_ids.find(id);
            if(position==variable_ids.end())throw Unsupported("unregistered source integer in bound analysis");
            answer[{{position->second,1}}]=1;
        }else if(expression.is_app()){
            const auto op=expression.decl().decl_kind();
            if(op==Z3_OP_ADD||op==Z3_OP_SUB||op==Z3_OP_UMINUS){
                for(unsigned i=0;i<expression.num_args();++i)
                    add(answer,polynomial(expression.arg(i)),op==Z3_OP_UMINUS||(op==Z3_OP_SUB&&(i||expression.num_args()==1))?-1:1);
            }else if(op==Z3_OP_MUL){
                answer[{}]=1;
                for(unsigned i=0;i<expression.num_args();++i)answer=multiply(answer,polynomial(expression.arg(i)));
            }else if(op==Z3_OP_POWER&&expression.arg(1).is_numeral()){
                mpz_class exponent(Z3_get_numeral_string(context,expression.arg(1)),10);
                if(exponent<0||exponent>32)throw Unsupported("unsupported polynomial exponent");
                auto base=polynomial(expression.arg(0));answer[{}]=1;
                for(unsigned i=0;i<exponent.get_ui();++i)answer=multiply(answer,base);
            }else throw Unsupported("non-polynomial arithmetic in finite cover");
        }else throw Unsupported("unsupported arithmetic term in finite cover");
        polynomial_cache.emplace(id,answer);return answer;
    }
    void record_nonlinear(const Polynomial& p) {
        for(const auto& term:p)if(degree(term.first)>1)nonlinear.push_back(term.first);
    }
    static bool linear(const Polynomial& p) {
        for(const auto& term:p)if(degree(term.first)>1)return false;
        return true;
    }
    static Row row(const Polynomial& p,int sign,bool strict) {
        Row r;r.constant=strict?1:0;
        for(const auto& term:p){if(term.first.empty())r.constant+=sign*term.second;
            else r.coefficients[term.first.begin()->first]+=sign*term.second;}
        return r;
    }
    // A row is usable for domain propagation only when the full conjunction
    // implies it. Atoms below OR/implication/Boolean equality provide no bounds.
    void inspect_supported(const z3::expr& e,bool unconditional,std::vector<Row>& output,bool collect=true) {
        check_time();
        if(e.is_true())return;
        if(e.is_false()){if(unconditional){Row r;r.constant=1;output.push_back(r);}return;}
        if(e.is_quantifier()||!e.is_app())throw Unsupported("non-quantifier-free formula in finite cover");
        const auto op=e.decl().decl_kind();
        if(op==Z3_OP_AND){for(const auto& child:e.args())inspect(child,unconditional,output,collect);return;}
        const bool negated=op==Z3_OP_NOT;
        const auto atom=negated?e.arg(0):e;
        const auto relation=atom.is_app()?atom.decl().decl_kind():Z3_OP_UNINTERPRETED;
        if(atom.is_app()&&atom.num_args()==2&&atom.arg(0).is_int()&&atom.arg(1).is_int()
           &&(relation==Z3_OP_LE||relation==Z3_OP_GE||relation==Z3_OP_LT||relation==Z3_OP_GT||relation==Z3_OP_EQ)){
            auto p=polynomial(atom.arg(0));add(p,polynomial(atom.arg(1)),-1);
            if(collect)record_nonlinear(p);
            if(unconditional&&linear(p)){
                if(relation==Z3_OP_EQ){if(!negated){output.push_back(row(p,1,false));output.push_back(row(p,-1,false));}}
                else {
                    bool reverse=relation==Z3_OP_GE||relation==Z3_OP_GT;
                    bool strict=relation==Z3_OP_LT||relation==Z3_OP_GT;
                    if(negated){reverse=!reverse;strict=!strict;}
                    output.push_back(row(p,reverse?-1:1,strict));
                }
            }
            return;
        }
        if(e.is_const()&&e.is_bool())return;
        if(op==Z3_OP_DISTINCT&&e.num_args()&&e.arg(0).is_int()){
            for(const auto& child:e.args()){auto p=polynomial(child);if(collect)record_nonlinear(p);}return;
        }
        if(op==Z3_OP_NOT||op==Z3_OP_OR||op==Z3_OP_IMPLIES||op==Z3_OP_IFF||op==Z3_OP_XOR||op==Z3_OP_EQ||op==Z3_OP_ITE){
            for(const auto& child:e.args()){
                if(!child.is_bool())throw Unsupported("arithmetic conditional in finite cover");
                inspect(child,false,output,collect);
            }
            return;
        }
        throw Unsupported("unsupported Boolean operator in finite cover");
    }
    void inspect(const z3::expr& e,bool unconditional,std::vector<Row>& output,bool collect=true) {
        const auto previous_rows=output.size(),previous_monomials=nonlinear.size();
        try{inspect_supported(e,unconditional,output,collect);}
        catch(const Unsupported&){
            // Analysis is only a source of safe bounds and useful split choices.
            // An unsupported atom remains in every full node/leaf formula.
            // Forget its partial analysis rather than disabling other atoms.
            output.resize(previous_rows);nonlinear.resize(previous_monomials);
        }
    }
    bool propagate(std::vector<Domain>& domains,const std::vector<Row>& constraints) const {
        // A one-sided negative cycle can tighten forever without producing a
        // finite interval. Stopping propagation only weakens pruning, never the
        // cover: every bound obtained in these rounds is still entailed.
        bool changed=true;
        for(unsigned round=0;changed&&round<64;++round){changed=false;
            for(const auto& r:constraints){
                check_time();mpz_class minimum=r.constant;unsigned missing=0;
                for(const auto& term:r.coefficients){const auto& d=domains[term.first];
                    if(term.second>0?d.lower:d.upper)minimum+=term.second*(term.second>0?d.lo:d.hi);else ++missing;}
                if(!missing&&minimum>0)return false;
                for(const auto& term:r.coefficients){
                    if(term.second==0)continue;
                    auto& d=domains[term.first];const bool known=term.second>0?d.lower:d.upper;
                    if(missing>(known?0u:1u))continue;
                    mpz_class rest=minimum;
                    if(known)rest-=term.second*(term.second>0?d.lo:d.hi);
                    mpz_class bound,numerator=-rest;
                    if(term.second>0){
                        mpz_fdiv_q(bound.get_mpz_t(),numerator.get_mpz_t(),term.second.get_mpz_t());
                        if(!d.upper||bound<d.hi){d.upper=true;d.hi=bound;changed=true;}
                    }else{
                        mpz_cdiv_q(bound.get_mpz_t(),numerator.get_mpz_t(),term.second.get_mpz_t());
                        if(!d.lower||bound>d.lo){d.lower=true;d.lo=bound;changed=true;}
                    }
                    if(d.lower&&d.upper&&d.lo>d.hi)return false;
                }
            }
        }
        return true;
    }
    void prepare() {
        if(prepared)return;
        variables.clear();variable_ids.clear();polynomial_cache.clear();
        nonlinear.clear();base_rows.clear();analysis_supported=true;
        // Fix the source-variable index before analysis. A partially parsed
        // ITE/div/mod atom must not leave a domain vector with a moving layout.
        std::vector<z3::expr> todo{objective};std::unordered_set<unsigned> seen;
        for(unsigned i=hard.size();i>0;--i)todo.push_back(hard[i-1]);
        while(!todo.empty()){
            check_time();auto e=todo.back();todo.pop_back();if(!seen.insert(e.id()).second)continue;
            if(e.is_const()&&e.is_int()&&!e.is_numeral()
                &&e.decl().decl_kind()==Z3_OP_UNINTERPRETED){
                variable_ids.emplace(e.id(),variables.size());variables.push_back(e);
            }
            if(e.is_app())for(unsigned i=e.num_args();i>0;--i)todo.push_back(e.arg(i-1));
        }
        for(unsigned i=0;i<hard.size();++i){check_time();inspect(hard[i],true,base_rows);}
        const auto previous_monomials=nonlinear.size();
        try{record_nonlinear(polynomial(objective));}
        catch(const Unsupported&){
            // The exact strict objective expression is still asserted below.
            nonlinear.resize(previous_monomials);
        }
        prepared=true;
    }
    z3::expr strict_bound(const std::string& best) const {
        auto bound=context.int_val(best.c_str());return minimize?objective<bound:objective>bound;
    }
    void update_rows(const std::string& best) {
        rows=base_rows;polynomial_cache.clear();
        if(analysis_supported)inspect(strict_bound(best),true,rows,false);
    }
    bool tighter(const std::string& a,const std::string& b) const {
        const auto x=decimal(a),y=decimal(b);return minimize?x<=y:x>=y;
    }
    void restart(const std::string& best) {
        ++counters.restarts;pending.clear();closed.clear();active_solver.reset();active_key.clear();
        root_best=last_best=best;root_domains.assign(variables.size(),Domain{});
        pending.emplace_back();initialized=true;
    }
    std::vector<Domain> domains_for(const Region& region) const {
        auto domains=root_domains;
        for(const auto& bound:region.bounds){
            auto& d=domains[bound.variable];
            if(!d.lower||bound.lo>d.lo){d.lower=true;d.lo=bound.lo;}
            if(!d.upper||bound.hi<d.hi){d.upper=true;d.hi=bound.hi;}
        }
        return domains;
    }
    // Choose a finite factor whose fixing reduces residual polynomial degree.
    // The hard formula alone supplies every domain. Search pressure changes
    // order, never the bounds or the completeness of the resulting partition.
    int split_variable(const std::vector<Domain>& domains,const OmtProofHandoffHints* hints) const {
        std::vector<double> scores(variables.size());bool nonlinear_left=false;
        for(const auto& monomial:nonlinear){
            unsigned free_degree=0,unbounded_degree=0;
            for(const auto& power:monomial){const auto& d=domains[power.first];
                const bool fixed=d.lower&&d.upper&&d.lo==d.hi;
                if(!fixed){free_degree+=power.second;if(!d.lower||!d.upper)unbounded_degree+=power.second;}}
            if(free_degree<=1)continue;
            nonlinear_left=true;
            if(unbounded_degree>1)return -2;
            for(const auto& power:monomial){const auto& d=domains[power.first];
                if(d.lower&&d.upper&&d.lo<d.hi)scores[power.first]+=power.second;}
        }
        if(!nonlinear_left)return -1;
        int best=-2;double best_score=-1;
        for(unsigned v=0;v<variables.size();++v)if(scores[v]>0){
            const auto& d=domains[v];const mpz_class width=d.hi-d.lo+1;
            // Very wide boxes can still be split: no artificial truncation is
            // used for a proof. Resource limits leave their regions unresolved.
            double log_width=std::max(1.,std::log2(width.get_d()+1));
            if(!std::isfinite(log_width))log_width=double(mpz_sizeinbase(width.get_mpz_t(),2));
            double pressure=0;
            if(hints){auto at=hints->variable_pressure.find(variables[v].decl().name().str());
                if(at!=hints->variable_pressure.end())pressure=std::log1p(double(at->second));}
            const double value=scores[v]*(1.+pressure)/log_width;
            if(value>best_score){best_score=value;best=int(v);}
        }
        return best;
    }
    bool cover_exceeds_capacity(const std::vector<Domain>& domains,
                                const OmtProofHandoffHints* hints) const {
        // This estimates work, never a proof premise. Fix the same finite
        // coordinates that the split policy would select, multiplying their
        // full integer widths. Ignoring branch-specific propagation gives a
        // conservative estimate for this recognized polynomial cover. Source
        // expressions omitted by analysis still survive in every exact leaf.
        const size_t capacity=std::min(max_closed-closed.size(),
            max_nodes-closed.size()-pending.size());
        auto projected=domains;size_t leaves=1;
        while(true){
            check_time();
            const int variable=split_variable(projected,hints);
            if(variable<0)return false; // A leaf or unsupported cover uses the normal policy.
            auto& domain=projected[unsigned(variable)];
            const mpz_class width=domain.hi-domain.lo+1;
            // Compare before conversion or multiplication, so even enormous
            // exact source bounds cannot overflow the capacity estimate.
            if(width>mpz_class(capacity/leaves))return true;
            leaves*=width.get_ui();
            domain.hi=domain.lo; // Only fixedness matters to polynomial degree.
        }
    }
    z3::expr_vector region_formula(const Region& region) const {
        z3::expr_vector result(context);
        for(const auto& bound:region.bounds){
            auto lo=context.int_val(bound.lo.get_str().c_str()),hi=context.int_val(bound.hi.get_str().c_str());
            if(bound.lo==bound.hi)result.push_back(variables[bound.variable]==lo);
            else {result.push_back(variables[bound.variable]>=lo);result.push_back(variables[bound.variable]<=hi);}
        }
        return result;
    }
    z3::expr_vector full_formula(const std::string& best,const z3::expr_vector& region) const {
        z3::expr_vector result(context);
        for(unsigned i=0;i<hard.size();++i)result.push_back(hard[i]);
        result.push_back(strict_bound(best));
        for(unsigned i=0;i<region.size();++i)result.push_back(region[i]);
        return result;
    }
    static void restrict(Region& region,unsigned variable,const mpz_class& lo,const mpz_class& hi) {
        for(auto& bound:region.bounds)if(bound.variable==variable){bound.lo=lo;bound.hi=hi;return;}
        region.bounds.push_back({variable,lo,hi});
    }
    std::string leaf_key(const Region& region) const {
        std::ostringstream out;out<<last_best<<'|';
        for(const auto& b:region.bounds)out<<b.variable<<':'<<b.lo<<':'<<b.hi<<';';
        return out.str();
    }
    z3::check_result leaf(const Region& region,const std::vector<Domain>& domains,
                          const z3::expr_vector& scope,std::unique_ptr<z3::model>& model) {
        check_time();++counters.leaves;
        const auto key=leaf_key(region);
        if(!active_solver||key!=active_key){
            polynomial_cache.clear();
            z3::expr_vector from(context),to(context),residual(context);
            for(unsigned v=0;v<variables.size();++v)if(domains[v].lower&&domains[v].upper&&domains[v].lo==domains[v].hi){
                from.push_back(variables[v]);to.push_back(context.int_val(domains[v].lo.get_str().c_str()));}
            auto leaf_rows=rows;
            for(unsigned i=0;i<scope.size();++i){check_time();auto e=scope[i];
                if(!from.empty())e=e.substitute(from,to);
                e=e.simplify();residual.push_back(e);
                inspect(e,true,leaf_rows,false);}
            // Fixing nonlinear coordinates exposes new linear consequences.
            // Propagate them in this exact region before allocating a solver.
            // Unsupported atoms contribute no rows and remain in residual.
            auto leaf_domains=domains;
            if(!propagate(leaf_domains,leaf_rows)){
                check_time();++counters.residual_propagation_closed;return z3::unsat;
            }
            z3::goal goal(context);
            for(auto e:residual){check_time();goal.add(e);}
            const bool lia=z3::probe(context,"is-qflia")(goal)!=0;
            if(lia)active_solver=std::make_unique<z3::solver>(context,"QF_LIA");
            else active_solver=std::make_unique<z3::solver>(context);
            active_solver->add(residual);
            for(unsigned i=0;i<from.size();++i)active_solver->add(from[i]==to[i]);
            active_key=key;
        }else ++counters.cache_hits;
        const double left=remaining();
        if(std::isfinite(left)){
            const double milliseconds=std::floor(left*1000);
            if(milliseconds<1)throw Expired{};
            active_solver->set("timeout",unsigned(std::min(milliseconds,double(std::numeric_limits<unsigned>::max()))));
        }else active_solver->set("timeout",0u);
        ++counters.leaf_solver_checks;
        const auto answer=active_solver->check();check_time();
        if(answer==z3::sat)model=std::make_unique<z3::model>(active_solver->get_model());
        return answer;
    }
    void close_current() {
        closed.push_back(std::move(pending.back()));pending.pop_back();++counters.closed;
        active_solver.reset();active_key.clear();
        // The last closure is already the complete answer. Optional snapshot
        // serialization must not consume its remaining publication budget.
        if(!pending.empty()&&progress)progress();
    }
    OmtBoundTreeResult run(const std::string& best,double seconds,const OmtProofHandoffHints* hints,
                           const OmtBoundTree::NodeUnsatProbe& oracle) {
        OmtBoundTreeResult result;began=std::chrono::steady_clock::now();allowance=seconds;
        if(!(seconds>0)||std::isnan(seconds)){result.reason="bound tree allowance exhausted";return result;}
        try{
            decimal(best);check_time();prepare();update_rows(best);
            if(!initialized)restart(best);
            else if(!tighter(best,last_best))restart(best);
            else if(best!=last_best){counters.cache_hits+=closed.size();last_best=best;active_solver.reset();active_key.clear();}
            result.applicable=true;
            while(!pending.empty()){
                check_time();
                if(pending.size()+closed.size()>=max_nodes||closed.size()>=max_closed){result.reason="bound tree state capacity reached";break;}
                ++counters.nodes;
                const auto region=pending.back();auto domains=domains_for(region);
                if(analysis_supported&&!propagate(domains,rows)){close_current();continue;}
                if(region.bounds.empty())root_domains=domains;
                const auto region_assertions=region_formula(region);
                const auto scope=full_formula(best,region_assertions);
                bool refinement_pending=false;
                if(oracle){++counters.oracle_calls;
                    auto conclusion=oracle(scope,region_assertions,remaining(),region.depth);
                    refinement_pending=conclusion.refinement_pending;
                    check_time();
                    if(conclusion.answer==z3::unsat){close_current();continue;}
                    if(conclusion.answer==z3::sat&&conclusion.model
                        && &conclusion.model->ctx()==&context){
                        bool valid=true;
                        for(unsigned i=0;i<scope.size();++i){
                            check_time();
                            if(!conclusion.model->eval(scope[i],true).is_true()){valid=false;break;}
                        }
                        if(valid){
                            check_time();result.answer=z3::sat;result.model=std::move(conclusion.model);
                            result.reason="oracle candidate passed complete source-region validation";break;
                        }
                    }
                    check_time();
                }
                const int variable=analysis_supported?split_variable(domains,hints):-2;
                if(variable>=0&&refinement_pending&&cover_exceeds_capacity(domains,hints))continue;
                if(variable>=0){
                    const auto& domain=domains[unsigned(variable)];mpz_class middle;
                    mpz_class sum=domain.lo+domain.hi;mpz_fdiv_q_ui(middle.get_mpz_t(),sum.get_mpz_t(),2);
                    auto left=region,right=region;left.depth++;right.depth++;
                    restrict(left,unsigned(variable),domain.lo,middle);
                    restrict(right,unsigned(variable),mpz_class(middle+1),domain.hi);
                    pending.pop_back();
                    // LIFO visits low values first; search pressure selects the
                    // coordinate, while both halves remain in the exact cover.
                    pending.push_back(std::move(right));pending.push_back(std::move(left));
                    ++counters.splits;active_solver.reset();active_key.clear();
                    if(progress)progress();
                    continue;
                }
                // Small finite covers take priority over more relaxation
                // rounds. A genuinely linear leaf is certified immediately.
                // Without a finite cover, retain this same complete region
                // while the necessary relaxation has productive work left.
                if(variable==-2&&refinement_pending)continue;
                const auto answer=leaf(region,domains,scope,result.model);
                if(answer==z3::unsat){close_current();continue;}
                if(answer==z3::sat){result.answer=answer;result.reason="full source region SAT";break;}
                result.reason=active_solver?active_solver->reason_unknown():"bound tree leaf undecided";
                break; // Retain this region and solver for the next allowance.
            }
            if(pending.empty()){result.answer=z3::unsat;result.reason="complete region cover closed";}
            check_time();
        }catch(const Expired&){result.answer=z3::unknown;result.model.reset();result.reason="bound tree allowance exhausted; open regions retained";}
        catch(const Unsupported& e){result.answer=z3::unknown;result.model.reset();result.reason=e.what();}
        catch(const z3::exception& e){result.answer=z3::unknown;result.model.reset();result.reason=e.msg();}
        result.stats=counters;result.open_regions=pending.size();return result;
    }
    OmtBoundTreeInterval interval(unsigned v,const Domain& d) const {
        return {variables[v].decl().name().str(),d.lower?d.lo.get_str():"",d.upper?d.hi.get_str():""};
    }
    OmtBoundTreeRegion export_region(const Region& source) const {
        OmtBoundTreeRegion result;result.depth=source.depth;
        for(const auto& b:source.bounds)result.intervals.push_back({variables[b.variable].decl().name().str(),b.lo.get_str(),b.hi.get_str()});
        return result;
    }
    OmtBoundTreeSnapshot snapshot() const {
        OmtBoundTreeSnapshot result;result.formula_signature=signature;result.initialized=initialized;
        result.root_best=root_best;result.last_best=last_best;result.stats=counters;
        if(!initialized)return result;
        for(unsigned v=0;v<root_domains.size();++v)if(root_domains[v].lower||root_domains[v].upper)
            result.root_domains.push_back(interval(v,root_domains[v]));
        for(const auto& region:pending)result.pending.push_back(export_region(region));
        for(const auto& region:closed)result.closed.push_back(export_region(region));
        return result;
    }
    bool restore(const OmtBoundTreeSnapshot& source) {
        if(source.formula_signature!=signature||source.pending.size()>max_nodes||source.closed.size()>max_closed)return false;
        if(!source.initialized){reset();return true;}
        try{
            // Parsing is local to this context. Restore is normally called in
            // a worker already governed by the controller's hard deadline.
            began=std::chrono::steady_clock::now();allowance=std::numeric_limits<double>::infinity();
            prepare();decimal(source.root_best);decimal(source.last_best);
            if(!tighter(source.last_best,source.root_best))return false;
            std::map<std::string,unsigned> names;
            for(unsigned v=0;v<variables.size();++v){
                const auto name=variables[v].decl().name().str();
                if(!names.emplace(name,v).second)return false;
            }
            auto domains=std::vector<Domain>(variables.size());
            for(const auto& b:source.root_domains){
                auto at=names.find(b.variable);if(at==names.end())return false;auto& d=domains[at->second];
                if(!b.lower.empty()){d.lower=true;d.lo=decimal(b.lower);}
                if(!b.upper.empty()){d.upper=true;d.hi=decimal(b.upper);}
                if(d.lower&&d.upper&&d.lo>d.hi)return false;
            }
            auto import_regions=[&](const std::vector<OmtBoundTreeRegion>& input,std::vector<Region>& output){
                for(const auto& value:input){
                    Region region;region.depth=value.depth;std::set<unsigned> used;
                    for(const auto& b:value.intervals){auto at=names.find(b.variable);
                        if(at==names.end()||!used.insert(at->second).second)return false;
                        const auto lo=decimal(b.lower),hi=decimal(b.upper);if(lo>hi)return false;
                        region.bounds.push_back({at->second,lo,hi});}
                    output.push_back(std::move(region));}
                return true;
            };
            std::vector<Region> restored_pending,restored_closed;
            if(!import_regions(source.pending,restored_pending)||!import_regions(source.closed,restored_closed))return false;
            root_domains=std::move(domains);pending=std::move(restored_pending);closed=std::move(restored_closed);
            root_best=source.root_best;last_best=source.last_best;counters=source.stats;
            counters.cache_hits+=closed.size();initialized=true;active_solver.reset();active_key.clear();
            update_rows(last_best);return true;
        }catch(const std::exception&){return false;}
    }
    void reset(){
        initialized=false;pending.clear();closed.clear();root_domains.clear();root_best.clear();last_best.clear();
        active_solver.reset();active_key.clear();
    }
};
OmtBoundTree::OmtBoundTree(z3::context& context,const z3::expr_vector& hard,const z3::expr& objective,bool minimize)
    :impl_(std::make_unique<Impl>(context,hard,objective,minimize)){}
OmtBoundTree::~OmtBoundTree()=default;
OmtBoundTreeResult OmtBoundTree::run(const std::string& best,double seconds,
    const OmtProofHandoffHints* hints,const NodeUnsatProbe& oracle){return impl_->run(best,seconds,hints,oracle);}
const OmtBoundTreeStats& OmtBoundTree::stats()const{return impl_->counters;}
void OmtBoundTree::set_progress_callback(ProgressCallback value){impl_->progress=std::move(value);}
void OmtBoundTree::reset(){impl_->reset();}
OmtBoundTreeSnapshot OmtBoundTree::snapshot()const{return impl_->snapshot();}
bool OmtBoundTree::restore(const OmtBoundTreeSnapshot& value){return impl_->restore(value);}
} // namespace nia
