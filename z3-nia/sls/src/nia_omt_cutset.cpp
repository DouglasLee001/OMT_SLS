#include "nia_omt_cutset.h"
#include "nia_omt_guarded_product.h"
#include <gmpxx.h>
#include <algorithm>
#include <chrono>
#include <cmath>
#include <iterator>
#include <limits>
#include <map>
#include <optional>
#include <set>
#include <sstream>
#include <stdexcept>
#include <utility>
#include <vector>

namespace nia {
namespace {
using Clock=std::chrono::steady_clock;
struct Expired {};
struct DisjunctionWindowExpired {};
struct Unsupported : std::runtime_error { using std::runtime_error::runtime_error; };
using Monomial=std::map<unsigned,unsigned>;
using Polynomial=std::map<Monomial,mpz_class>;
struct Domain { bool lower=false,upper=false;mpz_class lo,hi; };
struct Row { mpz_class constant;std::map<unsigned,mpz_class> coefficients; };

struct SymbolicEncoding {
    z3::expr_vector assertions;
    std::set<std::string> names;
    std::vector<std::pair<z3::expr,z3::expr>> definitions;
    std::map<Monomial,z3::expr> products;
    std::set<unsigned> bounded_symbols;
    size_t exact_products = 0;
    explicit SymbolicEncoding(z3::context& context) : assertions(context) {}
};

class FiniteCover {
    z3::context& context;
    const z3::expr_vector& input;
    double allowance;
    Clock::time_point began=Clock::now();
    Clock::time_point disjunction_deadline=Clock::time_point::max();
    std::vector<z3::expr> variables,formula;
    std::vector<z3::expr> disjunctions;
    std::map<unsigned,unsigned> variable_ids;
    std::map<unsigned,Polynomial> polynomial_cache;
    std::vector<Monomial> nonlinear;
    std::map<unsigned, unsigned> integer_guards;
    std::map<unsigned, std::pair<z3::expr, unsigned>> boolean_guards;
    std::vector<Row> rows;
    std::vector<unsigned> cutset;
    OmtCutsetResult result;
    unsigned guard_depth;
    bool join_disjunctions;

    double remaining() const {
        return allowance-std::chrono::duration<double>(Clock::now()-began).count();
    }
    void check_time() const {
        const auto now=Clock::now();
        if(!(allowance>std::chrono::duration<double>(now-began).count()))throw Expired{};
        if(now>=disjunction_deadline)throw DisjunctionWindowExpired{};
    }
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
            if(position==variable_ids.end()){
                unsigned v=variables.size();variables.push_back(expression);variable_ids.emplace(id,v);
                position=variable_ids.find(id);
            }
            answer[{{position->second,1}}]=1;
        }else if(expression.is_app()){
            const auto op=expression.decl().decl_kind();
            if(op==Z3_OP_ADD||op==Z3_OP_SUB||op==Z3_OP_UMINUS){
                for(unsigned i=0;i<expression.num_args();++i)
                    add(answer,polynomial(expression.arg(i)),op==Z3_OP_UMINUS||(op==Z3_OP_SUB&&i)?-1:1);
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
    void inspect(const z3::expr& e,bool unconditional,std::vector<Row>& output,bool collect=true) {
        check_time();
        if(e.is_true())return;
        if(e.is_false()){if(unconditional){Row r;r.constant=1;output.push_back(r);}return;}
        if(e.is_quantifier()||!e.is_app())throw Unsupported("non-quantifier-free formula in finite cover");
        const auto op=e.decl().decl_kind();
        if(op==Z3_OP_AND){for(const auto& child:e.args())inspect(child,unconditional,output,collect);return;}
        if(join_disjunctions&&collect&&unconditional&&op==Z3_OP_OR&&e.num_args()<=6&&disjunctions.size()<64)
            disjunctions.push_back(e);
        const bool negated=op==Z3_OP_NOT;
        const auto atom=negated?e.arg(0):e;
        const auto relation=atom.is_app()?atom.decl().decl_kind():Z3_OP_UNINTERPRETED;
        // A unit not-b is a retained guard assignment, not another split.
        if (unconditional&&negated&&atom.is_const()&&atom.is_bool()
            &&relation==Z3_OP_UNINTERPRETED) return;
        if(atom.is_app()&&atom.num_args()==2&&atom.arg(0).is_int()&&atom.arg(1).is_int()
           &&(relation==Z3_OP_LE||relation==Z3_OP_GE||relation==Z3_OP_LT||relation==Z3_OP_GT||relation==Z3_OP_EQ)){
            auto p=polynomial(atom.arg(0));add(p,polynomial(atom.arg(1)),-1);
            if(collect)record_nonlinear(p);
            if (collect && guard_depth && !unconditional) {
                auto term=p.begin();
                if(term!=p.end()&&term->first.empty())++term;
                if(term!=p.end()&&term->first.size()==1&&term->first.begin()->second==1
                   &&std::next(term)==p.end()) ++integer_guards[term->first.begin()->first];
            }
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
        if(e.is_const()&&e.is_bool()){
            if(collect&&guard_depth&&!unconditional&&op==Z3_OP_UNINTERPRETED)
                ++boolean_guards.try_emplace(e.id(),e,0).first->second.second;
            return;
        }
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
    bool propagate_disjunctions(std::vector<Domain>& domains) {
        if(disjunctions.empty())return true;
        const double seconds=std::min(.15,remaining()*.25);
        if(seconds<=.001)return true;
        disjunction_deadline=Clock::now()+std::chrono::duration_cast<Clock::duration>(std::chrono::duration<double>(seconds));
        bool consistent=true;
        try {
            std::vector<Row> conditional=rows;
            for(const auto& disjunction:disjunctions) {
                check_time();
                std::vector<Domain> joined;
                bool survives=false;
                for(const auto& branch:disjunction.args()) {
                    conditional.resize(rows.size());
                    inspect(branch,true,conditional,false);
                    if(conditional.size()==rows.size()) {
                        // This alternative supplies no interval restriction.
                        survives=true;
                        joined=domains;
                        break;
                    }
                    auto branch_domains=domains;
                    if(!propagate(branch_domains,conditional))continue;
                    if(!survives) {
                        joined=std::move(branch_domains);
                        survives=true;
                        continue;
                    }
                    for(size_t i=0;i<joined.size();++i) {
                        auto& common=joined[i];
                        const auto& alternative=branch_domains[i];
                        common.lower=common.lower&&alternative.lower;
                        common.upper=common.upper&&alternative.upper;
                        if(common.lower)common.lo=std::min(common.lo,alternative.lo);
                        if(common.upper)common.hi=std::max(common.hi,alternative.hi);
                    }
                }
                ++result.joined_disjunctions;
                if(!survives){consistent=false;break;}
                // The union covers every feasible branch. Check its interval
                // consequences against the original unconditional rows.
                if(!propagate(joined,rows)){consistent=false;break;}
                domains=std::move(joined);
            }
        } catch(const DisjunctionWindowExpired&) {
            // Retain only intervals obtained from fully processed disjunctions.
        }
        disjunction_deadline=Clock::time_point::max();
        return consistent;
    }
    bool choose_cutset(const std::vector<Domain>& domains) {
        std::vector<bool> bounded(variables.size()),selected(variables.size());
        for(unsigned v=0;v<variables.size();++v)
            bounded[v]=domains[v].lower&&domains[v].upper&&domains[v].hi-domains[v].lo<=65535;
        for(const auto& monomial:nonlinear){
            unsigned unbounded_degree=0;
            for(const auto& power:monomial)if(!bounded[power.first])unbounded_degree+=power.second;
            if(unbounded_degree>1)return false;
        }
        for(;;){
            check_time();std::vector<double> scores(variables.size());bool covered=true;
            for(const auto& monomial:nonlinear){
                unsigned remaining_degree=0;
                for(const auto& power:monomial)if(!selected[power.first])remaining_degree+=power.second;
                if(remaining_degree<=1)continue;
                covered=false;
                for(const auto& power:monomial)if(bounded[power.first]&&!selected[power.first])
                    scores[power.first]+=power.second;
            }
            if(covered)return true;
            unsigned best=variables.size();double score=0;
            for(unsigned v=0;v<variables.size();++v)if(scores[v]>0){
                mpz_class width=domains[v].hi-domains[v].lo+1;
                const double candidate=scores[v]/std::log2(width.get_d()+1);
                if(candidate>score){score=candidate;best=v;}
            }
            if(best==variables.size())return false;
            selected[best]=true;cutset.push_back(best);
        }
    }
    bool affordable(const std::vector<Domain>& domains) const {
        constexpr uint64_t max_leaves=50000,max_nodes=200000;
        mpz_class product=1;
        for(unsigned v:cutset){product*=domains[v].hi-domains[v].lo+1;if(product>max_leaves)break;}
        if(product<=max_leaves)return true;
        uint64_t nodes=0,leaves=0;
        const auto start=std::chrono::steady_clock::now();
        const double seconds=std::min(2.0,remaining()*.1);
        auto count=[&](auto&& self,unsigned depth,std::vector<Domain> branch)->bool {
            check_time();
            if(++nodes>max_nodes||std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()>=seconds)return false;
            if(!propagate(branch,rows))return true;
            if(depth==cutset.size())return ++leaves<=max_leaves;
            const unsigned v=cutset[depth];const mpz_class upper=branch[v].hi;
            for(mpz_class value=branch[v].lo;value<=upper;++value){
                auto child=branch;child[v].lo=child[v].hi=value;
                if(!self(self,depth+1,std::move(child)))return false;
            }
            return true;
        };
        return count(count,0,domains);
    }
    z3::check_result leaf(std::vector<Domain> domains) {
        check_time();++result.branches;
        // Substituted ASTs die with each leaf; their numeric ids can be reused.
        // The cache must never associate a later leaf with an old polynomial.
        polynomial_cache.clear();
        z3::expr_vector from(context),to(context),residual(context);
        for(unsigned v=0;v<variables.size();++v)if(domains[v].lower&&domains[v].upper&&domains[v].lo==domains[v].hi){
            from.push_back(variables[v]);to.push_back(context.int_val(domains[v].lo.get_str().c_str()));}
        auto leaf_rows=rows;
        z3::goal goal(context);
        for(auto e:formula){check_time();e=e.substitute(from,to).simplify();residual.push_back(e);goal.add(e);inspect(e,true,leaf_rows,false);}
        if(!propagate(domains,leaf_rows))return z3::unsat;
        if(!z3::probe(context,"is-qflia")(goal)){
            result.reason="finite-cover residual is not QF_LIA";return z3::unknown;
        }
        z3::solver solver(context,"QF_LIA");solver.add(residual);
        for(unsigned i=0;i<from.size();++i)solver.add(from[i]==to[i]);
        const double left=remaining();
        if(std::isfinite(left)){
            const double milliseconds=std::floor(left*1000);
            if(milliseconds<1)throw Expired{};
            solver.set("timeout",unsigned(std::min(milliseconds,double(std::numeric_limits<unsigned>::max()))));
        }
        const auto answer=solver.check();check_time();
        if(answer==z3::sat)result.model=std::make_unique<z3::model>(solver.get_model());
        if(answer==z3::unknown)result.reason=solver.reason_unknown();
        return answer;
    }
    z3::check_result search(unsigned depth,std::vector<Domain> domains) {
        check_time();if(!propagate(domains,rows))return z3::unsat;
        if(depth==cutset.size())return leaf(std::move(domains));
        const unsigned v=cutset[depth];const mpz_class upper=domains[v].hi;
        for(mpz_class value=domains[v].lo;value<=upper;++value){
            check_time();auto branch=domains;branch[v].lower=branch[v].upper=true;branch[v].lo=branch[v].hi=value;
            const auto answer=search(depth+1,std::move(branch));
            if(answer!=z3::unsat)return answer;
        }
        return z3::unsat;
    }

    // A single global nonlinear cover overapproximates which monomials matter.
    // Specialize the full formula under an exhaustive finite guard partition
    // before rebuilding the cover. Appended equalities also restore SAT models.
    void try_guarded_cover(const std::vector<Domain>& domains) {
        if (!guard_depth || (integer_guards.empty() && boolean_guards.empty())) return;
        struct Guard { z3::expr symbol; unsigned width; unsigned occurrences; mpz_class lo; };
        std::vector<Guard> guards;
        for (const auto& [id, occurrences] : integer_guards) {
            check_time();
            const auto& domain=domains[id];
            if (domain.lower && domain.upper && domain.hi-domain.lo<8) {
                const mpz_class width=domain.hi-domain.lo+1;
                guards.push_back({variables[id],unsigned(width.get_ui()),occurrences,domain.lo});
            }
        }
        for (const auto& item : boolean_guards) {
            check_time();
            const auto& guard=item.second;
            guards.push_back({guard.first,2,guard.second,0});
        }
        std::stable_sort(guards.begin(),guards.end(),[](const Guard& a,const Guard& b){
            if (a.width!=b.width) return a.width<b.width;
            return a.occurrences>b.occurrences;
        });
        const auto started=std::chrono::steady_clock::now();
        const double budget=std::min(.75,remaining()*.25);
        auto left=[&](){
            return std::min(remaining(),budget-std::chrono::duration<double>(
                std::chrono::steady_clock::now()-started).count());
        };
        for (size_t i=0;i<std::min<size_t>(3,guards.size());++i) {
            const auto& guard=guards[i];
            if (!(left()>.001)) break;
            ++result.guard_splits;
            bool all_unsat=true;
            z3::expr_vector from(context);from.push_back(guard.symbol);
            for (unsigned k=0;k<guard.width;++k) {
                const double seconds=left()/double(guard.width-k);
                if (!(seconds>.001)) {all_unsat=false;break;}
                const mpz_class integer_value=guard.lo+k;
                auto value=guard.symbol.is_bool()?context.bool_val(k!=0)
                    :context.int_val(integer_value.get_str().c_str());
                z3::expr_vector to(context),specialized(context);
                to.push_back(value);
                for (auto assertion:formula) {
                    check_time();
                    if (!(left()>0)) return;
                    specialized.push_back(assertion.substitute(from,to).simplify());
                }
                specialized.push_back(guard.symbol==value);
                const double child_seconds=std::min(seconds,left());
                if (!(child_seconds>.001)) {all_unsat=false;break;}
                auto child=FiniteCover(context,specialized,child_seconds,guard_depth-1).run();
                result.branches+=child.branches;
                result.guard_splits+=child.guard_splits;
                if (!(left()>0)) return;
                if (child.answer==z3::sat && child.model) {
                    result.applicable=true;
                    result.answer=z3::sat;
                    result.reason="finite guard specialization";
                    result.model=std::move(child.model);
                    return;
                }
                if (child.answer!=z3::unsat) all_unsat=false;
            }
            if (all_unsat) {
                result.applicable=true;
                result.answer=z3::unsat;
                result.reason="exhaustive finite guard specialization";
                return;
            }
        }
    }

    z3::expr rebuild(const z3::expr& expression, const z3::expr_vector& args) const {
        if (expression.is_and()) return z3::mk_and(args);
        if (expression.is_or()) return z3::mk_or(args);
        return expression.decl()(args);
    }

    z3::expr fresh_integer(SymbolicEncoding& encoding, const char* prefix) {
        for (;;) {
            check_time();
            z3::expr result(context,Z3_mk_fresh_const(context,prefix,context.int_sort()));
            if (encoding.names.insert(result.decl().name().str()).second) return result;
        }
    }

    void collect_names(SymbolicEncoding& encoding) const {
        std::set<unsigned> visited;
        std::vector<z3::expr> pending;
        for (const auto& expr : input) pending.push_back(expr);
        while (!pending.empty()) {
            check_time();
            const auto expr = pending.back();
            pending.pop_back();
            if (!visited.insert(expr.id()).second) continue;
            if (!expr.is_app()) throw Unsupported("symbolic cover requires a quantifier-free source");
            if (expr.decl().decl_kind()==Z3_OP_UNINTERPRETED)
                encoding.names.insert(expr.decl().name().str());
            for (const auto& arg : expr.args()) pending.push_back(arg);
        }
    }

    // Keep the condition and both values, including when an ITE is nested
    // inside a product. Only its integer result becomes a fresh coordinate.
    z3::expr lift_ite(const z3::expr& expression, SymbolicEncoding& encoding,
                      std::map<unsigned,z3::expr>& cache, unsigned depth) {
        check_time();
        if (depth>256) throw Unsupported("symbolic cover source depth limit");
        if (const auto found=cache.find(expression.id()); found!=cache.end()) return found->second;
        if (!expression.is_app()) throw Unsupported("symbolic cover requires a quantifier-free source");
        z3::expr_vector args(context);
        for (const auto& child : expression.args()) args.push_back(lift_ite(child,encoding,cache,depth+1));
        auto value = expression;
        if (expression.is_int()&&expression.decl().decl_kind()==Z3_OP_ITE) {
            value=fresh_integer(encoding,"omt-finite-ite");
            encoding.definitions.emplace_back(value,expression);
            formula.push_back(z3::ite(args[0],value==args[1],value==args[2]));
        } else if (!args.empty()) value=rebuild(expression,args);
        cache.emplace(expression.id(),value);
        return value;
    }

    z3::expr numeral(const mpz_class& value) const {
        return context.int_val(value.get_str().c_str());
    }

    z3::expr product_value(const Monomial& term, SymbolicEncoding& encoding,
                           const std::vector<Domain>& domains) {
        check_time();
        if (degree(term)==1) return variables[term.begin()->first];
        if (const auto found=encoding.products.find(term); found!=encoding.products.end()) return found->second;
        auto p=fresh_integer(encoding,"omt-finite-product");
        encoding.products.emplace(term,p);
        auto zero=context.bool_val(false), negative=context.bool_val(false);
        unsigned unbounded_degree=0;
        std::optional<unsigned> pivot;
        mpz_class width=32;
        for (const auto& [v,power] : term) {
            const auto& d=domains[v];
            zero=zero||(variables[v]==0);
            if (power%2) negative=negative!=(variables[v]<0);
            if (!d.lower||!d.upper||d.hi-d.lo+1>32) unbounded_degree+=power;
            else if (!pivot||d.hi-d.lo+1<width) {
                pivot=v;
                width=d.hi-d.lo+1;
            }
        }
        encoding.assertions.push_back(z3::ite(zero,p==0,z3::ite(negative,p<=-1,p>=1)));
        if (unbounded_degree<=1&&pivot) {
            auto factors=term;
            if (--factors[*pivot]==0) factors.erase(*pivot);
            const auto tail=product_value(factors,encoding,domains);
            const auto& d=domains[*pivot];
            const auto x=variables[*pivot];
            if (encoding.bounded_symbols.insert(*pivot).second)
                encoding.assertions.push_back(x>=numeral(d.lo)&&x<=numeral(d.hi));
            for (mpz_class k=d.lo;k<=d.hi;++k) {
                check_time();
                const auto constant=numeral(k);
                encoding.assertions.push_back(z3::implies(x==constant,p==constant*tail));
            }
            ++encoding.exact_products;
        }
        if (encoding.assertions.size()>45000) throw Unsupported("symbolic cover encoding size");
        return p;
    }

    z3::expr linearized(const z3::expr& expression, SymbolicEncoding& encoding,
                        const std::vector<Domain>& domains, std::map<unsigned,z3::expr>& cache,
                        unsigned depth) {
        check_time();
        if (depth>256) throw Unsupported("symbolic cover projection depth limit");
        if (const auto found=cache.find(expression.id()); found!=cache.end()) return found->second;
        auto translated=expression;
        if (expression.is_int()) {
            z3::expr_vector terms(context);
            for (const auto& [powers, coefficient] : polynomial(expression)) {
                check_time();
                const auto c=numeral(coefficient);
                terms.push_back(powers.empty()?c:c*product_value(powers,encoding,domains));
            }
            translated=terms.empty()?context.int_val(0):z3::sum(terms);
        } else if (expression.is_bool()&&!expression.is_const()) {
            z3::expr_vector args(context);
            for (const auto& child : expression.args())
                args.push_back(linearized(child,encoding,domains,cache,depth+1));
            translated=rebuild(expression,args);
        }
        cache.emplace(expression.id(),translated);
        return translated;
    }

    std::string symbolic_evidence(const SymbolicEncoding& encoding, const std::vector<Domain>& domains) {
        using guarded_product_detail::quoted;
        std::ostringstream out;
        out<<"{\"conditionals\":[";
        bool first=true;
        for (const auto& [symbol, original] : encoding.definitions) {
            check_time();
            if (!first) out<<',';
            first=false;
            out<<'['<<quoted(symbol.to_string())<<','<<quoted(original.to_string())<<']';
        }
        out<<"],\"products\":[";
        first=true;
        for (const auto& [monomial, symbol] : encoding.products) {
            check_time();
            if (!first) out<<',';
            first=false;
            out<<'['<<quoted(symbol.to_string())<<",[";
            bool first_factor=true;
            for (const auto& [id, exponent] : monomial) {
                if (!first_factor) out<<',';
                first_factor=false;
                out<<'['<<quoted(variables[id].to_string())<<','<<exponent<<']';
            }
            out<<"]]";
        }
        out<<"],\"intervals\":[";
        first=true;
        for (unsigned id : encoding.bounded_symbols) {
            check_time();
            if (!first) out<<',';
            first=false;
            out<<'['<<quoted(variables[id].to_string())<<','<<quoted(domains[id].lo.get_str())
               <<','<<quoted(domains[id].hi.get_str())<<']';
        }
        out<<"]}";
        return out.str();
    }
    struct AffineCoordinate {
        unsigned symbol;
        mpz_class scale, shift;
        Domain bounds;
    };

    static bool numeral_expression(const z3::expr& expression,unsigned depth=0) {
        if (expression.is_numeral()) return true;
        if (depth==8||!expression.is_app()||!expression.is_int()) return false;
        const auto op=expression.decl().decl_kind();
        if (op!=Z3_OP_ADD&&op!=Z3_OP_SUB&&op!=Z3_OP_UMINUS&&op!=Z3_OP_MUL) return false;
        for (const auto& child:expression.args())
            if (!numeral_expression(child,depth+1)) return false;
        return true;
    }

    bool few_nonlinear_products() const {
        std::set<unsigned> seen;
        std::vector<z3::expr> pending;
        for (const auto& expression:input) pending.push_back(expression);
        unsigned products=0;
        const auto deadline=Clock::now()+std::chrono::milliseconds(40);
        while (!pending.empty()) {
            check_time();
            if (Clock::now()>=deadline) throw Expired{};
            const auto term=pending.back();
            pending.pop_back();
            if (!term.is_app()||!seen.insert(term.id()).second) continue;
            const auto op=term.decl().decl_kind();
            unsigned factors=0;
            for (const auto& child : term.args()) {
                if ((op==Z3_OP_MUL||op==Z3_OP_POWER)&&!numeral_expression(child)) ++factors;
                pending.push_back(child);
            }
            const bool nonlinear=(op==Z3_OP_MUL&&factors>=2)
                ||(op==Z3_OP_POWER&&factors&&term.num_args()==2);
            if (nonlinear&&++products>8) return false;
        }
        return products>0;
    }

    AffineCoordinate coordinate(unsigned symbol,const mpz_class& scale,const mpz_class& shift,
                                const std::vector<Domain>& domains) const {
        AffineCoordinate result{symbol,scale,shift,domains[symbol]};
        if (scale<0) {
            std::swap(result.bounds.lower,result.bounds.upper);
            std::swap(result.bounds.lo,result.bounds.hi);
        }
        result.bounds.lo=scale*result.bounds.lo+shift;
        result.bounds.hi=scale*result.bounds.hi+shift;
        return result;
    }

    z3::expr coordinate_upper(const AffineCoordinate& coordinate,const mpz_class& limit) const {
        const mpz_class numerator=limit-coordinate.shift;
        mpz_class quotient;
        if (coordinate.scale>0) {
            mpz_fdiv_q(quotient.get_mpz_t(),numerator.get_mpz_t(),coordinate.scale.get_mpz_t());
            return variables[coordinate.symbol]<=numeral(quotient);
        }
        mpz_cdiv_q(quotient.get_mpz_t(),numerator.get_mpz_t(),coordinate.scale.get_mpz_t());
        return variables[coordinate.symbol]>=numeral(quotient);
    }

    // The magnitude of this pivot is positive. floor(K/x) is constant on
    // [x, floor(K/q)]; if q=0 the interval continues to the domain boundary.
    z3::expr positive_factor_cells(const AffineCoordinate& x,const AffineCoordinate& y,
                                   const mpz_class& limit,OmtProductThresholdResult& threshold) {
        const bool positive_limit=limit>=0;
        const mpz_class dividend=positive_limit?limit:mpz_class(-limit-1);
        mpz_class start=x.bounds.lower?std::max(mpz_class(1),x.bounds.lo):mpz_class(1);
        z3::expr_vector alternatives(context);
        while (!x.bounds.upper||start<=x.bounds.hi) {
            check_time();
            if (threshold.boxes>=4096) throw Unsupported("product threshold has too many quotient intervals");
            ++threshold.boxes;
            const mpz_class quotient=dividend/start;
            std::optional<mpz_class> end;
            if (quotient>0) end=mpz_class(dividend/quotient);
            if (x.bounds.upper&&(!end||x.bounds.hi<*end)) end=x.bounds.hi;
            const mpz_class upper=positive_limit?quotient:mpz_class(-quotient-1);
            auto cell=!coordinate_upper(x,start-1)&&coordinate_upper(y,upper);
            if (end) cell=cell&&coordinate_upper(x,*end);
            alternatives.push_back(cell);
            if (!end) break;
            start=*end+1;
        }
        return alternatives.empty()?context.bool_val(false):z3::mk_or(alternatives);
    }

    z3::expr product_upper(AffineCoordinate x,AffineCoordinate y,const mpz_class& limit,
                          const std::vector<Domain>& domains,OmtProductThresholdResult& threshold) {
        if (x.symbol==y.symbol) {
            // Squared single-variable thresholds always use the same coordinate twice.
            if (limit<0) return context.bool_val(false);
            mpz_class root;
            mpz_sqrt(root.get_mpz_t(),limit.get_mpz_t());
            return !coordinate_upper(x,-root-1)&&coordinate_upper(x,root);
        }
        const bool y_bounded=y.bounds.lower&&y.bounds.upper;
        const bool x_bounded=x.bounds.lower&&x.bounds.upper;
        if (y_bounded&&(!x_bounded||y.bounds.hi-y.bounds.lo<x.bounds.hi-x.bounds.lo)) std::swap(x,y);
        const auto positive=positive_factor_cells(x,y,limit,threshold);
        const auto negative=positive_factor_cells(coordinate(x.symbol,-x.scale,-x.shift,domains),
                                                  coordinate(y.symbol,-y.scale,-y.shift,domains),limit,threshold);
        if (limit<0) return positive||negative;
        return positive||negative||(!coordinate_upper(x,-1)&&coordinate_upper(x,0));
    }

    z3::expr threshold_linear_atom(const Polynomial& polynomial,const mpz_class& constant,bool equality) {
        const auto r=row(polynomial,1,false);
        if (r.coefficients.empty()) return context.bool_val(equality?constant==0:constant<=0);
        auto term=r.coefficients.begin();
        const auto scale=term->second;
        auto difference=variables[term->first];
        if (r.coefficients.size()==2&&std::next(term)->second==-scale)
            difference=difference-variables[std::next(term)->first];
        else if (r.coefficients.size()!=1)
            throw Unsupported("linear atom is outside integer difference logic");
        const mpz_class numerator=-constant;
        mpz_class limit;
        if (equality) {
            if (numerator%scale!=0) return context.bool_val(false);
            limit=numerator/scale;
            return difference==numeral(limit);
        }
        if (scale>0) {
            mpz_fdiv_q(limit.get_mpz_t(),numerator.get_mpz_t(),scale.get_mpz_t());
            return difference<=numeral(limit);
        }
        mpz_cdiv_q(limit.get_mpz_t(),numerator.get_mpz_t(),scale.get_mpz_t());
        return difference>=numeral(limit);
    }

    z3::expr threshold_poly_atom(const Polynomial& polynomial,bool equality,
                                 const std::vector<Domain>& domains,OmtProductThresholdResult& threshold) {
        mpz_class constant;
        if (const auto it=polynomial.find({}); it!=polynomial.end()) constant=it->second;
        const Monomial* product=nullptr;
        mpz_class scale;
        std::map<unsigned,mpz_class> linear_coefficients;
        for (const auto& [term,coefficient]:polynomial) {
            if (term.empty()) continue;
            if (degree(term)==1) linear_coefficients.emplace(term.begin()->first,coefficient);
            else if (!product&&degree(term)==2) { product=&term;scale=coefficient; }
            else throw Unsupported("sum of nonlinear products in product threshold");
        }
        if (!product) return threshold_linear_atom(polynomial,constant,equality);
        for (const auto& [variable,unused]:linear_coefficients)
            if (!product->count(variable)) throw Unsupported("unrelated affine term in product threshold");
        ++threshold.products;
        threshold.shifted_products+=!linear_coefficients.empty();
        const unsigned a=product->begin()->first,b=product->rbegin()->first;
        // One mixed term and its two affine terms form a product of shifted
        // coordinates. Multiplying by the mixed coefficient reverses order if negative.
        const mpz_class ca=linear_coefficients[a],cb=linear_coefficients[b];
        const auto left=a==b?coordinate(a,2*scale,ca,domains):coordinate(a,scale,cb,domains);
        const auto right=a==b?left:coordinate(b,scale,ca,domains);
        const mpz_class bound=a==b?mpz_class(ca*ca-4*scale*constant):mpz_class(ca*cb-scale*constant);
        if (!equality)
            return scale>0?product_upper(left,right,bound,domains,threshold)
                          :!product_upper(left,right,bound-1,domains,threshold);
        return product_upper(left,right,bound,domains,threshold)
               &&!product_upper(left,right,bound-1,domains,threshold);
    }

    z3::expr threshold_rewrite(const z3::expr& expression,const std::vector<Domain>& domains,
                              OmtProductThresholdResult& threshold,std::map<unsigned,z3::expr>& cache,
                              unsigned depth) {
        check_time();
        if (depth>256) throw Unsupported("product threshold formula depth limit");
        if (const auto found=cache.find(expression.id());found!=cache.end()) return found->second;
        auto answer=expression;
        if (expression.num_args()==2&&expression.arg(0).is_int()&&expression.arg(1).is_int()) {
            const auto kind=expression.decl().decl_kind();
            const bool equality=kind==Z3_OP_EQ||kind==Z3_OP_DISTINCT;
            if (!equality&&kind!=Z3_OP_LE&&kind!=Z3_OP_LT&&kind!=Z3_OP_GE&&kind!=Z3_OP_GT)
                throw Unsupported("integer predicate outside product threshold");
            const bool reverse=kind==Z3_OP_GE||kind==Z3_OP_GT;
            auto p=polynomial(expression.arg(reverse?1:0));
            add(p,polynomial(expression.arg(reverse?0:1)),-1);
            if (kind==Z3_OP_LT||kind==Z3_OP_GT) add(p,Polynomial{{{},1}});
            answer=threshold_poly_atom(p,equality,domains,threshold);
            if (kind==Z3_OP_DISTINCT) answer=!answer;
        } else if (!expression.is_const()) {
            z3::expr_vector args(context);
            for (const auto& child:expression.args()) {
                if (!child.is_bool()) throw Unsupported("non-Boolean child in product threshold");
                args.push_back(threshold_rewrite(child,domains,threshold,cache,depth+1));
            }
            answer=rebuild(expression,args);
        }
        cache.emplace(expression.id(),answer);
        return answer;
    }

public:
    FiniteCover(z3::context& c,const z3::expr_vector& f,double seconds,unsigned guard_depth=2,bool join=false)
        :context(c),input(f),allowance(seconds),guard_depth(guard_depth),join_disjunctions(join){}
    OmtCutsetResult run() {
        try{
            check_time();
            for(auto e:input){check_time();e=e.simplify();formula.push_back(e);inspect(e,true,rows);}
            std::vector<Domain> domains(variables.size());
            if(!propagate(domains,rows)){result.applicable=true;result.answer=z3::unsat;}
            else if(join_disjunctions&&!propagate_disjunctions(domains)){
                result.applicable=true;
                result.answer=z3::unsat;
                result.reason="disjunction intervals contradict the strict objective query";
            }
            else if(!choose_cutset(domains)){
                result.reason="no small finite variable cover eliminates every nonlinear monomial";
                try_guarded_cover(domains);
            }
            else if(!affordable(domains))result.reason="finite cover exceeds bounded preflight effort";
            else {result.applicable=true;result.answer=search(0,std::move(domains));}
            check_time();
        }catch(const Expired&){result.answer=z3::unknown;result.model.reset();result.reason="finite-cover time allowance exhausted";}
        catch(const Unsupported& e){result.answer=z3::unknown;result.model.reset();result.reason=e.what();}
        catch(const z3::exception& e){result.answer=z3::unknown;result.model.reset();result.reason=e.msg();}
        return std::move(result);
    }

    OmtSymbolicCoverResult run_symbolic() {
        OmtSymbolicCoverResult result;
        try {
            SymbolicEncoding encoding(context);
            collect_names(encoding);
            std::map<unsigned,z3::expr> lifted;
            for (const auto& e : input) {
                const auto assertion=lift_ite(e,encoding,lifted,0);
                formula.push_back(assertion);
            }
            for (const auto& e : formula) inspect(e,true,rows,false);
            std::vector<Domain> domains(variables.size());
            // If propagation detects a contradiction, replay the affine
            // assertions in the projected solver without adding new bounds.
            if (!propagate(domains,rows)) domains=std::vector<Domain>(variables.size());
            std::map<unsigned,z3::expr> projection;
            z3::expr_vector hard(context);
            for (const auto& e : formula) hard.push_back(linearized(e,encoding,domains,projection,0));
            z3::solver solver(context,"QF_LIA");
            solver.add(hard);
            solver.add(encoding.assertions);
            const double milliseconds=std::floor(remaining()*1000);
            if (milliseconds<1) throw Expired{};
            solver.set("timeout",unsigned(std::min(milliseconds,double(std::numeric_limits<unsigned>::max()))));
            ++result.queries;
            const auto answer=solver.check();
            check_time();
            result.exact_products=encoding.exact_products;
            result.relaxed_products=encoding.products.size()-encoding.exact_products;
            if (answer==z3::unsat) {
                result.script=solver.to_smt2();
                result.certificate=symbolic_evidence(encoding,domains);
                check_time();
                result.proved=true;
            } else result.reason=answer==z3::unknown?solver.reason_unknown():"symbolic relaxation has a model";
        } catch (const Expired&) {
            result.reason="symbolic cover time allowance exhausted";
        } catch (const std::exception& error) {
            result.reason=error.what();
        }
        return result;
    }


    OmtProductThresholdResult run_product_threshold(bool recover_model) {
        OmtProductThresholdResult threshold;
        try {
            if (!few_nonlinear_products()) throw Unsupported("outside small product threshold preflight");
            const double preparation_ms=std::floor(std::min(.30,remaining()*.45)*1000);
            if (preparation_ms<1) throw Expired{};
            z3::goal goal(context);
            goal.add(input);
            z3::tactic simplify(context,"simplify");
            const auto prepare=simplify
                & z3::tactic(context,"propagate-values") & z3::tactic(context,"solve-eqs")
                & simplify & z3::tactic(context,"elim-term-ite") & simplify;
            const auto prepared=z3::try_for(prepare,unsigned(preparation_ms))(goal);
            if (prepared.size()!=1) throw Unsupported("product threshold requires one preprocessed goal");
            z3::goal normalized=prepared[0];
            for (unsigned i=0;i<normalized.size();++i) {
                formula.push_back(normalized[i]);
                inspect(formula.back(),true,rows,false);
            }
            std::vector<Domain> domains(variables.size());
            if (!propagate(domains,rows)) domains=std::vector<Domain>(variables.size());
            std::map<unsigned,z3::expr> cache;
            z3::expr_vector reduced(context);
            for (const auto& expression:formula)
                reduced.push_back(threshold_rewrite(expression,domains,threshold,cache,0));
            if (!threshold.products) throw Unsupported("no nonlinear threshold in preprocessed goal");
            z3::solver solver(context,"QF_IDL");
            solver.add(reduced);
            const double milliseconds=std::floor(remaining()*1000);
            if (milliseconds<1) throw Expired{};
            solver.set("timeout",unsigned(std::min(milliseconds,double(std::numeric_limits<unsigned>::max()))));
            ++threshold.queries;
            const auto answer=solver.check();
            check_time();
            if (answer==z3::unsat) {
                threshold.script=solver.to_smt2();
                check_time();
                threshold.proved=true;
            } else if (answer==z3::sat&&recover_model) {
                auto original=normalized.convert_model(solver.get_model());
                check_time();
                threshold.model=std::make_unique<z3::model>(std::move(original));
            } else threshold.reason=answer==z3::unknown?solver.reason_unknown():"difference query has a model";
        } catch (const Expired&) {
            threshold.reason="product threshold allowance exhausted";
        } catch (const std::exception& error) {
            threshold.reason=error.what();
        }
        return threshold;
    }
};
}

OmtCutsetResult solve_omt_finite_cutset(z3::context& context,const z3::expr_vector& formula,double seconds,bool join_disjunctions) {
    if(!(seconds>0)||std::isnan(seconds))return {};
    return FiniteCover(context,formula,seconds,2,join_disjunctions).run();
}
OmtSymbolicCoverResult refute_omt_symbolic_cover(const z3::expr_vector& formula,double seconds) {
    if (!std::isfinite(seconds)||seconds<=0) return {};
    return FiniteCover(formula.ctx(),formula,seconds,0,false).run_symbolic();
}
OmtProductThresholdResult solve_omt_product_threshold(const z3::expr_vector& formula,double seconds,
                                                      bool recover_model) {
    if (!std::isfinite(seconds)||seconds<=0) return {};
    return FiniteCover(formula.ctx(),formula,seconds,0,false).run_product_threshold(recover_model);
}
}
