#include "nia_omt_optimize.h"
#include "nia_ls.h"
#include "nia_omt_input.h"
#include "nia_omt_repair.h"
#include "nia_omt_neighborhood.h"
#include "nia_omt_feasibility.h"
#include "nia_omt_large_target.h"
#include "nia_omt_unbounded.h"
#include "nia_omt_optimality.h"
#include "nia_omt_slack_repair.h"
#include "nia_omt_affine_face.h"
#include "nia_omt_goal_score.h"
#include "nia_omt_goal_seed.h"
#include "nia_omt_step_domains.h"
#include "nia_omt_operator_bandit.h"
#include "nia_omt_objective_frontier.h"
#include "nia_omt_optimality_schedule.h"
#include "nia_linear_initialize.h"
#include <algorithm>
#include <gmpxx.h>
#include <set>
#include <numeric>
#include <cmath>
#include <iomanip>
#include <sstream>
#include <unordered_map>
#include <functional>
#include <filesystem>
#include <memory>
#include <optional>
#include <thread>
#include <cerrno>
#include <sys/stat.h>

namespace nia { namespace {
using Int = mpz_class;
using Assignment = std::vector<__int128_t>;
using Move = std::vector<std::pair<size_t,__int128_t>>;
Int integer(__int128_t v) { return Int(format_omt_integer(v)); }
std::string quote(const std::string& s) {
    std::ostringstream out; out << '"';
    for (unsigned char c:s) {
        if(c=='"'||c=='\\') out << '\\' << char(c);
        else if(c<32) out << "\\u" << std::hex << std::setw(4) << std::setfill('0') << unsigned(c) << std::dec;
        else out << char(c);
    }
    out << '"'; return out.str();
}
Int power(const Int& x, unsigned p) { Int r; mpz_pow_ui(r.get_mpz_t(),x.get_mpz_t(),p); return r; }
Int monomial(const term& t,const Assignment& x) {
    Int r=1; for(auto& f:t.var_epxs) r*=power(integer(x[f.var_index]),f.exponent); return r;
}
// Independent full recomputation: no optimization delta caches or legacy
// floating point powers are trusted when accepting an incumbent.
Int validate(const ls_solver& s,const Assignment& x,const std::function<bool()>& within = {}) {
    auto check_budget=[&](){if(within&&!within())throw std::runtime_error("candidate validation exhausted its allowance");};
    check_budget();
    if(x.size()!=s._num_vars) throw std::runtime_error("invalid assignment size");
    std::vector<Int> terms; for(auto& t:s._terms){check_budget();terms.push_back(monomial(t,x));}
    for(size_t v=0;v<x.size();++v)
        if(!s._vars[v].is_nia && x[v]!=1 && x[v]!=-1) throw std::runtime_error("invalid Boolean assignment");
    for(size_t c=0;c<s._clauses.size();++c) {
        check_budget();
        bool sat=false;
        for(int id:s._clauses[c].literals) {
            auto& l=s._lits[std::abs(id)]; bool truth;
            if(l.is_nia_lit) {
                Int d=integer(l.key); for(auto& ct:l.coff_terms) d+=integer(ct.coff)*terms[ct.term_idx];
                truth=l.is_equal?d==0:d<=0;
            } else truth=x[size_t(l.delta)]>0;
            if(truth==(id>0)) { sat=true; break; }
        }
        if(!sat) throw std::runtime_error("candidate failed exact validation at clause "+std::to_string(c));
    }
    Int objective=integer(s.omt_objective_constant);
    for(auto& ct:s.omt_objective_terms) objective+=integer(ct.coff)*terms[ct.term_idx];
    check_budget();
    return objective;
}

std::vector<int> select_guard_conditions(const ls_solver& solver, const Assignment& incumbent,
                                         const std::function<bool()>& available) {
    std::set<int> objective_variables;
    for (const auto& coefficient : solver.omt_objective_terms)
        for (const auto& factor : solver._terms[coefficient.term_idx].var_epxs)
            objective_variables.insert(factor.var_index);
    std::map<int, Int> terms;
    std::map<int, bool> truth;
    std::map<int, size_t> witnesses, occurrences;
    auto holds = [&](int id) {
        const int index = std::abs(id);
        auto [entry, evaluate] = truth.try_emplace(index, false);
        if (evaluate) {
            const auto& literal = solver._lits[index];
            if (literal.is_nia_lit) {
                Int value = integer(literal.key);
                for (const auto& coefficient : literal.coff_terms) {
                    auto [term, compute] = terms.try_emplace(coefficient.term_idx);
                    if (compute) term->second = monomial(solver._terms[coefficient.term_idx], incumbent);
                    value += integer(coefficient.coff) * term->second;
                }
                entry->second = literal.is_equal ? value == 0 : value <= 0;
            } else entry->second = incumbent[size_t(literal.delta)] > 0;
        }
        return entry->second == (id > 0);
    };
    for (const auto& clause : solver._clauses) {
        if (!available()) break;
        if (clause.literals.size() < 2) continue;
        int witness = 0;
        bool unique = true;
        for (const int id : clause.literals) {
            ++occurrences[id];
            if (!unique || !holds(id)) continue;
            if (witness) unique = false;
            else witness = id;
        }
        if (!unique || !witness) continue;
        const auto& literal = solver._lits[std::abs(witness)];
        if (!literal.is_nia_lit || literal.coff_terms.empty()) continue;
        bool objective_dependent = false;
        for (const auto& coefficient : literal.coff_terms)
            for (const auto& factor : solver._terms[coefficient.term_idx].var_epxs)
                objective_dependent |= objective_variables.count(factor.var_index) != 0;
        if (!objective_dependent) ++witnesses[witness];
    }
    std::vector<int> conditions;
    for (const auto& witness : witnesses) {
        conditions.push_back(witness.first);
        occurrences.try_emplace(-witness.first, 0);
    }
    const size_t keep = std::min<size_t>(6, conditions.size());
    std::partial_sort(conditions.begin(), conditions.begin() + keep, conditions.end(), [&](int a, int b) {
        if (witnesses.at(a) != witnesses.at(b)) return witnesses.at(a) > witnesses.at(b);
        if (occurrences.at(-a) != occurrences.at(-b)) return occurrences.at(-a) > occurrences.at(-b);
        return a < b;
    });
    conditions.resize(keep);
    return conditions;
}

void record_ray_stat(uint64_t& value, uint64_t amount = 1) {
    value = amount > UINT64_MAX - value ? UINT64_MAX : value + amount;
}
OmtSlicePressure source_clause_weights(const ls_solver& solver,
                                      const std::vector<std::pair<size_t,double>>& clauses,
                                      const std::function<bool()>& available) {
    OmtSlicePressure result;
    for(const auto& [c,strength]:clauses){
        std::set<size_t> variables;
        for(int id:solver._clauses[c].literals){
            if(!available())return result;
            const auto& literal=solver._lits[std::abs(id)];
            if(!literal.is_nia_lit)variables.insert(size_t(literal.delta));
            else for(const auto& coefficient:literal.coff_terms){
                if(!available())return result;
                for(const auto& factor:solver._terms[coefficient.term_idx].var_epxs){
                    if(!available())return result;
                    variables.insert(factor.var_index);
                }
            }
        }
        if(variables.empty())continue;
        const double weight=strength/std::sqrt(double(variables.size()));
        for(size_t v:variables){
            if(!available())return result;
            const auto& variable=solver._vars[v];
            result[{variable.var_name,variable.is_nia}]+=weight;
        }
    }
    return result;
}

OmtSlicePressure slice_pressure(const ls_solver& solver, const std::vector<uint64_t>& pressure,
                               const std::function<bool()>& available) {
    std::vector<size_t> obstructing;
    for(size_t c=0;c<pressure.size();++c){
        if(c%128==0&&!available())return {};
        if(pressure[c])obstructing.push_back(c);
    }
    const size_t count=std::min<size_t>(16,obstructing.size());
    std::partial_sort(obstructing.begin(),obstructing.begin()+count,obstructing.end(),[&](size_t a,size_t b){
        return pressure[a]!=pressure[b]?pressure[a]>pressure[b]:a<b;
    });
    std::vector<std::pair<size_t,double>> clauses;
    for(size_t i=0;i<count;++i)
        clauses.emplace_back(obstructing[i],std::log1p(double(pressure[obstructing[i]])));
    return source_clause_weights(solver,clauses,available);
}
struct State {
    ls_solver& s;
    OmtUnboundedSearchHints* ray_hints;
    Assignment x,lo,hi;
    std::vector<Int> terms,delta;
    std::vector<bool> truth;
    std::vector<int> sat;
    std::set<size_t> unsat;
    std::vector<std::vector<std::pair<size_t,Int>>> term_literals;
    std::vector<Int> objective_coeff;
    std::vector<unsigned> weight;
    std::set<size_t> objective_variables;
    struct Definition {size_t literal; std::vector<std::pair<size_t,Int>> targets; std::set<size_t> dependencies;};
    std::vector<Definition> definitions;
    struct GuardedDefinition {size_t literal; std::vector<int> guards;std::set<size_t> dependencies;std::vector<size_t> targets;};
    std::vector<GuardedDefinition> guarded_definitions;
    struct ConstantConditional {size_t target,guard;__int128_t when_true,when_false;std::vector<size_t> inputs;};
    std::vector<ConstantConditional> constant_conditionals;
    std::vector<std::vector<size_t>> conditional_readers;
    std::vector<size_t> conditional_producer,primary_variables;
    std::set<size_t> objective_search_variables;
    std::set<size_t> defined_variables;
    std::vector<size_t> unit_equalities;
    Int objective;
    uint64_t total_cost=0;
    double total_distance=0;
    bool minimize;
    uint64_t iterations=0;
    explicit State(ls_solver& solver, OmtUnboundedSearchHints* hints = nullptr):s(solver),ray_hints(hints),lo(s._num_vars,-__int128_t((__uint128_t(1)<<127)-1)-1),
        hi(s._num_vars,__int128_t((__uint128_t(1)<<127)-1)),terms(s._terms.size()),delta(s._lits.size()),
        truth(s._lits.size()),sat(s._clauses.size()),term_literals(s._terms.size()),
        objective_coeff(s._terms.size()),weight(s._clauses.size(),1),minimize(s.omt_direction=="min") {
        for(size_t l=1;l<=s._num_lits;++l) if(s._lits[l].is_nia_lit)
            for(auto& ct:s._lits[l].coff_terms) term_literals[ct.term_idx].push_back({l,integer(ct.coff)});
        for(auto& ct:s.omt_objective_terms){objective_coeff[ct.term_idx]+=integer(ct.coff);for(auto f:s._terms[ct.term_idx].var_epxs)objective_variables.insert(f.var_index);}
        for(auto& c:s._clauses) if(c.literals.size()==1) {
            int id=c.literals[0]; auto& l=s._lits[std::abs(id)];
            if(id>0&&l.is_nia_lit&&l.is_equal) unit_equalities.push_back(id);
            if(!l.is_nia_lit||l.coff_terms.size()!=1) continue;
            auto& ct=l.coff_terms[0]; auto& t=s._terms[ct.term_idx];
            if(t.var_epxs.size()!=1||t.var_epxs[0].exponent!=1||ct.coff==0) continue;
            size_t v=t.var_epxs[0].var_index; Int a=integer(ct.coff),b=-integer(l.key),q;
            if(l.is_equal) { if(id<0)continue; if(!mpz_divisible_p(b.get_mpz_t(),a.get_mpz_t()))continue; q=b/a; }
            else {
                if(id<0){a=-a;b=-b-1;}
                if(a>0)mpz_fdiv_q(q.get_mpz_t(),b.get_mpz_t(),a.get_mpz_t());
                else mpz_cdiv_q(q.get_mpz_t(),b.get_mpz_t(),a.get_mpz_t());
            }
            __int128_t value; if(!parse_omt_integer(q.get_str(),value))continue;
            if(l.is_equal){lo[v]=hi[v]=value;}
            else if(a>0)hi[v]=std::min(hi[v],value);else lo[v]=std::max(lo[v],value);
        }
        for(size_t id:unit_equalities){
            const auto& l=s._lits[id];std::map<size_t,unsigned> occurrences;
            Definition def;def.literal=id;
            for(auto ct:l.coff_terms)for(auto f:s._terms[ct.term_idx].var_epxs){++occurrences[f.var_index];def.dependencies.insert(f.var_index);}
            for(auto ct:l.coff_terms){auto& t=s._terms[ct.term_idx];if(t.var_epxs.size()==1&&t.var_epxs[0].exponent==1&&occurrences[t.var_epxs[0].var_index]==1)def.targets.push_back({t.var_epxs[0].var_index,integer(ct.coff)});}
            std::sort(def.targets.begin(),def.targets.end(),[](const auto& a,const auto& b){return a.first>b.first;});
            if(!def.targets.empty()){defined_variables.insert(def.targets.front().first);definitions.push_back(std::move(def));}
        }
        for(const auto& clause:s._clauses){
            if(clause.bool_literals.empty()||clause.nia_literals.size()!=1||clause.nia_literals[0]<=0)continue;
            size_t id=clause.nia_literals[0];const auto& l=s._lits[id];if(!l.is_equal)continue;
            GuardedDefinition def;def.literal=id;def.guards=clause.bool_literals;
            std::map<size_t,unsigned> degrees;
            for(auto ct:l.coff_terms)for(auto f:s._terms[ct.term_idx].var_epxs){degrees[f.var_index]=std::max(degrees[f.var_index],unsigned(f.exponent));def.dependencies.insert(f.var_index);}
            for(auto p:degrees)if(p.second==1)def.targets.push_back(p.first);
            std::sort(def.targets.rbegin(),def.targets.rend());
            for(int guard:def.guards)def.dependencies.insert(size_t(s._lits[std::abs(guard)].delta));
            if(!def.targets.empty())guarded_definitions.push_back(std::move(def));
        }
        build_constant_conditionals();
    }
    // A complete pair (g OR x=a), (!g OR x=b) defines x exactly.
    // Unlike a general guarded equation, its selected constant needs no root
    // heuristic and g may itself be an arithmetic atom.
    void build_constant_conditionals(){
        struct Branches {bool present[2]={false,false};__int128_t value[2]={0,0};bool conflicting=false;};
        std::map<std::pair<size_t,size_t>,Branches> pairs;
        for(const auto& clause:s._clauses)if(clause.literals.size()==2){
            for(unsigned position=0;position<2;++position){
                const int signed_equality=clause.literals[position];
                if(signed_equality<=0)continue;
                const auto& equation=s._lits[size_t(signed_equality)];
                if(!equation.is_nia_lit||!equation.is_equal||equation.coff_terms.size()!=1)continue;
                const auto& coefficient=equation.coff_terms[0];const auto& term=s._terms[coefficient.term_idx];
                if(coefficient.coff==0||term.var_epxs.size()!=1||term.var_epxs[0].exponent!=1)continue;
                const size_t target=term.var_epxs[0].var_index;
                const Int numerator=-integer(equation.key),denominator=integer(coefficient.coff);
                if(!mpz_divisible_p(numerator.get_mpz_t(),denominator.get_mpz_t()))continue;
                __int128_t value;if(!parse_omt_integer(Int(numerator/denominator).get_str(),value))continue;
                const int guard=clause.literals[1-position];
                const size_t id=size_t(guard<0?-int64_t(guard):int64_t(guard));
                auto& pair=pairs[{target,id}];const unsigned side=guard>0?1:0;
                if(pair.present[side]&&pair.value[side]!=value)pair.conflicting=true;
                pair.present[side]=true;pair.value[side]=value;
            }
        }
        std::vector<ConstantConditional> raw;std::map<size_t,size_t> frequency;
        for(const auto& entry:pairs){
            const auto& pair=entry.second;if(pair.conflicting||!pair.present[0]||!pair.present[1])continue;
            const size_t target=entry.first.first,id=entry.first.second;const auto& guard=s._lits[id];
            std::set<size_t> inputs;
            if(guard.is_nia_lit){for(auto ct:guard.coff_terms)if(ct.coff)for(auto factor:s._terms[ct.term_idx].var_epxs)inputs.insert(factor.var_index);}
            else inputs.insert(size_t(guard.delta));
            if(inputs.count(target))continue;
            raw.push_back({target,id,pair.value[0],pair.value[1],std::vector<size_t>(inputs.begin(),inputs.end())});++frequency[target];
        }
        std::vector<ConstantConditional> unique;
        for(auto& definition:raw)if(frequency[definition.target]==1)unique.push_back(std::move(definition));
        std::map<size_t,size_t> producer;
        for(size_t i=0;i<unique.size();++i)producer[unique[i].target]=i;
        std::vector<std::vector<size_t>> successors(unique.size());std::vector<size_t> degree(unique.size(),0);
        for(size_t i=0;i<unique.size();++i)for(size_t input:unique[i].inputs){
            auto found=producer.find(input);if(found!=producer.end()){successors[found->second].push_back(i);++degree[i];}
        }
        std::set<size_t> ready;for(size_t i=0;i<degree.size();++i)if(!degree[i])ready.insert(i);
        while(!ready.empty()){
            const size_t i=*ready.begin();ready.erase(ready.begin());constant_conditionals.push_back(std::move(unique[i]));
            for(size_t next:successors[i])if(!--degree[next])ready.insert(next);
        }
        // Cycles and their dependents are conservatively left to normal search.
        conditional_readers.resize(s._num_vars);
        conditional_producer.assign(s._num_vars,SIZE_MAX);
        for(size_t i=0;i<constant_conditionals.size();++i){
            const auto& definition=constant_conditionals[i];conditional_producer[definition.target]=i;
            defined_variables.insert(definition.target);
            for(size_t input:definition.inputs)conditional_readers[input].push_back(i);
        }
        for(size_t v=0;v<s._num_vars;++v)if(conditional_producer[v]==SIZE_MAX)primary_variables.push_back(v);
        const auto priorities=search_inputs(std::vector<size_t>(objective_variables.begin(),objective_variables.end()));
        objective_search_variables.insert(priorities.begin(),priorities.end());
    }
    const std::vector<size_t>& search_variables()const{return primary_variables;}
    std::vector<size_t> search_inputs(const std::vector<size_t>& requested)const{
        std::vector<size_t> pending=requested;std::set<size_t> seen,inputs;
        while(!pending.empty()){
            const size_t v=pending.back();pending.pop_back();
            if(v>=conditional_producer.size())throw std::runtime_error("invalid decision variable");
            if(!seen.insert(v).second)continue;
            const size_t producer=conditional_producer[v];
            if(producer==SIZE_MAX)inputs.insert(v);
            else{
                const auto& dependencies=constant_conditionals[producer].inputs;
                pending.insert(pending.end(),dependencies.begin(),dependencies.end());
            }
        }
        return std::vector<size_t>(inputs.begin(),inputs.end());
    }
    std::vector<size_t> repair_variables(const std::vector<size_t>& requested,std::mt19937& rng)const{
        auto result=search_inputs(requested);
        if(result.empty()&&!primary_variables.empty())result.push_back(primary_variables[rng()%primary_variables.size()]);
        return result;
    }
    size_t project_constant_conditionals(const std::set<size_t>& inputs,const std::set<size_t>& fixed,
        std::map<size_t,__int128_t>& old,std::set<size_t>& touched){
        std::set<size_t> pending;
        for(size_t v:inputs)for(size_t reader:conditional_readers[v])pending.insert(reader);
        size_t writes=0,work=0;
        while(!pending.empty()&&work++<32768){
            const size_t i=*pending.begin();pending.erase(pending.begin());const auto& def=constant_conditionals[i];
            if(fixed.count(def.target))continue;
            const auto& guard=s._lits[def.guard];bool truth;
            if(guard.is_nia_lit){const Int value=polynomial(guard);truth=guard.is_equal?value==0:value<=0;}
            else truth=x[size_t(guard.delta)]>0;
            const __int128_t value=truth?def.when_true:def.when_false;
            if(value==x[def.target]||value<lo[def.target]||value>hi[def.target])continue;
            if(!old.count(def.target))old[def.target]=x[def.target];
            x[def.target]=value;touched.insert(def.target);++writes;
            for(size_t reader:conditional_readers[def.target])pending.insert(reader);
        }
        return writes;
    }
    bool better(const Int& a,const Int& b) const { return minimize?a<b:a>b; }
    void reset(const Assignment& values) {
        x=values; unsat.clear();
        for(size_t t=0;t<terms.size();++t)terms[t]=monomial(s._terms[t],x);
        for(size_t l=1;l<=s._num_lits;++l) {
            auto& a=s._lits[l];
            if(a.is_nia_lit) {
                delta[l]=integer(a.key);for(auto& ct:a.coff_terms)delta[l]+=integer(ct.coff)*terms[ct.term_idx];
                truth[l]=a.is_equal?delta[l]==0:delta[l]<=0;
            } else truth[l]=x[size_t(a.delta)]>0;
        }
        for(size_t c=0;c<sat.size();++c){sat[c]=0;for(int id:s._clauses[c].literals)sat[c]+=truth[std::abs(id)]==(id>0);if(!sat[c])unsat.insert(c);}
        objective=integer(s.omt_objective_constant);
        for(auto& ct:s.omt_objective_terms)objective+=integer(ct.coff)*terms[ct.term_idx];
        rescore();
    }
    Int polynomial(const lit& l) const {
        Int d=integer(l.key);for(auto& ct:l.coff_terms)d+=integer(ct.coff)*monomial(s._terms[ct.term_idx],x);return d;
    }
    // Project unit equalities after changing decision variables. Prefer a
    // remaining linear variable; never overwrite explicitly requested moves.
    Move project(Move move,bool guarded=true) {
        std::map<size_t,__int128_t> old;std::set<size_t> fixed;
        for(auto p:move){if(!old.count(p.first))old[p.first]=x[p.first];x[p.first]=p.second;fixed.insert(p.first);}
        std::set<size_t> touched=fixed,conditional_inputs=fixed;
        unsigned coefficient_builds=0,writes=0;
        for(int pass=0;pass<3;++pass) {
            bool change=false;
            for(const auto& def:definitions) {
                bool affected=false;for(size_t v:touched)if(def.dependencies.count(v)){affected=true;break;}
                if(!affected)continue;
                size_t chosen=s._num_vars;Int next;
                const auto& l=s._lits[def.literal];Int d=polynomial(l);if(d==0)continue;
                for(const auto& target:def.targets){size_t v=target.first;const Int& a=target.second;
                    if(fixed.count(v)||a==0||!mpz_divisible_p(d.get_mpz_t(),a.get_mpz_t()))continue;
                    Int q=integer(x[v])-d/a;__int128_t value;if(!parse_omt_integer(q.get_str(),value)||value<lo[v]||value>hi[v])continue;
                    chosen=v;next=q;break;
                }
                if(chosen<s._num_vars){__int128_t value;parse_omt_integer(next.get_str(),value);if(!old.count(chosen))old[chosen]=x[chosen];x[chosen]=value;touched.insert(chosen);conditional_inputs.insert(chosen);change=true;}
            }
            if(guarded&&coefficient_builds<64&&writes<16){
                std::set<size_t> pivoted;
                for(const auto& def:guarded_definitions){
                    if(coefficient_builds>=64||writes>=16)break;
                    bool affected=false;for(size_t v:touched)if(def.dependencies.count(v)){affected=true;break;}
                    if(!affected)continue;
                    bool inactive=false;
                    for(int id:def.guards)if((x[size_t(s._lits[std::abs(id)].delta)]>0)==(id>0)){inactive=true;break;}
                    if(inactive)continue;
                    const auto& l=s._lits[def.literal];if(polynomial(l)==0)continue;
                    for(size_t v:def.targets){
                        if(fixed.count(v)||pivoted.count(v)||lo[v]==hi[v])continue;
                        if(++coefficient_builds>64)break;
                        auto a=coefficients(l.coff_terms,integer(l.key),v);
                        if(a.size()!=2||a[1]==0)continue;
                        Int rhs=-a[0];if(!mpz_divisible_p(rhs.get_mpz_t(),a[1].get_mpz_t()))continue;
                        Int q=rhs/a[1];__int128_t value;if(!parse_omt_integer(q.get_str(),value)||value<lo[v]||value>hi[v])continue;
                        if(!old.count(v))old[v]=x[v];x[v]=value;touched.insert(v);conditional_inputs.insert(v);pivoted.insert(v);++writes;change=true;break;
                    }
                }
            }
            if(!conditional_inputs.empty()){
                if(project_constant_conditionals(conditional_inputs,fixed,old,touched))change=true;
                conditional_inputs.clear();
            }
            if(!change)break;
        }
        Move result;for(auto p:old){if(x[p.first]!=p.second)result.push_back({p.first,x[p.first]});x[p.first]=p.second;}return result;
    }
    struct Evaluation {
        Move move;
        std::vector<std::pair<size_t,Int>> terms,literals;
        std::vector<std::pair<size_t,bool>> truths;
        std::vector<std::pair<size_t,int>> clauses;
        Int objective;
        uint64_t cost=0;
        size_t violations=0;
        double distance=0;
    };
    bool holds_guard(const std::vector<int>& condition, const Evaluation* proposed) const {
        for (int id : condition) {
            const size_t index = std::abs(id);
            bool value = truth[index];
            if (proposed) {
                const auto found = std::lower_bound(proposed->truths.begin(), proposed->truths.end(), index,
                    [](const auto& entry, size_t literal) { return entry.first < literal; });
                if (found != proposed->truths.end() && found->first == index) value = found->second;
            }
            if (value != (id > 0)) return false;
        }
        return true;
    }
    double distance(size_t c,const std::map<size_t,Int>* changed=nullptr) const {
        double best=1e6;
        for(int id:s._clauses[c].literals){size_t i=std::abs(id);auto& l=s._lits[i];if(!l.is_nia_lit){best=std::min(best,1.0);continue;}
            Int d=delta[i];if(changed){auto p=changed->find(i);if(p!=changed->end())d=p->second;}
            if(id>0){if(l.is_equal)d=abs(d);else d=std::max(Int(0),d);}else{if(l.is_equal)d=(d==0?1:0);else d=std::max(Int(0),Int(Int(1)-d));}
            best=std::min(best,std::log1p(std::min(1e100,std::abs(d.get_d()))));
        }return best;
    }
    void rescore(){total_cost=0;total_distance=0;for(size_t c:unsat){total_cost+=weight[c];total_distance+=distance(c);}}
    Evaluation evaluate(Move move,bool projection=true,bool guarded=false) {
        Evaluation e;e.move=projection?project(std::move(move),guarded):std::move(move);e.objective=objective;
        std::set<size_t> affected_terms,affected_clauses,boolean_lits;
        Move old;
        for(auto p:e.move)if(p.second<lo[p.first]||p.second>hi[p.first]){e.cost=UINT64_MAX;e.violations=SIZE_MAX;return e;}
        for(auto p:e.move){
            old.push_back({p.first,x[p.first]});x[p.first]=p.second;
            for(auto& t:s._vars[p.first].term_exps)affected_terms.insert(t.term_idx);
            for(int c:s._vars[p.first].clause_idxs)affected_clauses.insert(c);
            if(!s._vars[p.first].is_nia)for(auto l:s._vars[p.first].literal_idxs)boolean_lits.insert(l);
        }
        std::map<size_t,Int> changes;
        for(size_t t:affected_terms){Int next=monomial(s._terms[t],x);Int diff=next-terms[t];e.terms.push_back({t,next});e.objective+=objective_coeff[t]*diff;
            for(auto& l:term_literals[t]){if(!changes.count(l.first))changes[l.first]=delta[l.first];changes[l.first]+=l.second*diff;}}
        std::map<size_t,bool> truths;
        for(auto& p:changes){auto& l=s._lits[p.first];truths[p.first]=l.is_equal?p.second==0:p.second<=0;e.literals.push_back(p);}
        for(size_t l:boolean_lits)truths[l]=x[size_t(s._lits[l].delta)]>0;
        for(auto p:truths)e.truths.push_back(p);
        e.violations=unsat.size();e.cost=total_cost;e.distance=total_distance;
        for(size_t c:affected_clauses){int count=0;for(int id:s._clauses[c].literals){auto p=truths.find(std::abs(id));bool t=p==truths.end()?truth[std::abs(id)]:p->second;count+=t==(id>0);}e.clauses.push_back({c,count});
            if(!sat[c]){--e.violations;e.cost-=weight[c];e.distance-=distance(c);}if(!count){++e.violations;e.cost+=weight[c];e.distance+=distance(c,&changes);}}
        for(auto p:old)x[p.first]=p.second;
        return e;
    }
    void apply(const Evaluation& e) {
        for(auto p:e.move) {
            if(ray_hints && p.first < ray_hints->move_activity.size() && x[p.first] != p.second)
                record_ray_stat(ray_hints->move_activity[p.first]);
            x[p.first]=p.second;
        }
        for(auto& p:e.terms)terms[p.first]=p.second;
        for(auto& p:e.literals)delta[p.first]=p.second;
        for(auto p:e.truths)truth[p.first]=p.second;
        for(auto p:e.clauses){
            sat[p.first]=p.second;
            if(p.second)unsat.erase(p.first);
            else {
                unsat.insert(p.first);
                if(ray_hints && p.first < ray_hints->clause_pressure.size())
                    record_ray_stat(ray_hints->clause_pressure[p.first], weight[p.first]);
            }
        }
        objective=e.objective;total_cost=e.cost;total_distance=e.distance;++iterations;
    }
    std::vector<Int> coefficients(const std::vector<coff_term>& list,const Int& constant,size_t v) const {
        std::vector<Int> a(1,constant);
        for(auto& ct:list){unsigned exponent=0;Int value=integer(ct.coff);
            for(auto f:s._terms[ct.term_idx].var_epxs){if(size_t(f.var_index)==v)exponent=f.exponent;else value*=power(integer(x[f.var_index]),f.exponent);}
            if(exponent>16)return {};if(a.size()<=exponent)a.resize(exponent+1);a[exponent]+=value;}
        while(a.size()>1&&a.back()==0)a.pop_back();return a;
    }
    void roots(const std::vector<Int>& a,std::set<__int128_t>& points,size_t v) const {
        auto insert=[&](const Int& q){for(int off=-2;off<=2;++off){Int n=q+off;__int128_t value;if(parse_omt_integer(n.get_str(),value)&&value>=lo[v]&&value<=hi[v])points.insert(value);}};
        if(a.size()==2&&a[1]!=0){Int q,n=-a[0];mpz_fdiv_q(q.get_mpz_t(),n.get_mpz_t(),a[1].get_mpz_t());insert(q);}
        if(a.size()==3&&a[2]!=0){Int d=a[1]*a[1]-4*a[2]*a[0];if(d>=0){Int sq;mpz_sqrt(sq.get_mpz_t(),d.get_mpz_t());for(int sign:{-1,1}){Int n=-a[1]+sign*sq,q,den=2*a[2];mpz_fdiv_q(q.get_mpz_t(),n.get_mpz_t(),den.get_mpz_t());insert(q);}}}
    }
    std::vector<__int128_t> candidates(size_t v,uint64_t radius,bool full) const {
        if(!s._vars[v].is_nia)return {-x[v]};
        std::set<__int128_t> points;
        auto insert=[&](Int p){__int128_t val;if(parse_omt_integer(p.get_str(),val)&&val>=lo[v]&&val<=hi[v]&&val!=x[v])points.insert(val);};
        insert(0);insert(-integer(x[v]));insert(integer(x[v])+1);insert(integer(x[v])-1);
        if(objective_variables.count(v)){insert(Int(1)<<40);insert(-(Int(1)<<40));}
        insert(integer(x[v])+Int(radius));insert(integer(x[v])-Int(radius));
        if(lo[v]>-__int128_t(1000000000000LL))insert(integer(lo[v]));if(hi[v]<__int128_t(1000000000000LL))insert(integer(hi[v]));
        auto obj=coefficients(s.omt_objective_terms,integer(s.omt_objective_constant),v);
        std::vector<Int> derivative;for(size_t i=1;i<obj.size();++i)derivative.push_back(obj[i]*i);roots(derivative,points,v);
        if(full)for(size_t l:s._vars[v].literal_idxs){auto& lit=s._lits[l];if(lit.is_nia_lit)roots(coefficients(lit.coff_terms,integer(lit.key),v),points,v);}
        points.erase(x[v]);return {points.begin(),points.end()};
    }

};

struct OmtBranchProbes {
    struct ClauseCounts {
        unsigned trials=0, improving_breaks=0, reference_breaks=0;
    };
    std::map<size_t,ClauseCounts> observations;
    std::set<Move> tested;
    unsigned pairs=0, handoffs=0;
    double seconds=0;

    void new_incumbent() {
        observations.clear();
        tested.clear();
    }

    void sample(State& state,const State::Evaluation& probe,const Int& incumbent,bool minimize) {
        if(tested.size()>=32 || seconds>=.12 || probe.move.size()>8 || probe.clauses.size()>128
           || !tested.insert(probe.move).second)
            return;
        const auto started=std::chrono::steady_clock::now();
        Move reflected;
        for(const auto& [variable,value]:probe.move){
            __int128_t opposite;
            const Int exact=2*integer(state.x[variable])-integer(value);
            if(!state.s._vars[variable].is_nia || !parse_omt_integer(exact.get_str(),opposite)
                || opposite<state.lo[variable] || opposite>state.hi[variable])
                return;
            reflected.emplace_back(variable,opposite);
        }
        // Both endpoints use the same coordinates in the full assignment.
        // Reflection deliberately preserves that symmetry after projection.
        const auto reference=state.evaluate(std::move(reflected),false,false);
        seconds+=std::chrono::duration<double>(std::chrono::steady_clock::now()-started).count();
        if(reference.cost==UINT64_MAX || (minimize?reference.objective<incumbent:reference.objective>incumbent)
           || probe.clauses.size()!=reference.clauses.size())
            return;
        ++pairs;
        for(size_t i=0;i<probe.clauses.size();++i){
            const auto& [clause,satisfied]=probe.clauses[i];
            // State::evaluate orders affected clauses by id. The reflected
            // move touches precisely the same variables.
            auto& count=observations[clause];
            ++count.trials;
            count.improving_breaks+=satisfied==0;
            count.reference_breaks+=reference.clauses[i].second==0;
        }
    }

    OmtSlicePressure weights(const ls_solver& solver,const std::function<bool()>& available) const {
        std::vector<std::pair<size_t,double>> ranked;
        for(const auto& [clause,count]:observations){
            if(!available())return {};
            if(count.improving_breaks>count.reference_breaks)
                ranked.emplace_back(clause,double(count.improving_breaks-count.reference_breaks)/(count.trials+2));
        }
        const size_t limit=std::min<size_t>(16,ranked.size());
        std::partial_sort(ranked.begin(),ranked.begin()+limit,ranked.end(),[](const auto& a,const auto& b){
            return a.second!=b.second?a.second>b.second:a.first<b.first;
        });
        ranked.resize(limit);
        return source_clause_weights(solver,ranked,available);
    }
};

bool write_model(const ls_solver& s,const Assignment& x,const std::string& path,
                 const std::function<bool()>& in_budget,uint64_t& published_inode) {
    if(path.empty())return in_budget();
    const std::string temporary=path+".tmp";
    std::ofstream out(temporary);if(!out)throw std::runtime_error("cannot open model output");
    for(size_t v=0;v<x.size();++v){out<<s._vars[v].var_name<<'\t';if(s._vars[v].is_nia)out<<format_omt_integer(x[v]);else out<<(x[v]>0?"true":"false");out<<'\n';}
    out.close();if(!out)throw std::runtime_error("cannot write model output");
    if(!in_budget()){std::remove(temporary.c_str());return false;}
    // A hard deadline can kill us between model rename and the stdout event.
    // Retain the last generation without copying its bytes, so the runner can
    // select the inode named by the last event it actually accepted.
    const std::string previous=path+".prev",previous_temporary=previous+".tmp";
    std::remove(previous_temporary.c_str());
    if(::link(path.c_str(),previous_temporary.c_str())==0){
        if(std::rename(previous_temporary.c_str(),previous.c_str()))
            throw std::runtime_error("cannot preserve previous model output");
    }else if(errno!=ENOENT)throw std::runtime_error("cannot link previous model output");
    if(std::rename(temporary.c_str(),path.c_str()))throw std::runtime_error("cannot publish model output");
    struct stat metadata;
    if(::stat(path.c_str(),&metadata))throw std::runtime_error("cannot identify published model output");
    published_inode=static_cast<uint64_t>(metadata.st_ino);
    return true;
}
}

int run_omt_optimization(ls_solver& solver,const std::string& input,bool initialize_enabled,
    double timeout,double import_seconds,const std::string& model_output,const std::string& target,
    const std::string& large_target,const std::string& unbounded_threshold,
    const OmtOptimalityOptions& optimality_options,const OmtTrajectoryOptions& trajectory) {
    const auto began=std::chrono::steady_clock::now();
    auto elapsed=[&](){return import_seconds+std::chrono::duration<double>(std::chrono::steady_clock::now()-began).count();};
    // Independent proof modes must not stop on a competitor-supplied target.
    Assignment best;Int best_value,target_value;bool has_best=false,has_target=!target.empty()&&unbounded_threshold.empty()&&!optimality_options.enabled;
    std::string termination="timeout",error;double best_time=0;uint64_t steps=0,model_inode=0;
    OmtLargeTargetSchedule large_schedule(large_target,solver.omt_direction,timeout);
    uint64_t large_attempts=0,large_slices=0;
    double large_seconds=0;
    std::string large_status=large_schedule.enabled()?"waiting":"disabled";
    OmtUnboundedResult unbounded;
    std::unique_ptr<OmtUnboundedSearchHints> ray_hints;
    if(!unbounded_threshold.empty()) {
        ray_hints=std::make_unique<OmtUnboundedSearchHints>();
        ray_hints->improvement_activity.resize(solver._num_vars);
        ray_hints->move_activity.resize(solver._num_vars);
        ray_hints->clause_pressure.resize(solver._clauses.size());
    }
    unsigned unbounded_attempts=0;
    double unbounded_seconds=0,unbounded_time=0;
    double axis_projection_seconds=0;
    std::string axis_projection_status=optimality_options.axis_projection?"waiting":"disabled";
    unsigned trajectory_ray_attempts=0,polynomial_ray_attempts=0,mixed_ray_attempts=0,step_domain_ray_attempts=0;
    unsigned projected_ray_attempts=0;
    bool stalled_axis_tried=false;
    Assignment pending_ray_origin,pending_older_ray_origin,older_ray_origin;
    double trajectory_ray_seconds=0,next_trajectory_time=0,step_domain_ray_seconds=0;
    constexpr unsigned trajectory_attempt_limit=32;
    constexpr double trajectory_total_budget=.25,trajectory_probe_budget=.02;
    std::string unbounded_status=unbounded_threshold.empty()?"disabled":"waiting";
    const Int proof_threshold=unbounded_threshold.empty()?Int(0):Int(unbounded_threshold,10);
    OmtOptimalityResult optimality;
    unsigned optimality_attempts=0;
    unsigned optimality_bursts=0;
    unsigned frontier_scouts=0,frontier_bounds=0;
    OmtObjectiveFrontier frontier;
    OmtCertifiedBound frontier_certificate;
    unsigned certified_gap_checks=0;
    bool strict_proof_stalled=false;
    struct GuardBound { Int value; std::vector<int> condition; };
    std::vector<GuardBound> guard_bounds;
    unsigned guard_attempts=0;
    bool guard_tried_at_incumbent=false;
    double guard_seconds=0;
    bool source_bound_tried_at_incumbent=false;
    unsigned projection_attempts=0;
    double projection_seconds=0;
    unsigned integer_budget_attempts=0;
    double integer_budget_seconds=0;
    unsigned symbolic_cover_attempts=0;
    double symbolic_cover_seconds=0;
    unsigned product_threshold_attempts=0;
    unsigned product_threshold_witnesses_accepted=0;
    double product_threshold_seconds=0;
    bool product_threshold_unsupported=false,product_threshold_tried_at_incumbent=false;
    bool quadratic_unsupported=false, quadratic_tried_at_incumbent=false;
    unsigned quadratic_attempts=0;
    double quadratic_seconds=0;
    const auto incumbent_search=optimality_options.incumbent_search;
    const char* incumbent_search_name="disabled";
    switch(incumbent_search){
        case OmtIncumbentSearch::direct: incumbent_search_name="direct"; break;
        case OmtIncumbentSearch::affine: incumbent_search_name="affine"; break;
        case OmtIncumbentSearch::sparse: incumbent_search_name="sparse"; break;
        case OmtIncumbentSearch::disabled: break;
    }
    bool incumbent_search_tried=false;
    unsigned incumbent_search_attempts=0,incumbent_search_queries=0,incumbent_search_neighborhoods=0;
    unsigned incumbent_search_accepted=0;
    double incumbent_search_seconds=0;
    std::vector<uint64_t> objective_obstructions(optimality_options.sls_guided_slice?solver._clauses.size():0,0);
    std::optional<OmtBranchProbes> objective_activity;
    const auto activity_mode=optimality_options.objective_activity;
    if(activity_mode!=OmtObjectiveActivity::off)objective_activity.emplace();
    double optimality_seconds=0,optimality_time=0;
    const bool smt_improvement=optimality_options.smt_improvement;
    const bool strict_bound_sls=optimality_options.strict_bound_sls;
    const bool no_objective_sls=optimality_options.no_objective_sls;
    uint64_t strict_bound_sls_attempts=0,strict_bound_sls_steps=0,strict_bound_sls_accepted=0;
    uint64_t strict_bound_sls_unavailable=0;
    double strict_bound_sls_seconds=0;
    // When SMT is the objective search engine its strict queries belong to search.
    const bool dedicated_proof_budget=optimality_options.proof_budget_seconds>0&&!smt_improvement;
    const bool independent_optimize=optimality_options.independent_optimize;
    bool independent_finished=false;
    const bool coordinate_core=optimality_options.coordinate_core;
    uint64_t legacy_acceleration_moves=0;
    OmtOptimalitySchedule optimality_schedule(optimality_options.enabled,
        smt_improvement?0.0:optimality_options.stall_seconds,optimality_options.timeout_seconds,timeout,
        smt_improvement?0.0:optimality_options.search_window_seconds,optimality_options.resume,
        !smt_improvement&&optimality_options.balanced,optimality_options.tail);
    std::unique_ptr<OmtOptimalitySession> optimality_session;
    if(optimality_options.resume)optimality_session=std::make_unique<OmtOptimalitySession>(
        solver,optimality_options.cutset,optimality_options.smt_exchange,optimality_options.isolate_exchange_context,
        optimality_options.objective_slice,optimality_options.objective_slice_budget_seconds,
        optimality_options.advisory_share,optimality_options.bv_seconds,optimality_options.guarded_product,
        optimality_options.plain_z3_proof,optimality_options.residue_bound_proof,independent_optimize,
        optimality_options.seed_optimize_bound);
    unsigned optimality_sat_models_accepted=0;
    uint64_t slack_calls=0,slack_proposals=0,slack_selections=0;
    double slack_seconds=0;
    uint64_t affine_face_calls=0,affine_face_moves=0,affine_face_selections=0;
    double affine_face_seconds=0;
    uint64_t step_domain_calls=0,step_domain_moves=0,step_domain_selections=0,step_domain_trajectory_calls=0;
    uint64_t arc_calls=0,arc_moves=0,arc_selections=0;
    double arc_seconds=0;
    uint64_t guarded_step_calls=0,guarded_step_selections=0;
    uint64_t neighborhood_calls=0,neighborhood_selections=0;
    double neighborhood_seconds=0;
    double step_domain_seconds=0;
    Move last_step_direction;
    uint64_t goal_escape_moves=0,goal_pressure_updates=0;
    uint64_t goal_escape_failures=0,goal_escape_penalized=0;
    const auto operator_schedule=optimality_options.operator_schedule;
    const bool schedule_operators=operator_schedule!=OmtOperatorSchedule::fixed;
    std::array<uint64_t,omt_operator_bandit::arm_count> operator_trials{};
    size_t goal_seed_candidates=0;
    bool goal_seed_accepted=false;
    unsigned goal_seed_repair_attempts=0;
    bool goal_seed_repaired=false;
    unsigned initial_z3_attempts=0;
    double initial_z3_seconds=0;
    bool initial_z3_model_accepted=false;
    std::string initial_z3_status=optimality_options.initial_z3_after_seconds>0?"waiting":"disabled";
    std::string optimality_status=optimality_options.enabled?"waiting":"disabled";
    const std::string optimality_query=optimality_options.query_output.empty()?input+".optimality.smt2":optimality_options.query_output;
    if(optimality_options.quadratic_ellipsoid||optimality_options.symbolic_cover_proof
       ||optimality_options.product_threshold_proof){
        namespace fs = std::filesystem;
        std::error_code resolution_error;
        const auto query=fs::weakly_canonical(fs::absolute(optimality_query,resolution_error),resolution_error);
        if(resolution_error){
            std::cerr<<"cannot resolve --optimality-query-output: "<<resolution_error.message()<<'\n';
            return 2;
        }
        std::vector<std::string> protected_paths{input,solver.omt_source};
        if(!model_output.empty())
            for(const char* suffix:{"",".tmp",".prev",".prev.tmp"})protected_paths.push_back(model_output+suffix);
        for(const auto& path:protected_paths){
            if(path.empty())continue;
            std::error_code error;
            const auto normalized=fs::weakly_canonical(fs::absolute(path,error),error);
            if(error){
                std::cerr<<"cannot resolve protected path "<<path<<": "<<error.message()<<'\n';
                return 2;
            }
            if(query==normalized||(fs::equivalent(query,normalized,error)&&!error)){
                std::cerr<<"--optimality-query-output conflicts with "<<path<<'\n';
                return 2;
            }
        }
    }
    if(has_target)target_value=Int(target,10);
    auto better=[&](const Int&a,const Int&b){return solver.omt_direction=="min"?a<b:a>b;};
    auto oriented=[&](const Int& value)->Int{
        if(solver.omt_direction=="min")return value;
        return -value;
    };
    auto check_unbounded=[&](){
        if(!trajectory.skip_direction_search&&has_best&&!unbounded.proved&&!optimality.proved
           &&!unbounded_threshold.empty()&&!unbounded_attempts&&elapsed()<timeout
           &&(solver.omt_direction=="min"?best_value<=-proof_threshold:best_value>=proof_threshold)){
            ++unbounded_attempts;
            const double proof_began=elapsed();
            const double allowance=std::min(5.0,std::min(timeout*.05,timeout-proof_began));
            try{
                unbounded=prove_omt_unbounded(solver,best,allowance,ray_hints.get());
                unbounded_status=unbounded.status;
            }catch(const std::exception& e){
                // This supplemental proof attempt never invalidates a feasible
                // incumbent or changes the established optimization trajectory.
                unbounded_status="unknown";
                std::cerr<<"omt_unbounded_probe="<<e.what()<<'\n';
            }
            unbounded_seconds=elapsed()-proof_began;
            if(unbounded.proved){
                if(elapsed()<timeout){
                    unbounded_time=elapsed();unbounded_status="proved";
                    std::cerr<<"omt_unbounded_proved queries="<<unbounded.queries<<'\n';
                }else{
                    unbounded.proved=false;unbounded.certificate_json="null";unbounded_status="budget";
                }
            }
        }
    };
    auto publish_constructive_proof=[&](OmtUnboundedResult candidate, double completed, double duration) {
        // Preserve any spent work from the standalone direction search.
        candidate.queries=unbounded.queries;
        candidate.direction_steps=unbounded.direction_steps;
        candidate.guided_attempts=unbounded.guided_attempts;
        candidate.fixed_set_adjustments=unbounded.fixed_set_adjustments;
        unbounded=std::move(candidate);
        unbounded_attempts=1;
        unbounded_seconds=duration;
        unbounded_time=completed;
        unbounded_status="proved";
    };
    auto check_step_domain_ray=[&](double deadline,bool on_stall=false) {
        const bool enabled=on_stall?trajectory.stalled_axis:trajectory.step_domain;
        if(!enabled || !ray_hints || unbounded.proved ||
           step_domain_ray_attempts>=trajectory_attempt_limit) return;
        const double began=elapsed();
        const double end=std::min(timeout,deadline);
        // Late axis probes have their own small reserve so earlier trajectory
        // checks cannot exhaust it before the incumbent stalls.
        constexpr double stalled_axis_probe_budget=.05;
        const double spent=step_domain_ray_seconds+(on_stall?0:trajectory_ray_seconds);
        const double allowance=std::min({on_stall?stalled_axis_probe_budget:trajectory_probe_budget,
            trajectory_total_budget-spent,end-began});
        if(!(allowance>0)) return;
        ++step_domain_ray_attempts;
        auto candidate=prove_omt_step_domain_ray(solver,best,allowance);
        const double completed=elapsed();
        const double duration=completed-began;
        step_domain_ray_seconds+=duration;
        if(candidate.proved && completed<end)
            publish_constructive_proof(std::move(candidate),completed,duration);
    };
    auto check_trajectory_ray=[&](const Assignment& previous,const Assignment& older,
                                 double deadline=std::numeric_limits<double>::infinity()){
        const double proof_began=elapsed();
        const double allowance=std::min({trajectory_probe_budget,
            trajectory_total_budget-trajectory_ray_seconds-step_domain_ray_seconds,
            std::min(timeout,deadline)-proof_began});
        if (!(allowance>0)) return;
        ++trajectory_ray_attempts;
        // Probe a few consecutive initial directions, then spread checks
        // across later improvements instead of exhausting them on one climb.
        if (trajectory_ray_attempts>=8)
            next_trajectory_time=proof_began+double(1u<<std::min(6u,trajectory_ray_attempts-8));
        try {
            OmtUnboundedResult candidate;
            if(trajectory.mask)
                candidate=prove_omt_mask_trajectory_ray(solver,previous,best,allowance);
            else if(!trajectory.projection_only)
                candidate=prove_omt_trajectory_ray(solver,previous,best,allowance);
            double remaining=allowance-(elapsed()-proof_began);
            if(trajectory.mixed&&!older.empty()&&!candidate.proved&&remaining>0){
                ++mixed_ray_attempts;
                candidate=prove_omt_mixed_trajectory_ray(solver,older,previous,best,remaining);
                remaining=allowance-(elapsed()-proof_began);
            }
            if(trajectory.polynomial&&!candidate.proved&&remaining>0){
                ++polynomial_ray_attempts;
                candidate=prove_omt_polynomial_trajectory_ray(solver,previous,best,remaining);
                remaining=allowance-(elapsed()-proof_began);
            }
            // Standalone and fallback modes use the same per-probe and cumulative limits.
            if(trajectory.projected&&!candidate.proved&&remaining>0){
                ++projected_ray_attempts;
                candidate=prove_omt_projected_trajectory_ray(solver,previous,best,remaining,
                    trajectory.restore_projection?8u:0u);
            }
            const double completed=elapsed();
            const double duration=completed-proof_began;
            trajectory_ray_seconds+=duration;
            if (!candidate.proved || !(completed<std::min(timeout,deadline))) return;
            publish_constructive_proof(std::move(candidate),completed,duration);
            std::cerr<<"omt_trajectory_ray_proved attempts="<<trajectory_ray_attempts<<'\n';
        } catch (const std::exception& e) {
            trajectory_ray_seconds+=elapsed()-proof_began;
            std::cerr<<"omt_trajectory_ray_probe="<<e.what()<<'\n';
        }
    };
    auto accept=[&](const Assignment& x,const char* origin="sls",double turn_deadline=std::numeric_limits<double>::infinity()){
        if(unbounded.proved||optimality.proved)return false; // Keep the certified model immutable.
        const double deadline=std::min(timeout,turn_deadline);
        auto within=[&](){return elapsed()<deadline;};
        if(!within())return false;
        Int value;
        try {
            value=validate(solver,x,std::isfinite(turn_deadline)?std::function<bool()>(within):std::function<bool()>());
        } catch(...) {
            if(std::isfinite(turn_deadline)&&!within())return false;
            throw;
        }
        if(has_best&&!better(value,best_value))return false;
        if(optimality_options.objective_frontier)frontier.check_incumbent(oriented(value));
        Move step_direction;
        if(optimality_options.step_domain_search&&has_best)
            step_direction=omt_step_domain_direction(solver,best,x);
        if(!within())return false;
        // The initial seed slice limits candidate construction and validation.
        // A validated first seed may finish writing its checkpoint within the case deadline.
        const bool initial_seed=!has_best&&std::strcmp(origin,"goal_seed")==0;
        const double checkpoint_deadline=initial_seed?timeout:deadline;
        auto checkpoint_within=[&](){return elapsed()<checkpoint_deadline;};
        const uint64_t previous_inode=model_inode;
        if(!write_model(solver,x,model_output,checkpoint_within,model_inode))return false;
        if(optimality_session&&!independent_optimize)optimality_session->reset();
        if(!checkpoint_within()){
            // Publication precedes its incumbent event. If the deadline fell
            // between rename and acceptance, restore the last published model
            // rather than leaving a newer file paired with the old objective.
            if(!model_output.empty()){
                if(previous_inode){
                    if(std::rename((model_output+".prev").c_str(),model_output.c_str()))
                        throw std::runtime_error("cannot restore previous model after deadline");
                }else if(std::remove(model_output.c_str())&&errno!=ENOENT)
                    throw std::runtime_error("cannot remove expired first model");
            }
            model_inode=previous_inode;
            return false;
        }
        const bool local_search=std::strcmp(origin,"sls")==0||std::strcmp(origin,"strict_bound_sls")==0;
        if(ray_hints && has_best && local_search)
            for(size_t v=0;v<solver._num_vars;++v)
                if(x[v]!=best[v])record_ray_stat(ray_hints->improvement_activity[v]);
        const bool unconstrained_turn=!std::isfinite(turn_deadline);
        const bool try_trajectory=trajectory.enabled && ray_hints && has_best
            && (trajectory.polynomial || trajectory.mixed || trajectory.projected || trajectory.mask || (local_search && unconstrained_turn))
            && trajectory_ray_attempts<trajectory_attempt_limit
            && trajectory_ray_seconds<trajectory_total_budget && elapsed()>=next_trajectory_time;
        Assignment previous;
        if (try_trajectory || (trajectory.mixed && has_best)) previous=std::move(best);
        last_step_direction=std::move(step_direction);
        std::fill(objective_obstructions.begin(),objective_obstructions.end(),0);
        if(objective_activity)objective_activity->new_incumbent();
        best=x;best_value=value;has_best=true;best_time=elapsed();
        stalled_axis_tried=false;
        strict_proof_stalled=false;
        guard_tried_at_incumbent=false;
        source_bound_tried_at_incumbent=false;
        product_threshold_tried_at_incumbent=false;
        quadratic_tried_at_incumbent=false;
        incumbent_search_tried=false;
        if(optimality_options.objective_frontier)frontier.incumbent(oriented(value));
        large_schedule.accepted(value);
        optimality_schedule.incumbent(best_time);
        std::cout<<std::setprecision(12)<<"{\"event\":\"incumbent\",\"status\":\"sat\",\"direction\":"<<quote(solver.omt_direction)
          <<",\"objective_value\":"<<quote(value.get_str())<<",\"elapsed_seconds\":"<<best_time
          <<",\"model_validated\":true,\"is_optimal\":false,\"origin\":"<<quote(origin)
          <<(model_output.empty()?"":",\"model_inode\":"+std::to_string(model_inode))<<"}"<<std::endl;
        if(trajectory.polynomial || trajectory.mixed || trajectory.projected || trajectory.mask){
            pending_ray_origin.clear();
            pending_older_ray_origin.clear();
        }
        if(try_trajectory){
            if(unconstrained_turn)check_trajectory_ray(previous,older_ray_origin);
            else if(trajectory.mixed){
                pending_ray_origin=previous;
                pending_older_ray_origin=std::move(older_ray_origin);
            }else pending_ray_origin=std::move(previous);
        }
        if(trajectory.mixed)older_ray_origin=std::move(previous);
        check_step_domain_ray(turn_deadline);
        if(unconstrained_turn)check_unbounded();
        return true;
    };
    auto beaten=[&](){return unbounded.proved||optimality.proved||(has_target&&has_best&&better(best_value,target_value));};
    auto stop_reason=[&](){return unbounded.proved?"unbounded_proved":(optimality.proved?"optimality_proved":"target_beaten");};
    auto check_optimality=[&]()->bool{
        if(!optimality_options.enabled||!has_best||beaten()||independent_finished)return false;
        double burst_began=elapsed();
        if(trajectory.stalled_axis&&!stalled_axis_tried&&
           burst_began-best_time>=optimality_options.stall_seconds){
            stalled_axis_tried=true;
            check_step_domain_ray(timeout,true);
            if(unbounded.proved)return false;
            burst_began=elapsed();
        }
        const double remaining_proof=dedicated_proof_budget
            ?optimality_options.proof_budget_seconds-optimality_seconds
            :std::numeric_limits<double>::infinity();
        if(!(remaining_proof>0)){
            if(optimality_session&&optimality_session->paused())optimality_session->reset();
            return false;
        }
        const double remaining=timeout-burst_began;
        if(!optimality_schedule.ready(burst_began,remaining)&&!frontier.at_lower_bound())return false;
        const double burst_allowance=optimality_schedule.begin(std::min(remaining,remaining_proof));
        const double burst_deadline=burst_began+burst_allowance;
        const bool bound_turn=optimality_options.burst||dedicated_proof_budget||
            incumbent_search!=OmtIncumbentSearch::disabled;
        bool improved=false;
        if(optimality_options.burst){
            ++optimality_bursts;
            std::cerr<<"omt_optimality_burst seconds="<<burst_allowance<<'\n';
        }
        const double search_window=std::min(2.4,burst_allowance*.25);
        if(incumbent_search!=OmtIncumbentSearch::disabled && !incumbent_search_tried
           && incumbent_search_attempts<4 && search_window>=.10){
            const double started=elapsed();
            const double search_until=std::min(burst_deadline,started+search_window);
            ++incumbent_search_attempts;
            auto phase=[&](OmtIncumbentSearch method,double allowance){
                if(allowance<.01||beaten())return;
                const std::string origin=std::string("native_")+
                    (method==OmtIncumbentSearch::direct?"direct":incumbent_search_name);
                try {
                    auto result=seek_omt_incumbent(solver,best,best_value.get_str(),method,allowance);
                    incumbent_search_queries+=result.queries;
                    incumbent_search_neighborhoods+=result.neighborhoods;
                    const bool accepted=!result.candidate.empty()&&accept(result.candidate,origin.c_str(),search_until);
                    incumbent_search_accepted+=accepted;
                    improved|=accepted;
                    std::cerr<<"omt_incumbent_search phase="<<origin<<" queries="<<result.queries
                        <<" neighborhoods="<<result.neighborhoods<<" accepted="<<accepted
                        <<" worker_timeout="<<result.timed_out<<'\n';
                } catch(const std::exception& e) {
                    std::cerr<<"omt_incumbent_search phase="<<origin<<" error="<<e.what()<<'\n';
                }
            };
            if(incumbent_search!=OmtIncumbentSearch::direct)
                phase(incumbent_search,std::min(.8,(search_until-elapsed())/3));
            // Leave time to validate and publish a model that arrived in the worker.
            phase(OmtIncumbentSearch::direct,search_until-elapsed()-.035);
            incumbent_search_seconds+=elapsed()-started;
            incumbent_search_tried=true;
        }
        if(dedicated_proof_budget)optimality_seconds+=elapsed()-burst_began;
        if(beaten())return improved;
        do {
            const double proof_began=elapsed();
            const double allowance=bound_turn
                ?std::max(0.0,burst_deadline-proof_began):burst_allowance;
            if(!(allowance>0))break;
            ++optimality_attempts;
            Int bound=best_value;
            if(optimality_options.certified_gap_proof){
                if(strict_proof_stalled)bound=oriented(frontier.next_gap_probe());
            }else if(optimality_options.objective_frontier)bound=oriented(frontier.next_probe());
            const bool scout=bound!=best_value;
            const double scout_window=optimality_options.certified_gap_proof
                ?std::min(5.0,allowance*.35):std::min(2.0,allowance*.2);
            const double window=scout?scout_window:allowance;
            const OmtCertifiedBound evidence=scout?OmtCertifiedBound{}:frontier_certificate;
            const bool try_guard=optimality_options.conditional_objective_bound && !scout
                && !guard_tried_at_incumbent && guard_attempts<4 && window>=.1;
            if (try_guard) {
                const double guard_began=elapsed();
                const double guard_deadline=guard_began+std::min(1.2,window*.15);
                const double selection_deadline=std::min(guard_deadline,guard_began+.025);
                guard_tried_at_incumbent=true;
                ++guard_attempts;
                auto condition=select_guard_conditions(solver,best,[&](){return elapsed()<selection_deadline;});
                if (!condition.empty() && elapsed()<guard_deadline) {
                    const std::string path=optimality_query.empty()?std::string{}:
                        optimality_query+".guard."+std::to_string(guard_attempts)+".smt2";
                    auto result=prove_omt_guard_bound(solver,best_value.get_str(),condition,guard_deadline-elapsed(),path);
                    std::cerr<<"omt_guard_bound status="<<result.status<<" value="<<best_value
                             <<" tested="<<condition.size()<<" core="<<result.guard_literals.size()<<'\n';
                    if (result.status=="guard_bound") {
                        std::cerr<<"omt_guard_certificate query="<<path<<'\n';
                        guard_bounds.push_back({best_value,std::move(result.guard_literals)});
                    }
                }
                guard_seconds+=elapsed()-guard_began;
            }
            OmtOptimalityResult quadratic;
            const double quadratic_window=optimality_options.quadratic_ellipsoid && !scout
                && !quadratic_unsupported && !quadratic_tried_at_incumbent && quadratic_attempts<4
                ? std::min({6.,window*.25,proof_began+window-elapsed()}) : 0.;
            const bool try_quadratic=quadratic_window>=.05;
            if(try_quadratic){
                quadratic_tried_at_incumbent=true;
                ++quadratic_attempts;
                const double started=elapsed();
                quadratic=prove_omt_quadratic_ellipsoid(solver,best_value.get_str(),best,
                                                        quadratic_window,optimality_query);
                quadratic_seconds+=elapsed()-started;
                quadratic_unsupported=quadratic.status=="unsupported";
                std::cerr<<"omt_quadratic_ellipsoid status="<<quadratic.status<<" bound="<<best_value
                         <<" seconds="<<quadratic.seconds<<" reason="<<quadratic.reason<<'\n';
            }
            const bool use_quadratic=quadratic.proved || (quadratic.status=="sat" && quadratic.candidate_available);
            OmtOptimalityResult source_bound;
            const bool use_integer_budget=optimality_options.integer_budget_proof && integer_budget_attempts<4
                && !source_bound_tried_at_incumbent;
            const bool use_projection=optimality_options.source_projection_proof && projection_attempts<4
                && !source_bound_tried_at_incumbent;
            const bool use_symbolic_cover=optimality_options.symbolic_cover_proof && symbolic_cover_attempts<4
                && !source_bound_tried_at_incumbent;
            const bool use_product_threshold=optimality_options.product_threshold_proof
                && !product_threshold_unsupported && !product_threshold_tried_at_incumbent
                && product_threshold_attempts<4;
            const bool use_projection_window=use_symbolic_cover||use_product_threshold;
            const double source_bound_window=(use_integer_budget || use_projection || use_projection_window) && !scout
                ?std::min({1.2,window*(use_projection_window?.58:.15),proof_began+window-elapsed()}):0.;
            const double minimum_source_window=use_integer_budget||use_projection?.01:.05;
            const bool try_source_bound=!use_quadratic && source_bound_window>=minimum_source_window;
            if(try_source_bound){
                double projection_window=source_bound_window;
                if(use_product_threshold && projection_window>=.05){
                    product_threshold_tried_at_incumbent=true;
                    ++product_threshold_attempts;
                    const double started=elapsed();
                    const double allowance=use_symbolic_cover?std::min(.88,projection_window*.76):projection_window;
                    source_bound=check_omt_product_threshold(solver,best_value.get_str(),allowance,optimality_query,
                                                             optimality_options.product_threshold_witness);
                    const double spent=elapsed()-started;
                    product_threshold_seconds+=spent;
                    projection_window-=spent;
                    // The gate depends on the source's arithmetic shape, not the incumbent.
                    product_threshold_unsupported=source_bound.reason=="outside small product threshold preflight";
                    std::cerr<<"omt_product_threshold status="<<source_bound.status<<" value="<<best_value
                             <<" seconds="<<source_bound.seconds<<" reason="<<source_bound.reason<<'\n';
                }
                const bool needs_fallback=!source_bound.proved && !source_bound.candidate_available;
                if(needs_fallback && use_symbolic_cover && projection_window>=.05){
                    source_bound_tried_at_incumbent=true;
                    ++symbolic_cover_attempts;
                    const double started=elapsed();
                    source_bound=prove_omt_symbolic_cover(solver,best_value.get_str(),projection_window,optimality_query);
                    const double spent=elapsed()-started;
                    symbolic_cover_seconds+=spent;
                    projection_window-=spent;
                    std::cerr<<"omt_symbolic_cover status="<<source_bound.status<<" value="<<best_value
                             <<" seconds="<<source_bound.seconds<<" reason="<<source_bound.reason<<'\n';
                }
                if(needs_fallback && !source_bound.proved && use_integer_budget && projection_window>=.01){
                    source_bound_tried_at_incumbent=true;
                    ++integer_budget_attempts;
                    const double started=elapsed();
                    source_bound=prove_omt_integer_budget_bound(solver,best_value.get_str(),
                        std::min(.15,projection_window),optimality_query);
                    const double spent=elapsed()-started;
                    integer_budget_seconds+=spent;
                    projection_window-=spent;
                    std::cerr<<"omt_integer_budget status="<<source_bound.status<<" value="<<best_value
                             <<" seconds="<<source_bound.seconds<<" reason="<<source_bound.reason<<'\n';
                }
                if(needs_fallback && !source_bound.proved && use_projection && projection_window>=.01){
                    source_bound_tried_at_incumbent=true;
                    ++projection_attempts;
                    const double started=elapsed();
                    source_bound=prove_omt_projected_bound(solver,best_value.get_str(),projection_window,optimality_query);
                    projection_seconds+=elapsed()-started;
                    std::cerr<<"omt_source_projection status="<<source_bound.status<<" value="<<best_value
                             <<" seconds="<<source_bound.seconds<<" reason="<<source_bound.reason<<'\n';
                }
            }
            const bool source_bound_certificate=source_bound.proved;
            const bool threshold_candidate=source_bound.status=="sat" && source_bound.candidate_available;
            const bool use_source_bound=source_bound_certificate || threshold_candidate;
            const bool use_source_auxiliary=use_source_bound || use_quadratic;
            OmtSlicePressure pressure;
            OmtBranchActivity branch_activity;
            if(!use_source_auxiliary&&!independent_optimize&&!objective_obstructions.empty()){
                const double hint_deadline=std::min(timeout,proof_began+std::min(.02,window*.05));
                pressure=slice_pressure(solver,objective_obstructions,[&](){return elapsed()<hint_deadline;});
            }
            if(objective_activity&&!use_source_auxiliary&&!scout
               &&(!optimality_session||!optimality_session->paused())){
                const double hint_deadline=std::min(timeout,proof_began+std::min(.02,window*.05));
                branch_activity.weights=objective_activity->weights(solver,[&](){return elapsed()<hint_deadline;});
                branch_activity.guide_new_atoms=activity_mode==OmtObjectiveActivity::all;
                objective_activity->handoffs+=!branch_activity.weights.empty();
            }
            const double query_seconds=!dedicated_proof_budget&&objective_obstructions.empty()&&!objective_activity
                &&!try_guard&&!try_source_bound&&!try_quadratic
                ?window:window-(elapsed()-proof_began);
            if(!(query_seconds>0)){
                optimality_seconds+=elapsed()-proof_began;
                break;
            }
            const std::string artifact=scout?optimality_query+".scout."+std::to_string(++frontier_scouts)+".smt2":optimality_query;
            std::cerr<<"omt_optimality_probe best="<<best_value<<" seconds="<<query_seconds;
            if(scout)std::cerr<<" exploratory_bound="<<bound;
            if(!evidence.value.empty()){
                ++certified_gap_checks;
                std::cerr<<" certified_bound="<<evidence.value;
            }
            std::cerr<<'\n';
            try{
                // An inconclusive scout leaves the paused strict query intact.
                if(use_quadratic){
                    optimality=std::move(quadratic);
                }else if(use_source_bound){
                    optimality=std::move(source_bound);
                }else if(scout&&optimality_options.certified_gap_proof){
                    optimality=prove_omt_optimality(solver,bound.get_str(),query_seconds,artifact);
                }else optimality=optimality_session
                    ?optimality_session->run(independent_optimize&&!optimality_options.seed_optimize_bound
                        ?std::string{}:bound.get_str(),query_seconds,artifact,pressure,evidence,branch_activity)
                    :prove_omt_optimality(solver,bound.get_str(),query_seconds,artifact,optimality_options.cutset,optimality_options.smt_exchange,optimality_options.isolate_exchange_context,optimality_options.objective_slice,optimality_options.objective_slice_budget_seconds,optimality_options.advisory_share,optimality_options.bv_seconds,optimality_options.guarded_product,optimality_options.plain_z3_proof,optimality_options.residue_bound_proof,pressure,evidence,branch_activity);
                optimality_status=optimality.status;
            }catch(const std::exception& e){
                optimality.proved=false;optimality_status="error";optimality.reason=e.what();
            }
            optimality_seconds+=elapsed()-proof_began;
            if(bound_turn&&elapsed()>=burst_deadline){
                optimality.proved=false;optimality.candidate_available=false;
                optimality.status=optimality_status="budget";
            }
            if(!scout&&(optimality_status=="budget"||optimality_status=="unknown"))
                strict_proof_stalled=true;
            const bool independent_certificate=independent_optimize&&optimality.proved&&!source_bound_certificate;
            const bool candidate_certificate=optimality.proved&&optimality.candidate_available
                &&(independent_certificate||use_quadratic);
            if(independent_optimize)independent_finished=optimality_status!="budget";
            if(candidate_certificate){
                // Validate and publish the better model before certifying its value.
                optimality.proved=false;
                optimality.status=optimality_status="sat";
            }else if(independent_certificate&&optimality.candidate_value!=best_value.get_str()){
                // A source certificate can reuse the existing model only at its validated value.
                optimality.proved=false;
                optimality.status=optimality_status="unknown";
            }
            if(optimality_options.objective_frontier&&optimality.proved&&elapsed()<timeout){
                const Int proved=oriented(bound);
                if(optimality_options.certified_gap_proof&&scout
                   &&(!frontier.lower_bound()||proved>*frontier.lower_bound()))
                    frontier_certificate={bound.get_str(),artifact};
                if(!frontier.proved_empty_below(proved)){
                    ++frontier_bounds;
                    std::cerr<<"omt_frontier_proved_bound value="<<bound<<" query="<<artifact
                             <<" evidence="<<optimality.reason<<'\n';
                    optimality.proved=false;
                    optimality.status=optimality_status="unknown";
                }
            }
            const double finished_at=elapsed();
            const double remaining=std::max(0.0,timeout-finished_at);
            optimality_schedule.finished(finished_at,scout?"scout":optimality_status,remaining);
            if(optimality_options.tail){
                std::cerr<<"omt_optimality_tail finished_at="<<finished_at
                    <<" remaining="<<remaining
                    <<" old_wait="<<optimality_schedule.last_original_wait()
                    <<" new_wait="<<optimality_schedule.last_wait()
                    <<" next_allowance="<<optimality_schedule.next_timeout()
                    <<" cap_applied="<<(optimality_schedule.last_wait()<optimality_schedule.last_original_wait())<<'\n';
            }
            if(optimality.proved){
                const double proved_at=elapsed();
                if(proved_at<std::min(timeout,bound_turn?burst_deadline:timeout)){
                    optimality_time=proved_at;optimality_status="proved";
                }
                else {optimality.proved=false;optimality_status="budget";}
            }
            std::cerr<<"omt_optimality_status="<<optimality_status;
            if(!optimality.reason.empty())std::cerr<<" reason="<<optimality.reason;
            std::cerr<<'\n';
            if(!optimality.proved&&optimality.status=="sat"&&optimality.candidate_available
               &&elapsed()<timeout){
                try{
                    // Source and native completion are checked inside the worker;
                    // acceptance still independently validates every hard clause.
                    if(optimality.candidate.size()!=solver._num_vars)
                        throw std::runtime_error("SAT model has the wrong native variable count");
                    const double acceptance_deadline=std::min(timeout,bound_turn?burst_deadline:timeout);
                    auto within=[&](){return elapsed()<acceptance_deadline;};
                    const Int candidate_value=validate(solver,optimality.candidate,within);
                    if(candidate_value!=Int(optimality.candidate_value,10))
                        throw std::runtime_error("SAT model objective disagrees with source value");
                    if(scout&&!better(candidate_value,bound))
                        throw std::runtime_error("SAT model does not improve the exploratory threshold");
                    const char* origin=use_quadratic?"quadratic_ellipsoid"
                        :(threshold_candidate?"product_threshold":(independent_optimize?"z3_optimize":"z3"));
                    const bool accepted=accept(optimality.candidate,origin,
                        bound_turn?burst_deadline:std::numeric_limits<double>::infinity());
                    if(accepted){
                        ++optimality_sat_models_accepted;
                        product_threshold_witnesses_accepted+=threshold_candidate;
                        std::cerr<<"omt_optimality_sat_model accepted="<<best_value
                            <<" next_seconds="<<optimality_schedule.next_timeout()<<'\n';
                        improved=true;
                    }
                    if(candidate_certificate && !unbounded.proved){
                        const double proved_at=elapsed();
                        if(candidate_value==best_value && proved_at<acceptance_deadline){
                            if(optimality_options.objective_frontier)
                                frontier.proved_empty_below(oriented(best_value));
                            optimality.proved=true;
                            optimality.status=optimality_status="proved";
                            optimality_time=proved_at;
                            std::cerr<<(use_quadratic?"omt_quadratic_ellipsoid_proved":"omt_independent_optimality_proved")
                                     <<" value="<<best_value<<'\n';
                            return improved;
                        }
                        if(proved_at<acceptance_deadline&&better(best_value,candidate_value))
                            throw std::runtime_error("certified bound contradicts the validated incumbent");
                        if(proved_at>=acceptance_deadline){
                            independent_finished=false;
                            optimality.status=optimality_status="budget";
                        }
                    }
                    if(accepted){
                        if(!pending_ray_origin.empty()&&!beaten()){
                            // Keep the checked pair before another SAT result
                            // can replace its newer endpoint.
                            const unsigned attempts_before=trajectory_ray_attempts;
                            check_trajectory_ray(pending_ray_origin,pending_older_ray_origin,burst_deadline);
                            if(trajectory_ray_attempts==attempts_before)return true;
                            pending_ray_origin.clear();
                            pending_older_ray_origin.clear();
                        }
                        // A validated SAT model is useful progress. Keep this
                        // turn only within its original wall-clock allowance;
                        // each tighter query gets the remaining time, not a new
                        // full slice. Timeout/unknown gives control back to SLS.
                        if(optimality_options.burst&&elapsed()<burst_deadline&&!beaten())continue;
                        return true;
                    }
                }catch(const std::exception& e){std::cerr<<"omt_optimality_sat_model_rejected="<<e.what()<<'\n';}
            }
            if(scout&&optimality_options.burst&&elapsed()<burst_deadline&&!beaten())continue;
            break;
        } while(elapsed()<burst_deadline&&!beaten());
        return improved;
    };
    auto check_initial_z3=[&]()->bool{
        if(!optimality_options.enabled||has_best||initial_z3_attempts
           ||!(optimality_options.initial_z3_after_seconds>0)
           ||elapsed()<optimality_options.initial_z3_after_seconds||elapsed()>=timeout)return false;
        ++initial_z3_attempts;
        const double probe_began=elapsed();
        const double allowance=std::min(optimality_options.initial_z3_timeout_seconds,timeout-probe_began);
        std::cerr<<"omt_initial_z3_probe seconds="<<allowance<<'\n';
        try{
            const auto proposal=find_omt_feasible(solver,allowance,optimality_query+".initial.smt2");
            initial_z3_status=proposal.status;
            initial_z3_seconds+=elapsed()-probe_began;
            // This is a feasibility query. Even UNSAT cannot prove a finite
            // optimum, and all SAT proposals must pass native exact validation.
            if(proposal.status=="sat"&&proposal.candidate_available&&elapsed()<timeout){
                const Int value=validate(solver,proposal.candidate);
                if(value!=Int(proposal.candidate_value,10))
                    throw std::runtime_error("initial Z3 objective disagrees with native model");
                if(accept(proposal.candidate,"z3_initial")){
                    initial_z3_model_accepted=true;
                    return true;
                }
            }
            if(!proposal.reason.empty())std::cerr<<"omt_initial_z3_reason="<<proposal.reason<<'\n';
        }catch(const std::exception& e){
            initial_z3_status="error";
            std::cerr<<"omt_initial_z3_error="<<e.what()<<'\n';
        }
        std::cerr<<"omt_initial_z3_status="<<initial_z3_status<<'\n';
        return false;
    };
    try {
        if(solver.build_unsat)termination="preprocessing_unsat";
        else {
            std::unique_ptr<OmtFeasibilityContinuation> feasibility;
            OmtGoalSeedResult goal_seeds;
            check_initial_z3();
            if(!has_best&&optimality_options.axis_projection&&!unbounded_threshold.empty()&&elapsed()<timeout){
                const double began=elapsed();
                const double allowance=std::min(.4,(timeout-began)*.1);
                auto proposed=prove_omt_axis_projection(solver,allowance);
                axis_projection_seconds=elapsed()-began;
                axis_projection_status=proposed.proof.status;
                if(proposed.proof.proved&&accept(proposed.base,"axis_projection",began+allowance)&&elapsed()<timeout){
                    unbounded=std::move(proposed.proof);
                    unbounded_time=elapsed();
                    unbounded_seconds=axis_projection_seconds;
                    unbounded_attempts=1;
                    unbounded_status="proved";
                }else if(proposed.proof.proved)axis_projection_status="budget";
                std::cerr<<"omt_axis_projection status="<<axis_projection_status<<" seconds="<<axis_projection_seconds<<'\n';
            }
            if(!has_best&&optimality_options.goal_initialization&&elapsed()<timeout){
                const double began=elapsed();
                const double allowance=std::min(.20,(timeout-began)*.05);
                const double seed_deadline=began+(optimality_options.repair_goal_seed
                    ?std::min(1.0,(timeout-began)*.05):allowance);
                Assignment baseline(solver._vars.size(),0);
                for(size_t variable=0;variable<baseline.size();++variable)
                    if(!solver._vars[variable].is_nia)baseline[variable]=-1;
                goal_seeds=make_omt_goal_seeds(solver,baseline,allowance);
                goal_seed_candidates=goal_seeds.candidates.size();
                auto seed_rng=solver.mt;
                for(size_t i=0;i<goal_seeds.candidates.size();++i){
                    if(elapsed()>=seed_deadline)break;
                    const auto& candidate=goal_seeds.candidates[i];
                    if(candidate.size()!=solver._num_vars)continue;
                    try{
                        if(accept(candidate,"goal_seed",seed_deadline)){
                            goal_seed_accepted=true;
                            break;
                        }
                    }catch(const std::exception&){
                        // Only exact publication accepts a feasible seed.
                    }
                    if(!optimality_options.repair_goal_seed)continue;
                    const double repair_began=elapsed();
                    const double repair_deadline=repair_began+(seed_deadline-repair_began)/
                        double(goal_seeds.candidates.size()-i);
                    if(repair_began>=repair_deadline)break;
                    ++goal_seed_repair_attempts;
                    OmtBoundRepair repair(input,solver,candidate,seed_rng());
                    const double available=repair_deadline-elapsed();
                    Assignment repaired;
                    if(repair.resume_for(available,available,repaired)&&accept(repaired,"goal_seed",repair_deadline)){
                        goal_seed_accepted=goal_seed_repaired=true;
                        break;
                    }
                }
                if(goal_seed_accepted)check_unbounded();
            }
            if(!has_best&&initialize_enabled&&elapsed()<timeout){
                initial_model initial;double budget=std::min(10.0,(timeout-elapsed())*.1);
                if(make_progressive_initial_model(input,budget,initial)){
                    Assignment x(solver._num_vars,0);
                    for(size_t v=0;v<x.size();++v){auto p=initial.values.find(solver._vars[v].var_name);if(p==initial.values.end()){x[v]=solver._vars[v].is_nia?0:-1;continue;}
                        if(!solver._vars[v].is_nia)x[v]=p->second=="true"?1:-1;
                        else {std::string n=p->second;if(n.rfind("(- ",0)==0&&n.back()==')')n="-"+n.substr(3,n.size()-4);if(!parse_omt_integer(n,x[v]))throw std::runtime_error("initializer integer overflow");}}
                    try{accept(x);}catch(const std::exception& e){std::cerr<<"initializer_rejected="<<e.what()<<'\n';}
                }else solver.progressive_values=std::move(initial.values);
            }
            if(!has_best&&elapsed()<timeout){
                // Preserve the successful legacy first-feasible trajectory.
                // It is only a proposal source; full GMP validation still
                // gates publication. Strict-bound repair stays exact.
                feasibility=std::make_unique<OmtFeasibilityContinuation>(solver,false);
                const double remaining=timeout-elapsed();
                if(feasibility->resume_for(std::min(60.0,remaining*.2),remaining)==OmtFeasibilityContinuation::Status::sat){
                    Assignment x(solver._solution.begin(),solver._solution.begin()+solver._num_vars);
                    try{accept(x);}catch(const std::exception& e){
                        std::cerr<<"legacy_candidate_rejected="<<e.what()<<'\n';
                        feasibility=std::make_unique<OmtFeasibilityContinuation>(solver,true);
                    }
                }
            }
            if(beaten())termination=stop_reason();
            else if(elapsed()<timeout){
                State state(solver,ray_hints.get());
                Assignment initial=has_best?best:Assignment(solver._solution.begin(),solver._solution.begin()+solver._num_vars);
                if(initial.size()!=solver._num_vars)initial.assign(solver._num_vars,0);
                state.reset(initial);
                if(!has_best&&!goal_seeds.candidates.empty()){
                    const double seed_until=std::min(timeout,elapsed()+.03);
                    size_t violations=state.unsat.size();
                    double distance=state.total_distance;
                    Int objective=state.objective;
                    for(const auto& candidate:goal_seeds.candidates){
                        if(elapsed()>=seed_until)break;
                        if(candidate.size()!=solver._num_vars)continue;
                        state.reset(candidate);
                        const size_t remaining=state.unsat.size();
                        if(remaining<violations||(remaining==violations&&
                            (state.total_distance<distance||(state.total_distance==distance&&better(state.objective,objective))))){
                            initial=candidate;
                            violations=remaining;
                            distance=state.total_distance;
                            objective=state.objective;
                        }
                    }
                    state.reset(initial);
                }
                if(!has_best){
                    // A spread seed avoids rank-deficient all-zero starts in
                    // polynomial systems. Computed variables are projected.
                    Move spread;
                    for(size_t v=0;v<solver._num_vars;++v)if(!state.defined_variables.count(v)&&solver._vars[v].is_nia&&state.lo[v]>=0&&state.hi[v]<__int128_t(1000000000)){
                        Int q=integer(state.lo[v])+std::max(Int(1),Int((integer(state.hi[v])-integer(state.lo[v]))/std::max(size_t(1),solver._num_vars)));
                        __int128_t value;if(parse_omt_integer(q.get_str(),value)&&value<=state.hi[v])spread.push_back({v,value});
                    }
                    if(!spread.empty()){auto e=state.evaluate(spread);if(e.cost!=UINT64_MAX){state.apply(e);if(state.unsat.empty())accept(state.x);}}
                }
                if(state.unsat.empty()&&(!has_best||better(state.objective,best_value)))accept(state.x);
                uint64_t radius=1,stale=0,round=0;
                double next_feasibility=elapsed()+.5;
                double next_repair=elapsed()+std::min(10.0,timeout*.1);
                std::unique_ptr<OmtBoundRepair> bound_repair;
                std::unique_ptr<OmtBoundRepair> large_repair;
                std::mt19937 large_mt(solver.mt);
                bool large_inactive=false;
                Int repair_incumbent;
                const auto& variables=state.search_variables();
                double next_slack=0,next_affine_face=0,next_step_domain=0,next_neighborhood=0,next_arc=0;
                OmtGoalScore goal_score;
                OmtGoalEscapeHistory escape_history;
                const bool remember_escapes=optimality_options.goal_escape_memory;
                using namespace omt_operator_bandit;
                Selector operators(operator_schedule==OmtOperatorSchedule::windowed_ucb
                                    ?Policy::windowed_ucb:Policy::round_robin);
                bool has_scored_bound=false;
                Int scored_bound;
                Int scoring_target;
                auto goal_gap=[&](const Int& value)->Int{
                    return oriented(value)-scoring_target+1;
                };
                auto accelerate=[&](const Assignment& previous){
                    if(coordinate_core||strict_bound_sls||previous.size()!=best.size()||previous.empty())return;
                    std::vector<std::pair<size_t,Int>> direction;
                    for(size_t v=0;v<best.size();++v)if(solver._vars[v].is_nia&&!state.defined_variables.count(v)&&best[v]!=previous[v])
                        direction.push_back({v,integer(best[v])-integer(previous[v])});
                    if(direction.empty())return;
                    state.reset(best);
                    Int scale=2;
                    // Extrapolate the COMPLETE accepted direction, preserving
                    // same-sign coupled moves and recomputing definitions.
                    for(unsigned k=1;k<127&&elapsed()<timeout&&!beaten();++k,scale*=2){
                        Move ray;bool representable=true;
                        for(const auto& d:direction){Int q=integer(previous[d.first])+scale*d.second;__int128_t value;
                            if(!parse_omt_integer(q.get_str(),value)){representable=false;break;}ray.push_back({d.first,value});}
                        if(!representable)break;
                        auto e=state.evaluate(std::move(ray),true,true);
                        if(e.cost==UINT64_MAX||e.violations||!better(e.objective,best_value))break;
                        state.apply(e);
                        if(!accept(state.x))break;
                        ++steps;
                        ++legacy_acceleration_moves;
                    }
                };
                while(elapsed()<timeout&&!beaten()&&(!variables.empty()||(optimality_options.enabled&&has_best))){
                    if(elapsed()>=timeout||beaten())break;
                    const bool improved_by_smt=check_initial_z3()||check_optimality();
                    if(improved_by_smt){
                        if(!pending_ray_origin.empty()&&!beaten())check_trajectory_ray(pending_ray_origin,pending_older_ray_origin);
                        pending_ray_origin.clear();
                        pending_older_ray_origin.clear();
                        check_unbounded(); // A separate proof phase after the bounded SMT turn.
                        state.reset(best);
                        stale=0;radius=1;
                        bound_repair.reset();
                    }
                    if(elapsed()>=timeout||beaten())break;
                    if((variables.empty()&&!smt_improvement)||(no_objective_sls&&has_best)){
                        // Wait for the next normal source proof when no local
                        // objective search is available.
                        std::this_thread::sleep_for(std::chrono::duration<double>(std::min(.01,timeout-elapsed())));
                        continue;
                    }
                    ++round;
                    if(!has_best&&feasibility&&elapsed()>=next_feasibility){
                        const auto status=feasibility->resume_for(std::min(5.0,timeout-elapsed()),timeout-elapsed());
                        if(status==OmtFeasibilityContinuation::Status::sat){
                            Assignment candidate(solver._solution.begin(),solver._solution.begin()+solver._num_vars);
                            bool accepted_candidate=true;
                            try{if(accept(candidate)){state.reset(best);stale=0;}}
                            catch(const std::exception& e){std::cerr<<"legacy_candidate_rejected="<<e.what()<<'\n';accepted_candidate=false;}
                            if(accepted_candidate)feasibility.reset();
                            else feasibility=std::make_unique<OmtFeasibilityContinuation>(solver,true);
                        }else if(status==OmtFeasibilityContinuation::Status::exhausted)feasibility.reset();
                        next_feasibility=elapsed()+.5;
                        if(elapsed()>=timeout||beaten())break;
                    }
                    if(no_objective_sls&&has_best)continue; // Feasibility just established the first model.
                    const double exploration_until=(!has_best&&feasibility)?std::min(timeout,next_feasibility):timeout;
                    if(!large_inactive&&large_schedule.ready(elapsed(),timeout-elapsed())){
                        const double probe_began=elapsed();
                        const double probe_until=probe_began+large_schedule.slice_seconds(timeout-probe_began);
                        bool probe_improved=false;
                        const Assignment previous=best;
                        if(!large_repair){
                            ++large_attempts;
                            large_repair=std::make_unique<OmtBoundRepair>(input,solver,best,best_value.get_str(),large_mt(),large_schedule.goal().get_str());
                            std::cerr<<"omt_large_target threshold="<<large_schedule.goal()<<" attempt="<<large_attempts<<'\n';
                        }
                        large_status="searching";
                        if(!large_repair->supported()){
                            large_inactive=true;large_status="unsupported";
                        }else if(elapsed()<probe_until){
                            ++large_slices;
                            Assignment repaired;
                            // The continuation's restart repair also observes
                            // the local slice deadline, not the whole case.
                            const double remaining=std::min(timeout,probe_until)-elapsed();
                            const bool found=large_repair->resume_for(remaining,remaining,repaired);
                            if(found&&elapsed()<timeout&&accept(repaired)){
                                state.reset(best);probe_improved=true;
                                stale=0;
                            }
                            if(large_repair->status()==OmtBoundRepair::Status::exhausted){
                                large_inactive=true;large_status="exhausted";
                            }else if(!large_repair->supported()){
                                large_inactive=true;large_status="unsupported";
                            }
                        }
                        const double probe_ended=elapsed();
                        large_seconds+=probe_ended-probe_began;
                        large_schedule.charge(probe_ended-probe_began,probe_ended);
                        if(large_schedule.remaining_budget()<=0&&!large_inactive)large_status="budget";
                        // Accepted-direction acceleration is the existing main
                        // optimizer, outside the supplemental probe allowance.
                        if(probe_improved)accelerate(previous);
                        if(elapsed()>=timeout||beaten())break;
                    }
                    if(smt_improvement&&has_best){
                        // The strict solver owns the remaining search time. A
                        // SAT result without an importable model cannot tighten
                        // the bound by repeatedly checking the same formula.
                        if((optimality_status=="sat"&&!improved_by_smt)
                           ||optimality_status=="unsupported"||optimality_status=="error"){
                            termination="smt_improvement_stalled";
                            break;
                        }
                        continue;
                    }
                    if(strict_bound_sls&&has_best){
                        const double began=elapsed();
                        if(!bound_repair||repair_incumbent!=best_value){
                            // The existing wide feasibility engine treats the
                            // integer strict bound as a regular hard clause.
                            Int cutoff=best_value+(solver.omt_direction=="min"?-1:1);
                            bound_repair=std::make_unique<OmtBoundRepair>(input,solver,best,best_value.get_str(),
                                                                         solver.mt(),cutoff.get_str());
                            repair_incumbent=best_value;
                            ++strict_bound_sls_attempts;
                            if(!bound_repair->supported())++strict_bound_sls_unavailable;
                            if(strict_bound_sls_attempts==1)
                                std::cerr<<"omt_strict_bound_sls first_bound="<<cutoff<<'\n';
                        }
                        const double remaining=std::min(.10,timeout-elapsed());
                        if(remaining>0&&bound_repair->status()==OmtBoundRepair::Status::paused){
                            const uint64_t before=bound_repair->steps_completed();
                            Assignment candidate;
                            const bool found=bound_repair->resume_for(remaining,remaining,candidate);
                            strict_bound_sls_steps+=bound_repair->steps_completed()-before;
                            if(bound_repair->status()==OmtBoundRepair::Status::exhausted||!bound_repair->supported())
                                ++strict_bound_sls_unavailable;
                            if(found&&elapsed()<timeout&&accept(candidate,"strict_bound_sls")){
                                ++strict_bound_sls_accepted;
                                state.reset(best);
                                stale=0;radius=1;
                                bound_repair.reset();
                            }
                            strict_bound_sls_seconds+=elapsed()-began;
                        }else if(remaining>0){
                            // Exhaustion is local to this incumbent. The same
                            // source proof schedule can still certify or improve it.
                            strict_bound_sls_seconds+=elapsed()-began;
                            std::this_thread::sleep_for(std::chrono::duration<double>(std::min(.01,remaining)));
                        }
                        continue;
                    }
                    if(!coordinate_core&&has_best&&timeout>=10&&elapsed()>=next_repair){
                        Assignment repaired;
                        Assignment previous=best;
                        if(!bound_repair||repair_incumbent!=best_value){
                            bound_repair=std::make_unique<OmtBoundRepair>(input,solver,best,best_value.get_str(),solver.mt());
                            repair_incumbent=best_value;
                        }
                        const double remaining=timeout-elapsed();
                        bool found=bound_repair->resume_for(std::min(5.0,remaining*.25),remaining,repaired);
                        if(found&&elapsed()<timeout&&accept(repaired)){
                            state.reset(best);accelerate(previous);stale=0;
                            bound_repair.reset();
                        }
                        next_repair=elapsed()+std::min(5.0,timeout*.1);
                        if(elapsed()>=timeout||beaten())break;
                    }
                    const bool adaptive=optimality_options.adaptive_goal_score&&has_best;
                    if((adaptive||schedule_operators)&&has_best&&(!has_scored_bound||scored_bound!=best_value)){
                        if(has_scored_bound){
                            if(adaptive){
                                goal_score.tightened(abs(scored_bound-best_value));
                                if(remember_escapes)escape_history.clear();
                                for(auto& influence:state.weight)influence=1+(influence-1)/2;
                                state.rescore();
                            }
                            if(schedule_operators)operators.bound_changed();
                        }
                        scored_bound=best_value;
                        has_scored_bound=true;
                    }
                    if(adaptive)scoring_target=optimality_options.objective_frontier?frontier.search_target():oriented(best_value);
                    bool feasible=state.unsat.empty();
                    const bool project_repair=!has_best||!optimality_options.direct_coordinate_repair;
                    std::vector<size_t> scan,repair_clauses;
                    if(feasible){scan=variables;std::shuffle(scan.begin(),scan.end(),solver.mt);std::stable_partition(scan.begin(),scan.end(),[&](size_t v){return state.objective_search_variables.count(v);});}
                    else {
                        size_t offset=solver.mt()%state.unsat.size();auto it=state.unsat.begin();std::advance(it,offset);
                        repair_clauses.push_back(*it);
                        for(int id:solver._clauses[*it].literals){auto& l=solver._lits[std::abs(id)];if(!l.is_nia_lit)scan.push_back(size_t(l.delta));else for(auto& ct:l.coff_terms)for(auto f:solver._terms[ct.term_idx].var_epxs)scan.push_back(f.var_index);}
                        scan=state.repair_variables(scan,solver.mt);
                    }
                    auto obstructing_guard=[&](const Int& objective,
                                               const State::Evaluation* proposed)->const GuardBound* {
                        for (const auto& bound : guard_bounds)
                            if (better(objective,bound.value)&&state.holds_guard(bound.condition,proposed))
                                return &bound;
                        return nullptr;
                    };
                    const auto* current_guard=obstructing_guard(state.objective,nullptr);
                    if (!feasible && current_guard) {
                        std::vector<size_t> guard_variables;
                        std::set<size_t> seen;
                        auto prioritize=[&](size_t variable) {
                            if (seen.insert(variable).second) guard_variables.push_back(variable);
                        };
                        for (int id : current_guard->condition)
                            for (const auto& coefficient : solver._lits[std::abs(id)].coff_terms)
                                for (const auto& factor : solver._terms[coefficient.term_idx].var_epxs)
                                    prioritize(factor.var_index);
                        for (size_t variable : scan) prioritize(variable);
                        scan=std::move(guard_variables);
                    }
                    State::Evaluation selected;bool have=false;
                    bool improving_escape=false;
                    const double current_merit=adaptive
                        ?goal_score.merit(state.total_cost+unsigned(current_guard!=nullptr),
                                          state.total_distance+(current_guard?1:0),goal_gap(state.objective)):0;
                    double selected_merit=std::numeric_limits<double>::infinity();
                    std::vector<Move> raw_slack_probes;
                    const double neighborhood_budget=std::min(20.,timeout*.04);
                    const bool consider_neighborhood=optimality_options.objective_neighborhood_repair&&has_best&&feasible
                        &&elapsed()>=next_neighborhood&&neighborhood_seconds<neighborhood_budget;
                    Move proposed_neighborhood_move;
                    Int proposed_neighborhood_goal;
                    std::vector<size_t> proposed_neighborhood_broken;
                    std::pair<size_t,double> proposed_neighborhood_cost{std::numeric_limits<size_t>::max(),0};
                    auto ranking=[&](const State::Evaluation& e){
                        const bool blocked=obstructing_guard(e.objective,&e)!=nullptr;
                        uint64_t cost=e.cost+unsigned(blocked);double distance=e.distance+double(blocked);
                        // Virtual strict bound uses ONLY our own incumbent.
                        // It guides repair away from returning to an old model.
                        if(has_best&&!better(e.objective,best_value)){
                            cost+=1+round/1000;
                            Int gap=abs(e.objective-best_value)+1;
                            distance+=1+std::log1p(std::min(1e100,gap.get_d()))*.01;
                        }
                        return std::make_pair(cost,distance);
                    };
                    auto choose=[&](State::Evaluation e){
                        if(e.move.empty()||e.cost==UINT64_MAX)return;
                        if(objective_activity&&has_best&&feasible&&state.objective==best_value
                           &&e.violations&&better(e.objective,best_value))
                            objective_activity->sample(state,e,best_value,solver.omt_direction=="min");
                        if(!objective_obstructions.empty()&&has_best&&e.violations&&better(e.objective,best_value)){
                            for(auto [clause,count]:e.clauses)
                                if(!count&&state.sat[clause])record_ray_stat(objective_obstructions[clause]);
                        }
                        if(feasible&&!better(e.objective,state.objective))return;
                        if(consider_neighborhood&&e.violations&&better(e.objective,best_value)){
                            const std::pair<size_t,double> cost{e.violations,e.distance};
                            if(cost<proposed_neighborhood_cost||
                               (cost==proposed_neighborhood_cost&&better(e.objective,proposed_neighborhood_goal))){
                                proposed_neighborhood_move=e.move;
                                proposed_neighborhood_goal=e.objective;
                                proposed_neighborhood_cost=cost;
                                proposed_neighborhood_broken.clear();
                                for(auto [clause,count]:e.clauses)
                                    if(!count)proposed_neighborhood_broken.push_back(clause);
                            }
                        }
                        if(adaptive){
                            const bool blocked=obstructing_guard(e.objective,&e)!=nullptr;
                            double merit=goal_score.merit(e.cost+unsigned(blocked),e.distance+double(blocked),goal_gap(e.objective));
                            if(feasible&&e.violations){
                                if(!better(e.objective,best_value))return;
                                improving_escape=true;
                                if(remember_escapes){
                                    const double penalty=escape_history.penalty(e.clauses);
                                    merit+=penalty;
                                    if(penalty>0&&goal_escape_penalized++==0)
                                        std::cerr<<"omt_goal_escape_memory first_repeat_penalized\n";
                                }
                                if(merit>=current_merit)return;
                            }
                            if(!have||merit<selected_merit||(merit==selected_merit&&
                               (e.violations<selected.violations||(e.violations==selected.violations&&better(e.objective,selected.objective))))){
                                selected=std::move(e);
                                selected_merit=merit;
                                have=true;
                            }
                            return;
                        }
                        if(feasible&&e.violations)return;
                        if(!feasible&&has_best&&better(state.objective,best_value)&&!better(e.objective,best_value))return;
                        auto a=ranking(e),b=have?ranking(selected):std::make_pair(UINT64_MAX,1e300);
                        if(!have||a.first<b.first||(a.first==b.first&&(a.second<b.second-1e-8||(std::abs(a.second-b.second)<1e-8&&better(e.objective,selected.objective))))){selected=std::move(e);have=true;}
                    };
                    const auto old_violations=state.unsat.size();
                    const double trial_start=elapsed();
                    const bool domain_available=optimality_options.step_domain_search&&feasible
                        &&!state.objective_search_variables.empty()&&trial_start>=next_step_domain
                        &&step_domain_seconds<std::min(12.0,timeout*.02);
                    const bool affine_available=optimality_options.affine_face_search&&feasible
                        &&trial_start>=next_affine_face&&affine_face_seconds<std::min(15.0,timeout*.02);
                    const auto context=!feasible?Context::repair:(stale?Context::plateau:Context::improving);
                    const auto arm=schedule_operators
                        ?operators.select(context,{true,domain_available,affine_available}):std::nullopt;
                    auto scalar_moves=[&](){
                        for(size_t v:scan){
                            unsigned saved_slack=0;
                            for(auto value:state.candidates(v,radius,true)){
                                // Feasible coordinate probes are scored directly;
                                // definition projection remains a repair primitive.
                                auto evaluated=state.evaluate({{v,value}},!feasible&&project_repair,!feasible&&project_repair);
                                if(optimality_options.slack_repair&&feasible&&evaluated.violations
                                   &&better(evaluated.objective,state.objective)&&saved_slack<2&&raw_slack_probes.size()<24){
                                    raw_slack_probes.push_back({{v,value}});++saved_slack;
                                }
                                choose(std::move(evaluated));
                            }
                            if(elapsed()>=exploration_until)break;
                            if(feasible&&have&&scan.size()>100)break;
                        }
                    };
                    if(!arm||*arm==Arm::scalar)scalar_moves();
                    if(domain_available&&(!arm||*arm==Arm::domain)){
                        const double began=elapsed();
                        const double allowance=std::min({.035,exploration_until-began,
                            std::min(12.0,timeout*.02)-step_domain_seconds});
                        if(allowance>0){
                            auto available=[&](){return elapsed()<began+allowance;};
                            const Int previous_choice=have?selected.objective:state.objective;
                            auto evaluate_direction=[&](const Move& direction,std::optional<size_t> guard=std::nullopt){
                                ++step_domain_calls;
                                auto proposals=omt_step_domain_moves(solver,state.x,state.lo,state.hi,direction,available,8,guard);
                                step_domain_moves+=proposals.size();
                                for(auto& move:proposals){
                                    if(!available())break;
                                    choose(state.evaluate(std::move(move),false,false));
                                }
                            };
                            if(last_step_direction.size()>1&&available()){
                                ++step_domain_trajectory_calls;
                                evaluate_direction(last_step_direction);
                            }
                            unsigned visited=0;
                            for(size_t variable:state.objective_search_variables){
                                if(!available()||visited==12)break;
                                if(!solver._vars[variable].is_nia)continue;
                                ++visited;
                                evaluate_direction({{variable,1}});
                            }
                            if(optimality_options.guarded_step_jumps&&!have&&available()){
                                unsigned attempted=0;
                                auto evaluate_branch_moves=[&](const Move& direction){
                                    std::set<size_t> guards;
                                    for(const auto& [variable,stride]:direction)
                                        for(int clause:solver._vars[variable].clause_idxs){
                                            if(!available())return;
                                            for(int id:solver._clauses[clause].bool_literals){
                                                const size_t guard=size_t(solver._lits[std::abs(id)].delta);
                                                if(state.lo[guard]!=state.hi[guard])guards.insert(guard);
                                            }
                                            if(guards.size()>=8)break;
                                        }
                                    for(size_t guard:guards){
                                        if(attempted>=8||!available())break;
                                        ++attempted;
                                        ++guarded_step_calls;
                                        evaluate_direction(direction,guard);
                                    }
                                };
                                if(last_step_direction.size()>1)evaluate_branch_moves(last_step_direction);
                                unsigned examined=0;
                                for(size_t variable:state.objective_search_variables){
                                    if(have||attempted>=8||examined>=4||!available())break;
                                    if(!solver._vars[variable].is_nia)continue;
                                    ++examined;
                                    evaluate_branch_moves({{variable,1}});
                                }
                                if(have)++guarded_step_selections;
                            }
                            if(have&&better(selected.objective,previous_choice))++step_domain_selections;
                            step_domain_seconds+=elapsed()-began;
                        }
                        next_step_domain=elapsed()+.2;
                    }
                    // A false product disequality can have several zero
                    // factors. Moving any one coordinate leaves its truth and
                    // repair distance unchanged; cross that plateau atomically.
                    if(!feasible&&elapsed()<exploration_until&&round%4==0&&(!have||selected.violations>=state.unsat.size())){
                        for(auto move:zero_product_moves(solver,state.x,state.lo,state.hi,repair_clauses,32)){
                            choose(state.evaluate(std::move(move),project_repair,project_repair));
                            if(elapsed()>=timeout)break;
                        }
                    }
                    // Repair an improving raw probe through a general integer
                    // affine witness. Proposals carry no proof status; projection
                    // and the existing complete exact ranking still gate them.
                    if((!arm||*arm==Arm::scalar)&&optimality_options.slack_repair&&feasible&&!have&&variables.size()<=100
                       &&elapsed()>=next_slack&&slack_seconds<std::min(20.0,timeout*.02)){
                        const double began=elapsed();
                        const double allowance=std::min({.05,timeout-began,
                            std::min(20.0,timeout*.02)-slack_seconds});
                        const double until=began+allowance;
                        auto available=[&](){return elapsed()<until;};
                        for(const auto& probe:raw_slack_probes){
                            if(!available())break;
                            ++slack_calls;
                            auto proposals=omt_slack_repair_moves(solver,state.x,state.lo,state.hi,
                                probe,state.defined_variables,available,16);
                            slack_proposals+=proposals.size();
                            for(auto& move:proposals){
                                if(!available())break;
                                auto candidate=state.evaluate(std::move(move),true,true);
                                if(!available())break;
                                choose(std::move(candidate));
                            }
                        }
                        if(have)++slack_selections;
                        slack_seconds+=elapsed()-began;
                        next_slack=elapsed()+1;
                    }
                    if(affine_available&&(!arm||*arm==Arm::affine)&&!have){
                        const double began=elapsed();
                        const double allowance=std::min({.03,exploration_until-began,
                            std::min(15.0,timeout*.02)-affine_face_seconds});
                        if(allowance>0){
                            auto available=[&](){return elapsed()<began+allowance;};
                            ++affine_face_calls;
                            auto proposals=omt_affine_face_moves(solver,state.x,state.lo,state.hi,available);
                            affine_face_moves+=proposals.size();
                            for(auto& move:proposals){
                                if(!available())break;
                                choose(state.evaluate(std::move(move),false,false));
                            }
                            if(have)++affine_face_selections;
                            affine_face_seconds+=elapsed()-began;
                        }
                        next_affine_face=elapsed()+1;
                    }
                    const bool arm_proposed=arm&&have;
                    const double trial_cost=arm?std::max(0.,elapsed()-trial_start)*200:0;
                    if(arm&&!have&&*arm!=Arm::scalar)scalar_moves();
                    if(optimality_options.polynomial_arc_search&&feasible&&has_best&&!have&&elapsed()>=next_arc){
                        const double began=elapsed();
                        const double allowance=std::min({.045,exploration_until-began,
                            std::min(12.0,timeout*.02)-arc_seconds});
                        if(allowance>0){
                            ++arc_calls;
                            auto proposals=omt_polynomial_arc_moves(solver,state.x,state.lo,state.hi,allowance);
                            arc_moves+=proposals.size();
                            for(auto& move:proposals){
                                if(elapsed()>=began+allowance)break;
                                choose(state.evaluate(std::move(move),false,false));
                            }
                            if(have)++arc_selections;
                            arc_seconds+=elapsed()-began;
                        }
                        next_arc=elapsed()+.5;
                    }
                    bool neighborhood_selected=false;
                    if((!have||selected.violations)&&!proposed_neighborhood_broken.empty()){
                        const double began=elapsed();
                        const double allowance=std::min({.08,exploration_until-began,neighborhood_budget-neighborhood_seconds});
                        if(allowance>0){
                            Assignment proposed=state.x,repaired;
                            std::vector<size_t> held;
                            for(auto [v,value]:proposed_neighborhood_move){
                                proposed[v]=value;
                                held.push_back(v);
                            }
                            ++neighborhood_calls;
                            if(repair_omt_neighborhood(solver,proposed,held,proposed_neighborhood_broken,
                                                       proposed_neighborhood_goal.get_str(),allowance,repaired)
                               &&elapsed()<exploration_until){
                                Move changes;
                                for(size_t v=0;v<repaired.size();++v)
                                    if(repaired[v]!=state.x[v])changes.emplace_back(v,repaired[v]);
                                auto candidate=state.evaluate(std::move(changes),false,false);
                                if(candidate.cost!=UINT64_MAX&&!candidate.violations&&better(candidate.objective,best_value)){
                                    selected=std::move(candidate);
                                    have=neighborhood_selected=true;
                                    ++neighborhood_selections;
                                }
                            }
                            neighborhood_seconds+=elapsed()-began;
                        }
                        next_neighborhood=elapsed()+.3;
                    }
                    auto observe_operator=[&](bool accepted){
                        if(!arm)return;
                        ++operator_trials[arm_index(*arm)];
                        const bool operator_selected=arm_proposed&&!neighborhood_selected;
                        const double repaired=operator_selected&&selected.violations<old_violations
                            ?double(old_violations-selected.violations)/old_violations:0;
                        operators.observe(context,*arm,{operator_selected&&accepted,
                            operator_selected&&selected.violations==0,repaired,trial_cost});
                    };
                    if(elapsed()>=timeout)break;
                    if(adaptive&&feasible&&!have&&improving_escape&&goal_score.stalled_at_feasible_point()){
                        ++goal_pressure_updates;
                        observe_operator(false);
                        continue;
                    }
                    bool accepted_improvement=false;
                    if(have){
                        if(adaptive&&feasible&&selected.violations){
                            ++goal_escape_moves;
                            if(remember_escapes)escape_history.entered(selected.clauses);
                        }
                        state.apply(selected);++steps;
                        if(adaptive)goal_score.observe(state.total_cost,goal_gap(state.objective));
                        if(state.unsat.empty()){
                            Assignment previous=best;
                            if((!has_best||better(state.objective,best_value))&&accept(state.x)){
                                accepted_improvement=true;
                                accelerate(previous);stale=0;radius=std::min(uint64_t(1)<<40,radius*2);
                            }
                            else{
                                if(remember_escapes&&escape_history.failed())++goal_escape_failures;
                                ++stale;
                            }
                        }else ++stale;
                    }else ++stale;
                    observe_operator(accepted_improvement);
                    if(elapsed()>=timeout)break;
                    if((feasible&&!have)||stale>300){
                        if(remember_escapes&&escape_history.failed())++goal_escape_failures;
                        if(adaptive&&!feasible)goal_score.stalled_during_repair();
                        if(has_best)state.reset(best);
                        // First try an improving objective kick with the least
                        // damage; otherwise diversify decision variables.
                        State::Evaluation kick;bool has_kick=false;
                        if(!coordinate_core&&has_best&&round%3!=0)for(size_t v:state.objective_search_variables){
                            for(auto value:state.candidates(v,std::min(uint64_t(1)<<40,uint64_t(1)<<(round%41)),false)){
                                if(elapsed()>=timeout)break;
                                auto e=state.evaluate({{v,value}},true,true);if(e.cost==UINT64_MAX||!better(e.objective,best_value))continue;
                                if(!has_kick||e.violations<kick.violations||(e.violations==kick.violations&&e.distance<kick.distance)){kick=std::move(e);has_kick=true;}
                                // Switch a guarding Boolean together with the
                                // objective, then repair the activated branch.
                                std::set<size_t> guards;
                                for(int c:solver._vars[v].clause_idxs)for(int id:solver._clauses[c].bool_literals)guards.insert(size_t(solver._lits[std::abs(id)].delta));
                                unsigned tried=0;
                                for(size_t b:guards){if(elapsed()>=timeout)break;auto macro=state.evaluate({{v,value},{b,-state.x[b]}},true,true);
                                    if(macro.cost!=UINT64_MAX&&better(macro.objective,best_value)&&(!has_kick||macro.violations<kick.violations||(macro.violations==kick.violations&&macro.distance<kick.distance))){kick=std::move(macro);has_kick=true;}
                                    if(++tried>=8)break;}
                            }
                            if(elapsed()>=timeout)break;
                        }
                        if(elapsed()>=timeout)break;
                        if(has_kick)state.apply(kick);
                        const unsigned kicks=has_kick?0:1+solver.mt()%std::min(size_t(4),variables.size());
                        for(unsigned k=0;k<kicks;++k){if(elapsed()>=timeout)break;size_t v=variables[solver.mt()%variables.size()];auto points=state.candidates(v,1+solver.mt()%32,false);if(points.empty())continue;
                            auto e=state.evaluate({{v,points[solver.mt()%points.size()]}},project_repair,project_repair);if(e.cost!=UINT64_MAX&&elapsed()<timeout)state.apply(e);}
                        radius=1;stale=0;
                    }
                    if(!state.unsat.empty()&&round%32==0){
                        if(adaptive&&solver.mt()%10==0){
                            for(size_t c=0;c<state.sat.size();++c)if(state.sat[c]&&state.weight[c]>1)--state.weight[c];
                        }else{
                            for(size_t c:state.unsat)if(state.weight[c]<100000)++state.weight[c];
                        }
                        state.rescore();
                    }
                }
                if(beaten())termination=stop_reason();
            }
        }
    }catch(const std::exception& e){error=e.what();termination="error";}
    std::string status=has_best?"sat":(termination=="preprocessing_unsat"?"unsat":(error.empty()?"unknown":"error"));
    std::cout<<std::setprecision(12)<<"{\"event\":\"final\",\"status\":"<<quote(status)
        <<",\"direction\":"<<quote(solver.omt_direction)<<",\"objective_value\":"<<(has_best?quote(best_value.get_str()):"null")
        <<",\"elapsed_seconds\":"<<elapsed()<<",\"time_to_best_seconds\":"<<(has_best?std::to_string(best_time):"null")
        <<",\"model_validated\":"<<(has_best?"true":"false")<<",\"is_optimal\":"<<(optimality.proved?"true":"false")<<",\"steps\":"<<steps
        <<",\"termination\":"<<quote(termination)<<",\"error\":"<<quote(error)
        <<",\"large_target_magnitude\":"<<(large_schedule.enabled()?quote(large_schedule.magnitude().get_str()):"null")
        <<",\"large_target_attempts\":"<<large_attempts<<",\"large_target_slices\":"<<large_slices
        <<",\"large_target_seconds\":"<<large_seconds<<",\"large_target_reached\":"<<(large_schedule.reached()?"true":"false")
        <<",\"large_target_status\":"<<quote(large_schedule.reached()?"reached":large_status)
        <<",\"is_unbounded\":"<<(unbounded.proved?"true":"false")
        <<",\"unbounded_threshold\":"<<(unbounded_threshold.empty()?"null":quote(proof_threshold.get_str()))
        <<",\"unbounded_attempts\":"<<unbounded_attempts<<",\"unbounded_queries\":"<<unbounded.queries
        <<",\"unbounded_seconds\":"<<unbounded_seconds<<",\"unbounded_status\":"<<quote(unbounded_status)
        <<",\"unbounded_direction_backend\":"<<quote(unbounded_threshold.empty()?"disabled":unbounded.direction_backend)
        <<",\"axis_projection_status\":"<<quote(axis_projection_status)
        <<",\"axis_projection_seconds\":"<<axis_projection_seconds
        <<",\"trajectory_ray_attempts\":"<<trajectory_ray_attempts
        <<",\"polynomial_ray_attempts\":"<<polynomial_ray_attempts
        <<",\"projected_trajectory_ray\":"<<(trajectory.projected?"true":"false")
        <<",\"restore_trajectory_ray\":"<<(trajectory.restore_projection?"true":"false")
        <<",\"projected_trajectory_only\":"<<(trajectory.projection_only?"true":"false")
        <<",\"mask_trajectory_ray\":"<<(trajectory.mask?"true":"false")
        <<",\"projected_ray_attempts\":"<<projected_ray_attempts
        <<",\"mixed_ray_attempts\":"<<mixed_ray_attempts
        <<",\"mixed_trajectory_ray\":"<<(trajectory.mixed?"true":"false")
        <<",\"trajectory_only_ray\":"<<(trajectory.skip_direction_search?"true":"false")
        <<",\"trajectory_ray_seconds\":"<<trajectory_ray_seconds
        <<",\"step_domain_ray\":"<<((trajectory.step_domain||trajectory.stalled_axis)?"true":"false")
        <<",\"stalled_axis_ray\":"<<(trajectory.stalled_axis?"true":"false")
        <<",\"step_domain_ray_attempts\":"<<step_domain_ray_attempts
        <<",\"step_domain_ray_seconds\":"<<step_domain_ray_seconds
        <<",\"unbounded_direction_steps\":"<<unbounded.direction_steps
        <<",\"unbounded_guided_attempts\":"<<unbounded.guided_attempts
        <<",\"unbounded_fixed_set_adjustments\":"<<unbounded.fixed_set_adjustments
        <<",\"time_to_unbounded_seconds\":";
    if(unbounded.proved)std::cout<<unbounded_time;else std::cout<<"null";
    std::cout<<",\"unbounded_certificate\":"<<(unbounded.proved?unbounded.certificate_json:"null")
        <<",\"prove_optimal\":"<<(optimality_options.enabled?"true":"false")
        <<",\"smt_improvement\":"<<(smt_improvement?"true":"false")
        <<",\"strict_bound_sls\":"<<(strict_bound_sls?"true":"false")
        <<",\"no_objective_sls\":"<<(no_objective_sls?"true":"false")
        <<",\"strict_bound_sls_attempts\":"<<strict_bound_sls_attempts
        <<",\"strict_bound_sls_steps\":"<<strict_bound_sls_steps
        <<",\"strict_bound_sls_accepted\":"<<strict_bound_sls_accepted
        <<",\"strict_bound_sls_unavailable\":"<<strict_bound_sls_unavailable
        <<",\"strict_bound_sls_seconds\":"<<strict_bound_sls_seconds
        <<",\"incumbent_search\":"<<quote(incumbent_search_name)
        <<",\"incumbent_search_attempts\":"<<incumbent_search_attempts
        <<",\"incumbent_search_queries\":"<<incumbent_search_queries
        <<",\"incumbent_search_neighborhoods\":"<<incumbent_search_neighborhoods
        <<",\"incumbent_search_accepted\":"<<incumbent_search_accepted
        <<",\"incumbent_search_seconds\":"<<incumbent_search_seconds
        <<",\"coordinate_core\":"<<(coordinate_core?"true":"false")
        <<",\"direct_coordinate_repair\":"<<(optimality_options.direct_coordinate_repair?"true":"false")
        <<",\"legacy_acceleration_moves\":"<<legacy_acceleration_moves
        <<",\"adaptive_goal_score\":"<<(optimality_options.adaptive_goal_score?"true":"false")
        <<",\"goal_initialization\":"<<(optimality_options.goal_initialization?"true":"false")
        <<",\"goal_seed_candidates\":"<<goal_seed_candidates
        <<",\"goal_seed_accepted\":"<<(goal_seed_accepted?"true":"false")
        <<",\"goal_seed_repair_attempts\":"<<goal_seed_repair_attempts
        <<",\"goal_seed_repaired\":"<<(goal_seed_repaired?"true":"false")
        <<",\"objective_frontier\":"<<(optimality_options.objective_frontier?"true":"false")
        <<",\"frontier_scouts\":"<<frontier_scouts
        <<",\"frontier_bounds\":"<<frontier_bounds
        <<",\"certified_gap_proof\":"<<(optimality_options.certified_gap_proof?"true":"false")
        <<",\"certified_gap_checks\":"<<certified_gap_checks
        <<",\"frontier_proved_bound\":"<<(frontier.lower_bound()?quote(oriented(*frontier.lower_bound()).get_str()):"null")
        <<",\"goal_escape_moves\":"<<goal_escape_moves
        <<",\"goal_pressure_updates\":"<<goal_pressure_updates
        <<",\"goal_escape_memory\":"<<(optimality_options.goal_escape_memory?"true":"false")
        <<",\"goal_escape_failures\":"<<goal_escape_failures
        <<",\"goal_escape_penalized\":"<<goal_escape_penalized
        <<",\"affine_face_search\":"<<(optimality_options.affine_face_search?"true":"false")
        <<",\"affine_face_calls\":"<<affine_face_calls
        <<",\"affine_face_moves\":"<<affine_face_moves
        <<",\"affine_face_selections\":"<<affine_face_selections
        <<",\"affine_face_seconds\":"<<affine_face_seconds
        <<",\"step_domain_search\":"<<(optimality_options.step_domain_search?"true":"false")
        <<",\"step_domain_calls\":"<<step_domain_calls
        <<",\"step_domain_trajectory_calls\":"<<step_domain_trajectory_calls
        <<",\"polynomial_arc_search\":"<<(optimality_options.polynomial_arc_search?"true":"false")
        <<",\"polynomial_arc_calls\":"<<arc_calls
        <<",\"polynomial_arc_moves\":"<<arc_moves
        <<",\"polynomial_arc_selections\":"<<arc_selections
        <<",\"polynomial_arc_seconds\":"<<arc_seconds
        <<",\"guarded_step_jumps\":"<<(optimality_options.guarded_step_jumps?"true":"false")
        <<",\"guarded_step_calls\":"<<guarded_step_calls
        <<",\"guarded_step_selections\":"<<guarded_step_selections
        <<",\"objective_neighborhood_repair\":"<<(optimality_options.objective_neighborhood_repair?"true":"false")
        <<",\"objective_neighborhood_calls\":"<<neighborhood_calls
        <<",\"objective_neighborhood_selections\":"<<neighborhood_selections
        <<",\"objective_neighborhood_seconds\":"<<neighborhood_seconds
        <<",\"step_domain_moves\":"<<step_domain_moves
        <<",\"step_domain_selections\":"<<step_domain_selections
        <<",\"step_domain_seconds\":"<<step_domain_seconds
        <<",\"operator_schedule\":"<<quote(operator_schedule==OmtOperatorSchedule::windowed_ucb?"ucb":
                                               (schedule_operators?"round-robin":"fixed"))
        <<",\"operator_trials\":["<<operator_trials[0]<<','<<operator_trials[1]<<','<<operator_trials[2]<<']'
        <<",\"optimality_plain_z3_proof\":"<<(optimality_options.plain_z3_proof?"true":"false")
        <<",\"independent_optimize\":"<<(independent_optimize?"true":"false")
        <<",\"seed_optimize_bound\":"<<(optimality_options.seed_optimize_bound?"true":"false")
        <<",\"optimality_stall_seconds\":"<<optimality_options.stall_seconds
        <<",\"optimality_timeout_seconds\":"<<optimality_options.timeout_seconds
        <<",\"optimality_proof_budget_seconds\":"<<(dedicated_proof_budget?optimality_options.proof_budget_seconds:0)
        <<",\"optimality_attempts\":"<<optimality_attempts
        <<",\"optimality_seconds\":"<<optimality_seconds
        <<",\"conditional_objective_bound\":"<<(optimality_options.conditional_objective_bound?"true":"false")
        <<",\"conditional_bound_attempts\":"<<guard_attempts
        <<",\"conditional_bounds_learned\":"<<guard_bounds.size()
        <<",\"conditional_bound_seconds\":"<<guard_seconds
        <<",\"source_projection_proof\":"<<(optimality_options.source_projection_proof?"true":"false")
        <<",\"source_projection_attempts\":"<<projection_attempts
        <<",\"source_projection_seconds\":"<<projection_seconds
        <<",\"integer_budget_proof\":"<<(optimality_options.integer_budget_proof?"true":"false")
        <<",\"integer_budget_proof_attempts\":"<<integer_budget_attempts
        <<",\"integer_budget_proof_seconds\":"<<integer_budget_seconds
        <<",\"symbolic_cover_proof\":"<<(optimality_options.symbolic_cover_proof?"true":"false")
        <<",\"symbolic_cover_proof_attempts\":"<<symbolic_cover_attempts
        <<",\"symbolic_cover_proof_seconds\":"<<symbolic_cover_seconds
        <<",\"product_threshold_proof\":"<<(optimality_options.product_threshold_proof?"true":"false")
        <<",\"product_threshold_proof_attempts\":"<<product_threshold_attempts
        <<",\"product_threshold_proof_seconds\":"<<product_threshold_seconds
        <<",\"product_threshold_witness\":"<<(optimality_options.product_threshold_witness?"true":"false")
        <<",\"product_threshold_witnesses_accepted\":"<<product_threshold_witnesses_accepted
        <<",\"quadratic_ellipsoid\":"<<(optimality_options.quadratic_ellipsoid?"true":"false")
        <<",\"quadratic_ellipsoid_attempts\":"<<quadratic_attempts
        <<",\"quadratic_ellipsoid_seconds\":"<<quadratic_seconds
        <<",\"optimality_status\":"<<quote(optimality_status)
        <<",\"optimality_schedule\":"<<quote(optimality_options.resume?"persistent_v1":(optimality_options.search_window_seconds>0?"windowed_v1":"adaptive_v1"))
        <<",\"optimality_search_window_seconds\":"<<optimality_options.search_window_seconds
        <<",\"optimality_resume\":"<<(optimality_options.resume?"true":"false")
        <<",\"optimality_burst\":"<<(optimality_options.burst?"true":"false")
        <<",\"optimality_cutset\":"<<(optimality_options.cutset?"true":"false")
        <<",\"optimality_balanced\":"<<(optimality_options.balanced?"true":"false")
        <<",\"optimality_tail\":"<<(optimality_options.tail?"true":"false")
        <<",\"optimality_tail_caps\":"<<optimality_schedule.tail_caps()
        <<",\"advisory_share\":"<<optimality_options.advisory_share
        <<",\"optimality_bv_seconds\":"<<optimality_options.bv_seconds
        <<",\"optimality_guarded_product\":"<<(optimality_options.guarded_product?"true":"false")
        <<",\"residue_bound_proof\":"<<(optimality_options.residue_bound_proof?"true":"false")
        <<",\"optimality_bursts\":"<<optimality_bursts
        <<",\"optimality_worker_starts\":"<<(optimality_session?optimality_session->starts():optimality_attempts)
        <<",\"optimality_worker_resumes\":"<<(optimality_session?optimality_session->resumes():0)
        <<",\"optimality_next_timeout_seconds\":"<<optimality_schedule.next_timeout()
        <<",\"optimality_sat_models_accepted\":"<<optimality_sat_models_accepted
        <<",\"slack_repair_enabled\":"<<(optimality_options.slack_repair?"true":"false")
        <<",\"slack_repair_calls\":"<<slack_calls
        <<",\"slack_repair_proposals\":"<<slack_proposals
        <<",\"slack_repair_selections\":"<<slack_selections
        <<",\"slack_repair_seconds\":"<<slack_seconds
        <<",\"isolate_exchange_context_enabled\":"<<(optimality_options.isolate_exchange_context?"true":"false")
        <<",\"objective_slice_enabled\":"<<(optimality_options.objective_slice?"true":"false")
        <<",\"sls_guided_slice\":"<<(optimality_options.sls_guided_slice?"true":"false")
        <<",\"objective_activity\":"<<quote(activity_mode==OmtObjectiveActivity::all?"all":
                                             activity_mode==OmtObjectiveActivity::initial?"initial":"off")
        <<",\"objective_activity_pairs\":"<<(objective_activity?objective_activity->pairs:0)
        <<",\"objective_activity_handoffs\":"<<(objective_activity?objective_activity->handoffs:0)
        <<",\"objective_activity_probe_seconds\":"<<(objective_activity?objective_activity->seconds:0)
        <<",\"objective_slice_budget_seconds\":"<<optimality_options.objective_slice_budget_seconds
        <<",\"smt_exchange_mode\":"<<quote(optimality_options.smt_exchange==1?"backend":"disabled")
        <<",\"initial_z3_attempts\":"<<initial_z3_attempts
        <<",\"initial_z3_seconds\":"<<initial_z3_seconds
        <<",\"initial_z3_after_seconds\":"<<optimality_options.initial_z3_after_seconds
        <<",\"initial_z3_timeout_seconds\":"<<optimality_options.initial_z3_timeout_seconds
        <<",\"initial_z3_status\":"<<quote(initial_z3_status)
        <<",\"initial_z3_model_accepted\":"<<(initial_z3_model_accepted?"true":"false")
        <<",\"optimality_reason\":"<<quote(optimality.reason)
        <<",\"optimality_proved_value\":"<<(optimality.proved?quote(best_value.get_str()):"null")
        <<",\"time_to_optimality_seconds\":";
    if(optimality.proved)std::cout<<optimality_time;else std::cout<<"null";
    std::cout<<"}"<<std::endl;
    return error.empty()?0:2;
}
}
