#pragma once
// Exact interval consequences of the original conjunction. Search statistics
// only select which consequences to publish; no observed domain is assumed.
#include "nia_omt_proof_handoff.h"
#include <functional>
#include <unordered_map>

namespace nia {
struct OmtBoundPropagationStats {
    unsigned rounds = 0, variables = 0, updates = 0, emitted = 0;
};
struct OmtBoundPropagationResult {
    z3::expr_vector lemmas;
    OmtBoundPropagationStats stats;
    explicit OmtBoundPropagationResult(z3::context& context) : lemmas(context) {}
};
namespace bound_propagation_detail {
using Int = mpz_class;
struct Unsupported {};
struct End {
    int infinity = 0;
    Int value = 0;
    End() = default;
    explicit End(Int n) : value(std::move(n)) {}
    static End infinite(int sign) { End e; e.infinity = sign; return e; }
};
inline bool less(const End& a, const End& b) {
    return a.infinity != b.infinity ? a.infinity < b.infinity : !a.infinity && a.value < b.value;
}
inline End negate(End e) { e.infinity = -e.infinity; e.value = -e.value; return e; }
inline void check_size(const Int& n) {
    if (mpz_sizeinbase(n.get_mpz_t(), 2) > 4096) throw Unsupported{};
}
inline End add(const End& a, const End& b) {
    if (a.infinity && b.infinity && a.infinity != b.infinity) throw Unsupported{};
    if (a.infinity) return a;
    if (b.infinity) return b;
    Int n = a.value + b.value; check_size(n); return End(std::move(n));
}
inline End multiply(const End& a, const End& b) {
    if ((!a.infinity && a.value == 0) || (!b.infinity && b.value == 0)) return End(Int(0));
    if (a.infinity || b.infinity) {
        const int sa = a.infinity ? a.infinity : mpz_sgn(a.value.get_mpz_t());
        const int sb = b.infinity ? b.infinity : mpz_sgn(b.value.get_mpz_t());
        return End::infinite(sa * sb);
    }
    Int n = a.value * b.value; check_size(n); return End(std::move(n));
}
struct Interval {
    End lower = End::infinite(-1), upper = End::infinite(1);
    static Interval point(const Int& n) { return {End(n), End(n)}; }
};
inline Interval multiply(const Interval& a, const Interval& b) {
    const End p[] = {multiply(a.lower,b.lower), multiply(a.lower,b.upper),
                     multiply(a.upper,b.lower), multiply(a.upper,b.upper)};
    Interval r{p[0],p[0]};
    for (const auto& e : p) { if (less(e,r.lower)) r.lower=e; if (less(r.upper,e)) r.upper=e; }
    return r;
}
class Propagation {
    z3::context& context;
    std::function<void()> check;
    std::vector<z3::expr> atoms;
    std::map<unsigned,z3::expr> variables;
    std::unordered_map<unsigned,Interval> bounds, memo;
    OmtBoundPropagationStats stats;
    void tick() const { if (check) check(); }
    static bool variable(const z3::expr& e) {
        return e.is_int() && e.is_const() && !e.is_numeral()
            && e.decl().decl_kind()==Z3_OP_UNINTERPRETED;
    }
    Interval evaluate(const z3::expr& e, unsigned depth=0) {
        tick(); if (depth>128 || memo.size()>30000 || !e.is_int()) return {};
        auto prior=memo.find(e.id()); if(prior!=memo.end()) return prior->second;
        Interval value;
        try {
            if(e.is_numeral()) { Int n(Z3_get_numeral_string(context,e),10);check_size(n);value=Interval::point(n); }
            else if(variable(e)) value=bounds[e.id()];
            else if(e.is_app()) {
                const auto op=e.decl().decl_kind();
                if(op==Z3_OP_ADD||op==Z3_OP_SUB||op==Z3_OP_UMINUS) {
                    value=Interval::point(0);
                    for(unsigned i=0;i<e.num_args();++i) {
                        auto part=evaluate(e.arg(i),depth+1);
                        if(op==Z3_OP_UMINUS||(op==Z3_OP_SUB&&(i>0||e.num_args()==1)))
                            part={negate(part.upper),negate(part.lower)};
                        value={add(value.lower,part.lower),add(value.upper,part.upper)};
                    }
                } else if(op==Z3_OP_MUL) {
                    value=Interval::point(1);
                    for(unsigned i=0;i<e.num_args();++i) value=multiply(value,evaluate(e.arg(i),depth+1));
                    // Identical even factors remain nonnegative even when
                    // interval multiplication loses their correlation.
                    if(e.num_args()==2&&z3::eq(e.arg(0),e.arg(1))&&less(value.lower,End(Int(0))))
                        value.lower=End(Int(0));
                } else if(op==Z3_OP_POWER&&e.num_args()==2&&e.arg(1).is_numeral()) {
                    Int exponent(Z3_get_numeral_string(context,e.arg(1)),10);
                    if(exponent<0||exponent>16) throw Unsupported{};
                    auto base=evaluate(e.arg(0),depth+1); value=Interval::point(1);
                    for(unsigned i=0;i<exponent.get_ui();++i) value=multiply(value,base);
                    if(exponent>0&&mpz_even_p(exponent.get_mpz_t())&&less(value.lower,End(Int(0))))
                        value.lower=End(Int(0));
                } else if(op==Z3_OP_ITE&&e.num_args()==3) {
                    auto a=evaluate(e.arg(1),depth+1), b=evaluate(e.arg(2),depth+1);
                    value={less(a.lower,b.lower)?a.lower:b.lower,less(a.upper,b.upper)?b.upper:a.upper};
                }
            }
        } catch(const Unsupported&) { value={}; }
        memo.emplace(e.id(),value); return value;
    }
    bool tighten(const z3::expr& e,const Interval& next) {
        if(!variable(e)) return false;
        auto& current=bounds[e.id()]; bool changed=false;
        if(!next.lower.infinity&&less(current.lower,next.lower)) { current.lower=next.lower;changed=true; }
        if(!next.upper.infinity&&less(next.upper,current.upper)) { current.upper=next.upper;changed=true; }
        if(changed) {++stats.updates;memo.clear();}
        return changed;
    }
    bool comparison(z3::expr e) {
        bool negative=false;
        if(e.is_not()) {negative=true;e=e.arg(0);}
        if(!e.is_app()||e.num_args()!=2||!e.arg(0).is_int()||!e.arg(1).is_int()) return false;
        auto op=e.decl().decl_kind();
        if(op==Z3_OP_EQ) {
            if(negative) return false;
            auto a=evaluate(e.arg(0)),b=evaluate(e.arg(1));
            bool changed=tighten(e.arg(0),b); return tighten(e.arg(1),a)||changed;
        }
        if(op!=Z3_OP_LE&&op!=Z3_OP_LT&&op!=Z3_OP_GE&&op!=Z3_OP_GT) return false;
        bool reverse=op==Z3_OP_GE||op==Z3_OP_GT;
        bool strict=op==Z3_OP_LT||op==Z3_OP_GT;
        if(negative){reverse=!reverse;strict=!strict;}
        auto left=reverse?e.arg(1):e.arg(0),right=reverse?e.arg(0):e.arg(1);
        auto a=evaluate(left),b=evaluate(right);
        if(strict) {
            try {
                if(!b.upper.infinity){b.upper.value-=1;check_size(b.upper.value);}
                if(!a.lower.infinity){a.lower.value+=1;check_size(a.lower.value);}
            }catch(const Unsupported&){return false;}
        }
        bool changed=tighten(left,{End::infinite(-1),b.upper});
        return tighten(right,{a.lower,End::infinite(1)})||changed;
    }
public:
    Propagation(z3::context& ctx,const z3::expr_vector& hard,std::function<void()> checkpoint)
        :context(ctx),check(std::move(checkpoint)) {
        if(&hard.ctx()!=&context)throw std::invalid_argument("bound propagation context mismatch");
        std::vector<z3::expr> pending;std::set<unsigned> seen;
        for(auto e:hard)pending.push_back(e);
        while(!pending.empty()) {
            tick();auto e=pending.back();pending.pop_back();
            if(!seen.insert(e.id()).second)continue;
            if(seen.size()>30000)break;
            if(e.is_and())for(auto a:e.args())pending.push_back(a);else atoms.push_back(e);
        }
        pending=atoms;seen.clear();
        while(!pending.empty()) {
            tick();auto e=pending.back();pending.pop_back();if(!seen.insert(e.id()).second)continue;
            if(seen.size()>30000)break;
            if(variable(e))variables.emplace(e.id(),e);
            if(e.is_app())for(auto a:e.args())pending.push_back(a);
        }
    }
    OmtBoundPropagationResult run(const z3::expr& objective,const OmtProofHandoffHints& hints,size_t limit) {
        if(&objective.ctx()!=&context||!objective.is_int())throw std::invalid_argument("integer objective required");
        bool changed=true;
        for(unsigned round=0;changed&&round<128;++round) {
            ++stats.rounds;changed=false;memo.clear();
            for(const auto& atom:atoms){tick();changed=comparison(atom)||changed;}
        }
        OmtBoundPropagationResult result(context);std::set<std::string> emitted;
        auto publish=[&](const z3::expr& expression,const Interval& interval){
            for(bool lower:{true,false}) {
                tick();const auto& bound=lower?interval.lower:interval.upper;
                if(bound.infinity||result.lemmas.size()>=limit)continue;
                auto value=context.int_val(bound.value.get_str().c_str());
                auto lemma=lower?expression>=value:expression<=value;
                if(emitted.insert(lemma.to_string()).second)result.lemmas.push_back(lemma);
            }
        };
        memo.clear();publish(objective,evaluate(objective));
        std::vector<std::pair<uint64_t,unsigned>> order;
        for(const auto& item:variables) {
            auto p=hints.variable_pressure.find(item.second.decl().name().str());
            order.push_back({p==hints.variable_pressure.end()?0:p->second,item.first});
        }
        std::stable_sort(order.begin(),order.end(),[](const auto& a,const auto& b){return a.first>b.first;});
        for(const auto& entry:order)publish(variables.at(entry.second),bounds[entry.second]);
        stats.variables=variables.size();stats.emitted=result.lemmas.size();result.stats=stats;return result;
    }
};
} // namespace bound_propagation_detail
inline OmtBoundPropagationResult derive_omt_bounds(z3::context& context,const z3::expr_vector& hard,
    const z3::expr& objective,const OmtProofHandoffHints& hints={},
    const std::function<void()>& checkpoint={},size_t limit=256) {
    return bound_propagation_detail::Propagation(context,hard,checkpoint).run(objective,hints,limit);
}
} // namespace nia
