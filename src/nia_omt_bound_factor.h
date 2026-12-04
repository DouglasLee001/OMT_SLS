#pragma once
// Exact, formula-derived common-factor consequences. The input assertions are
// the complete proof scope: if they contain an incumbent bound or a region,
// these consequences have that same scope and must not be cached globally.
// No solver result, sample, or observed search domain is used as a premise.
#include "nia_omt_proof_handoff.h"

namespace nia {
struct OmtBoundFactorOptions {
    size_t max_nodes = 50000, max_terms = 512, max_degree = 16;
    size_t max_memo_terms = 100000, max_product_pairs = 1000000;
    size_t max_atoms = 4096, max_candidates = 1024, max_lemmas = 256;
    unsigned max_rounds = 16, max_coefficient_bits = 4096;
};
struct OmtBoundFactorStats {
    uint64_t nodes = 0, atoms = 0, unsupported = 0, rounds = 0;
    uint64_t memo_terms = 0, product_pairs = 0;
    uint64_t nonzero_facts = 0, bound_updates = 0, cancellations = 0;
    uint64_t candidates = 0, emitted = 0;
    bool truncated = false;
};
struct OmtBoundFactorResult {
    z3::expr_vector lemmas;
    OmtBoundFactorStats stats;
    explicit OmtBoundFactorResult(z3::context& context) : lemmas(context) {}
};

namespace bound_factor_detail {
using Integer = mpz_class;
using Monomial = std::vector<unsigned>;
using Polynomial = std::map<Monomial, Integer>;
struct Unsupported {};
enum class Relation { equal, different, nonnegative, positive };
struct Atom {
    z3::expr source;
    Polynomial polynomial;
    Relation relation;
    bool unconditional;
    Atom(z3::expr e, Polynomial p, Relation r, bool u)
        : source(std::move(e)), polynomial(std::move(p)), relation(r), unconditional(u) {}
};
struct Bounds {
    bool has_lower = false, has_upper = false, nonzero = false;
    Integer lower = 0, upper = 0;
};
struct Candidate {
    z3::expr expression;
    uint64_t pressure = 0;
    explicit Candidate(z3::expr e, uint64_t p) : expression(std::move(e)), pressure(p) {}
};

class Derivation {
    z3::context& context;
    const OmtProofHandoffHints& hints;
    const std::function<void()>& checkpoint;
    OmtBoundFactorOptions options;
    OmtBoundFactorStats stats;
    std::map<unsigned, z3::expr> variables;
    std::unordered_map<unsigned, Polynomial> memo;
    std::map<unsigned, Bounds> bounds;
    std::vector<Atom> atoms;
    std::vector<Candidate> candidates;
    std::set<std::string> candidate_keys, atom_keys;
    bool changed = false;

    void tick() const { if (checkpoint) checkpoint(); }
    static bool variable(const z3::expr& e) {
        return e.is_int() && e.is_const() && !e.is_numeral()
            && e.decl().decl_kind() == Z3_OP_UNINTERPRETED;
    }
    void size(const Integer& n) const {
        if (mpz_sizeinbase(n.get_mpz_t(), 2) > options.max_coefficient_bits) throw Unsupported{};
    }
    void insert(Polynomial& p, Monomial m, const Integer& coefficient) {
        if (m.size() > options.max_degree) throw Unsupported{};
        std::sort(m.begin(), m.end());
        auto& value = p[m]; value += coefficient; size(value);
        if (value == 0) p.erase(m);
        if (p.size() > options.max_terms) throw Unsupported{};
    }
    Polynomial add(Polynomial p, const Polynomial& q, int sign = 1) {
        for (const auto& term : q) { tick(); insert(p, term.first, sign * term.second); }
        return p;
    }
    Polynomial multiply(const Polynomial& a, const Polynomial& b) {
        Polynomial p;
        for (const auto& x : a) for (const auto& y : b) {
            if (++stats.product_pairs > options.max_product_pairs) {
                stats.truncated = true; throw Unsupported{};
            }
            tick(); auto m = x.first; m.insert(m.end(), y.first.begin(), y.first.end());
            insert(p, std::move(m), x.second * y.second);
        }
        return p;
    }
    Polynomial polynomial(const z3::expr& e, unsigned depth = 0) {
        tick(); if (!e.is_int() || depth > 128) throw Unsupported{};
        auto prior = memo.find(e.id()); if (prior != memo.end()) return prior->second;
        if (memo.size() >= options.max_nodes) { stats.truncated = true; throw Unsupported{}; }
        Polynomial p;
        if (e.is_numeral()) {
            Integer value(Z3_get_numeral_string(context, e), 10); size(value);
            if (value != 0) p[{}] = value;
        } else if (variable(e)) {
            variables.emplace(e.id(), e); p[{e.id()}] = 1;
        } else if (e.is_app()) {
            auto op = e.decl().decl_kind();
            if (op == Z3_OP_ADD || op == Z3_OP_SUB || op == Z3_OP_UMINUS) {
                for (unsigned i = 0; i < e.num_args(); ++i) {
                    int sign = (op == Z3_OP_UMINUS || (op == Z3_OP_SUB && (i || e.num_args() == 1))) ? -1 : 1;
                    p = add(std::move(p), polynomial(e.arg(i), depth + 1), sign);
                }
            } else if (op == Z3_OP_MUL) {
                p[{}] = 1;
                for (unsigned i = 0; i < e.num_args(); ++i) p = multiply(p, polynomial(e.arg(i), depth + 1));
            } else if (op == Z3_OP_POWER && e.num_args() == 2 && e.arg(1).is_numeral()) {
                Integer exponent(Z3_get_numeral_string(context, e.arg(1)), 10);
                if (exponent < 0 || exponent > options.max_degree) throw Unsupported{};
                auto base = polynomial(e.arg(0), depth + 1); p[{}] = 1;
                for (unsigned i = 0; i < exponent.get_ui(); ++i) p = multiply(p, base);
            } else throw Unsupported{};
        } else throw Unsupported{};
        if (p.size() > options.max_memo_terms || stats.memo_terms > options.max_memo_terms - p.size()) {
            stats.truncated = true; throw Unsupported{};
        }
        stats.memo_terms += p.size(); memo.emplace(e.id(), p); return p;
    }
    bool parse(const z3::expr& expression, Polynomial& p, Relation& relation) {
        auto e = expression; bool negated = false;
        while (e.is_not()) { negated = !negated; e = e.arg(0); }
        if (!e.is_app() || e.num_args() != 2 || !e.arg(0).is_int() || !e.arg(1).is_int()) return false;
        auto op = e.decl().decl_kind(); bool reverse = false;
        if (op == Z3_OP_EQ || op == Z3_OP_DISTINCT) {
            relation = ((op == Z3_OP_EQ) != negated) ? Relation::equal : Relation::different;
        } else if (op == Z3_OP_GE || op == Z3_OP_GT || op == Z3_OP_LE || op == Z3_OP_LT) {
            reverse = op == Z3_OP_LE || op == Z3_OP_LT;
            bool strict = op == Z3_OP_GT || op == Z3_OP_LT;
            if (negated) { reverse = !reverse; strict = !strict; }
            relation = strict ? Relation::positive : Relation::nonnegative;
        } else return false;
        p = reverse ? add(polynomial(e.arg(1)), polynomial(e.arg(0)), -1)
                    : add(polynomial(e.arg(0)), polynomial(e.arg(1)), -1);
        return true;
    }
    static Monomial intersection(const Monomial& a, const Monomial& b) {
        Monomial result;
        std::set_intersection(a.begin(), a.end(), b.begin(), b.end(), std::back_inserter(result));
        return result;
    }
    static Monomial common(const Polynomial& p) {
        if (p.empty()) return {};
        auto result = p.begin()->first;
        for (const auto& term : p) result = intersection(result, term.first);
        return result;
    }
    z3::expr expression(const Polynomial& p) {
        auto result = context.int_val(0);
        for (const auto& term : p) {
            tick(); auto monomial = context.int_val(term.second.get_str().c_str());
            for (unsigned id : term.first) monomial = monomial * variables.at(id);
            result = result + monomial;
        }
        return result.simplify();
    }
    z3::expr comparison(const Polynomial& p, Relation relation) {
        auto e = expression(p);
        switch (relation) {
        case Relation::equal: return e == 0;
        case Relation::different: return e != 0;
        case Relation::nonnegative: return e >= 0;
        case Relation::positive: return e > 0;
        }
        throw std::logic_error("invalid factor relation");
    }
    uint64_t pressure(const Polynomial& p) const {
        uint64_t score = 0; std::set<unsigned> seen;
        for (const auto& term : p) for (unsigned id : term.first) if (seen.insert(id).second) {
            auto at = hints.variable_pressure.find(variables.at(id).decl().name().str());
            if (at != hints.variable_pressure.end()) {
                score = at->second > UINT64_MAX - score ? UINT64_MAX : score + at->second;
            }
        }
        return score;
    }
    void publish(z3::expr lemma, uint64_t score = 0) {
        tick(); lemma = lemma.simplify(); if (lemma.is_true()) return;
        auto key = lemma.to_string(); if (!candidate_keys.insert(key).second) return;
        if (candidates.size() >= options.max_candidates) { stats.truncated = true; return; }
        candidates.emplace_back(std::move(lemma), score);
    }
    bool tighten(unsigned id, const Integer& value, bool lower) {
        auto& b = bounds[id];
        if (lower ? b.has_lower && b.lower >= value : b.has_upper && b.upper <= value) return false;
        if (lower) { b.has_lower = true; b.lower = value; }
        else { b.has_upper = true; b.upper = value; }
        ++stats.bound_updates; changed = true; return true;
    }
    void nonzero(unsigned id, const z3::expr& premise, bool unconditional, uint64_t score) {
        auto result = variables.at(id) != 0;
        if (!unconditional) { publish(z3::implies(premise, result), score); return; }
        auto& b = bounds[id];
        if (!b.nonzero) {
            b.nonzero = true; changed = true; ++stats.nonzero_facts; publish(result, score);
        }
    }
    void close_signs() {
        for (auto& item : bounds) {
            tick(); auto& b = item.second; if (!b.nonzero) continue;
            if (b.has_lower && b.lower == 0 && tighten(item.first, 1, true)) publish(variables.at(item.first) >= 1);
            if (b.has_upper && b.upper == 0 && tighten(item.first, -1, false)) publish(variables.at(item.first) <= -1);
        }
    }
    void infer_bounds(const Atom& atom) {
        if (!atom.unconditional) return;
        Integer constant = 0, coefficient = 0; unsigned id = 0;
        for (const auto& term : atom.polynomial) {
            if (term.first.empty()) constant = term.second;
            else if (term.first.size() == 1 && !id) { id = term.first[0]; coefficient = term.second; }
            else return;
        }
        if (!id || coefficient == 0) return;
        Integer numerator = -constant, value;
        if (atom.relation == Relation::equal) {
            if (!mpz_divisible_p(numerator.get_mpz_t(), coefficient.get_mpz_t())) { publish(context.bool_val(false)); return; }
            value = numerator / coefficient; tighten(id, value, true); tighten(id, value, false);
        } else if (atom.relation == Relation::different) {
            if (constant == 0) nonzero(id, atom.source, true, pressure(atom.polynomial));
        } else {
            if (atom.relation == Relation::positive) ++numerator;
            try { size(numerator); } catch (const Unsupported&) { stats.truncated = true; return; }
            if (coefficient > 0) {
                mpz_cdiv_q(value.get_mpz_t(), numerator.get_mpz_t(), coefficient.get_mpz_t());
                tighten(id, value, true);
            } else {
                mpz_fdiv_q(value.get_mpz_t(), numerator.get_mpz_t(), coefficient.get_mpz_t());
                tighten(id, value, false);
            }
        }
    }
    int sign(unsigned id) const {
        auto at = bounds.find(id); if (at == bounds.end()) return 0;
        if (at->second.has_lower && at->second.lower >= 1) return 1;
        if (at->second.has_upper && at->second.upper <= -1) return -1;
        return 0;
    }
    bool is_nonzero(unsigned id) const {
        auto at = bounds.find(id);
        return at != bounds.end() && (at->second.nonzero || sign(id));
    }
    std::string atom_key(const Polynomial& p, Relation relation) const {
        std::string key = std::to_string(static_cast<unsigned>(relation));
        for (const auto& term : p) {
            key += ":" + term.second.get_str() + "*";
            for (auto id : term.first) key += std::to_string(id) + ",";
        }
        return key;
    }
    void cancel(const Atom& atom) {
        auto factors = common(atom.polynomial); if (factors.empty()) return;
        Monomial divisor; int multiplier_sign = 1;
        for (size_t i = 0; i < factors.size();) {
            const auto id = factors[i]; size_t end = i + 1;
            while (end < factors.size() && factors[end] == id) ++end;
            size_t count = end - i; int s = sign(id);
            if (atom.relation == Relation::equal || atom.relation == Relation::different) {
                if (!is_nonzero(id)) count = 0;
            } else if (!s) {
                count = is_nonzero(id) ? count - count % 2 : 0;
            }
            for (size_t k = 0; k < count; ++k) divisor.push_back(id);
            if (s < 0 && count % 2) multiplier_sign = -multiplier_sign;
            i = end;
        }
        if (divisor.empty()) return;
        Polynomial reduced;
        Integer gcd = 0;
        for (const auto& term : atom.polynomial) {
            tick(); Monomial m;
            std::set_difference(term.first.begin(), term.first.end(), divisor.begin(), divisor.end(), std::back_inserter(m));
            reduced[m] = term.second * multiplier_sign;
            mpz_gcd(gcd.get_mpz_t(), gcd.get_mpz_t(), term.second.get_mpz_t());
        }
        if (gcd > 1) for (auto& term : reduced) term.second /= gcd;
        auto lemma = comparison(reduced, atom.relation);
        publish(atom.unconditional ? lemma : z3::implies(atom.source, lemma), pressure(atom.polynomial));
        ++stats.cancellations;
        // Only a consequence of an unconditional assertion may supply another
        // global premise. A branch's guard is never silently removed.
        if (atom.unconditional && atom_keys.insert(atom_key(reduced, atom.relation)).second) {
            if (atoms.size() < options.max_atoms) {
                atoms.emplace_back(lemma, std::move(reduced), atom.relation, true); changed = true;
            } else stats.truncated = true;
        }
    }
    void zero_clause(const z3::expr& clause, bool unconditional) {
        // Only the exact forms OR(P_i != 0) and NOT(AND(P_i = 0))
        // are accepted. Other Boolean structure is preserved, not guessed.
        bool negated_conjunction = clause.is_not() && clause.arg(0).is_and();
        if (!negated_conjunction && !clause.is_or()) return;
        std::vector<z3::expr> pending{negated_conjunction ? clause.arg(0) : clause};
        bool have = false; Monomial factors; Polynomial all;
        while (!pending.empty()) {
            tick(); auto e = pending.back(); pending.pop_back();
            if (negated_conjunction ? e.is_and() : e.is_or()) {
                for (auto a : e.args()) pending.push_back(a);
                continue;
            }
            Polynomial p; Relation relation;
            if (!parse(e, p, relation) || relation != (negated_conjunction ? Relation::equal : Relation::different)) return;
            if (p.empty()) continue;
            auto m = common(p); factors = have ? intersection(factors, m) : m; have = true;
            if (factors.empty()) return;
            for (const auto& term : p) for (unsigned id : term.first) all[Monomial{id}] = 1;
        }
        if (have) for (unsigned id : std::set<unsigned>(factors.begin(), factors.end()))
            nonzero(id, clause, unconditional, pressure(all));
    }
public:
    Derivation(z3::context& c, const OmtProofHandoffHints& h,
               const std::function<void()>& check, OmtBoundFactorOptions o)
        : context(c), hints(h), checkpoint(check), options(o) {}
    OmtBoundFactorResult run(const z3::expr_vector& hard) {
        if (&hard.ctx() != &context) throw std::invalid_argument("factor proof context mismatch");
        OmtBoundFactorResult result(context);
        if (!options.max_lemmas || !options.max_candidates || !options.max_atoms) return result;
        std::set<unsigned> unconditional, seen;
        std::vector<z3::expr> pending;
        for (auto e : hard) {
            if (!e.is_bool()) throw std::invalid_argument("factor proof assertions must be Boolean");
            pending.push_back(e);
        }
        while (!pending.empty()) {
            tick(); auto e = pending.back(); pending.pop_back();
            if (!unconditional.insert(e.id()).second) continue;
            if (unconditional.size() >= options.max_nodes) { stats.truncated = true; break; }
            if (e.is_and()) for (auto a : e.args()) pending.push_back(a);
        }
        for (auto e : hard) pending.push_back(e);
        while (!pending.empty()) {
            tick(); auto e = pending.back(); pending.pop_back(); if (!seen.insert(e.id()).second) continue;
            if (++stats.nodes > options.max_nodes) { stats.truncated = true; break; }
            try {
                const bool u = unconditional.count(e.id()) != 0;
                zero_clause(e, u);
                Polynomial p; Relation relation;
                if (parse(e, p, relation)) {
                    if (atoms.size() < options.max_atoms) {
                        // Conditional and unconditional occurrences have
                        // different proof roles, so retain both when needed.
                        auto key = atom_key(p, relation) + (u ? ":u" : ":g") + e.to_string();
                        if (atom_keys.insert(key).second) atoms.emplace_back(e, std::move(p), relation, u);
                    } else stats.truncated = true;
                }
            } catch (const Unsupported&) { ++stats.unsupported; }
            if (e.is_app()) for (auto a : e.args()) pending.push_back(a);
        }
        stats.atoms = atoms.size();
        changed = true;
        for (unsigned round = 0; changed && round < options.max_rounds; ++round) {
            changed = false; ++stats.rounds;
            const size_t count = atoms.size();
            for (size_t i = 0; i < count; ++i) {
                tick(); const Atom atom = atoms[i]; // cancellation can grow atoms
                infer_bounds(atom);
                if (atom.relation == Relation::different || atom.relation == Relation::positive) {
                    auto m = common(atom.polynomial);
                    for (unsigned id : std::set<unsigned>(m.begin(), m.end()))
                        nonzero(id, atom.source, atom.unconditional, pressure(atom.polynomial));
                }
            }
            close_signs();
            for (size_t i = 0; i < count; ++i) { tick(); const Atom atom = atoms[i]; cancel(atom); }
        }
        if (changed) stats.truncated = true;
        std::stable_sort(candidates.begin(), candidates.end(), [](const Candidate& a, const Candidate& b) {
            return a.pressure > b.pressure;
        });
        for (const auto& candidate : candidates) {
            tick(); if (result.lemmas.size() >= options.max_lemmas) { stats.truncated = true; break; }
            result.lemmas.push_back(candidate.expression);
        }
        stats.candidates = candidates.size(); stats.emitted = result.lemmas.size(); result.stats = stats;
        return result;
    }
};
} // namespace bound_factor_detail

inline OmtBoundFactorResult derive_omt_factor_consequences(z3::context& context,
    const z3::expr_vector& hard, const OmtProofHandoffHints& hints = {},
    const std::function<void()>& checkpoint = {}, OmtBoundFactorOptions options = {}) {
    return bound_factor_detail::Derivation(context, hints, checkpoint, options).run(hard);
}
} // namespace nia
