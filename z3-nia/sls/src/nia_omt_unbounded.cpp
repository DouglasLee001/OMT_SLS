#include "nia_omt_unbounded.h"
#include "nia_ls.h"
#include "nia_omt_input.h"
#include "nia_omt_feasibility.h"
#include "nia_omt_step_domains.h"
#include <gmpxx.h>
#include "nia_omt_direction_sls.h"
#include <algorithm>
#include <deque>
#include <chrono>
#include <cmath>
#include <climits>
#include <limits>
#include <map>
#include <optional>
#include <set>
#include <sstream>
#include <stdexcept>
#include <tuple>
#include <utility>

namespace nia {
namespace {
using Integer = mpz_class;
using Factors = std::vector<std::pair<size_t, unsigned long>>;
using Polynomial = std::map<Factors, Integer>;
using Clock = std::chrono::steady_clock;
struct Expired {};
struct Unsupported {};
struct Budget {
    Clock::time_point start = Clock::now();
    double seconds;
    explicit Budget(double value) : seconds(value) {}
    double remaining() const {
        return seconds - std::chrono::duration<double>(Clock::now() - start).count();
    }
    void check() const { if (!(remaining() > 0)) throw Expired{}; }
};
struct TrajectoryWork {
    const Budget& budget;
    size_t remaining = 1000000;

    void use(size_t count = 1) {
        budget.check();
        if (count > remaining) throw Unsupported{};
        remaining -= count;
    }
};
Integer integer(__int128_t value) { return Integer(format_omt_integer(value)); }
void accumulate(Polynomial& p, const Factors& factors, const Integer& value) {
    if (value == 0) return;
    auto inserted = p.emplace(factors, value);
    if (!inserted.second) {
        inserted.first->second += value;
        if (inserted.first->second == 0) p.erase(inserted.first);
    }
}
Polynomial polynomial(const ls_solver& s, __int128_t key,
                      const std::vector<coff_term>& terms, const Budget& budget,
                      TrajectoryWork* work = nullptr) {
    Polynomial p;
    accumulate(p, {}, integer(key));
    for (const auto& ct : terms) {
        if (work) work->use();
        else budget.check();
        if (ct.coff == 0) continue;
        if (ct.term_idx < 0 || size_t(ct.term_idx) >= s._terms.size()) throw Unsupported{};
        std::map<size_t, unsigned long> powers;
        for (auto f : s._terms[ct.term_idx].var_epxs) {
            if (work) work->use();
            if (f.var_index < 0 || size_t(f.var_index) >= s._num_vars ||
                !s._vars[f.var_index].is_nia || f.exponent <= 0) throw Unsupported{};
            auto& exponent = powers[size_t(f.var_index)];
            if (exponent > ULONG_MAX - unsigned(f.exponent)) throw Unsupported{};
            exponent += unsigned(f.exponent);
        }
        Factors factors(powers.begin(), powers.end());
        accumulate(p, factors, integer(ct.coff));
    }
    return p;
}
Integer power(const Integer& base, unsigned long exponent, const Budget& budget) {
    budget.check();
    if (base == 0) return exponent ? Integer(0) : Integer(1);
    if (base == 1) return Integer(1);
    if (base == -1) return Integer(exponent % 2 ? -1 : 1);
    // Decline pathological input powers before asking GMP for an enormous
    // allocation. This is only a conservative proof resource limit.
    const size_t bits = mpz_sizeinbase(base.get_mpz_t(), 2);
    if (exponent > 8UL * 1024 * 1024 / bits) throw Unsupported{};
    Integer result;
    mpz_pow_ui(result.get_mpz_t(), base.get_mpz_t(), exponent);
    budget.check();
    return result;
}
Polynomial substitute(const Polynomial& p, const std::vector<bool>& fixed,
                      const std::vector<Integer>& base, const Budget& budget) {
    Polynomial result;
    for (const auto& item : p) {
        budget.check();
        bool zero = false;
        for (auto f : item.first) if (fixed[f.first] && base[f.first] == 0) zero = true;
        if (zero) continue; // A zero factor eliminates even very high powers.
        Integer coefficient = item.second;
        Factors free;
        for (auto f : item.first) {
            if (fixed[f.first]) {
                auto factor = power(base[f.first], f.second, budget);
                const size_t bits = mpz_sizeinbase(coefficient.get_mpz_t(), 2);
                const size_t factor_bits = mpz_sizeinbase(factor.get_mpz_t(), 2);
                if (bits > 8UL * 1024 * 1024 || factor_bits > 8UL * 1024 * 1024 - bits)
                    throw Unsupported{};
                coefficient *= factor;
                budget.check();
            } else free.push_back(f);
        }
        accumulate(result, free, coefficient);
    }
    return result;
}
bool nonlinear(const Factors& factors) {
    return factors.size() > 1 || (!factors.empty() && factors.front().second > 1);
}
bool linear(const Polynomial& p) {
    for (const auto& item : p) if (nonlinear(item.first)) return false;
    return true;
}
Integer evaluate(const Polynomial& p, const std::vector<Integer>& base, const Budget& budget) {
    std::vector<bool> fixed(base.size(), true);
    auto value = substitute(p, fixed, base, budget);
    if (value.empty()) return Integer(0);
    if (value.size() != 1 || !value.begin()->first.empty()) throw Unsupported{};
    return value.begin()->second;
}
size_t literal_index(const ls_solver& s, int signed_id) {
    if (signed_id == 0 || signed_id == INT_MIN) throw Unsupported{};
    size_t id = size_t(signed_id < 0 ? -signed_id : signed_id);
    if (id >= s._lits.size() || id > s._num_lits) throw Unsupported{};
    return id;
}
size_t boolean_index(const ls_solver& s, const lit& p) {
    if (p.delta < 0 || __uint128_t(p.delta) >= s._num_vars) throw Unsupported{};
    size_t v = size_t(p.delta);
    if (s._vars[v].is_nia) throw Unsupported{};
    return v;
}
bool truth(const ls_solver& s, int signed_id, const std::vector<Integer>& base,
           const Budget& budget, Integer* value = nullptr) {
    const auto& p = s._lits[literal_index(s, signed_id)];
    bool positive;
    if (!p.is_nia_lit) positive = base[boolean_index(s, p)] == 1;
    else {
        Integer q = evaluate(polynomial(s, p.key, p.coff_terms, budget), base, budget);
        if (value) *value = q;
        positive = p.is_equal ? q == 0 : q <= 0;
    }
    return positive == (signed_id > 0);
}
unsigned long long complexity(const ls_solver& s, int signed_id, const Budget& budget) {
    const auto& p = s._lits[literal_index(s, signed_id)];
    if (!p.is_nia_lit) return 0;
    auto poly = polynomial(s, p.key, p.coff_terms, budget);
    unsigned long long cost = 1;
    for (auto& item : poly) {
        if (nonlinear(item.first)) cost += 1000000;
        cost += item.first.size();
    }
    return cost;
}
std::vector<int> select_literals(const ls_solver& s, const std::vector<Integer>& base,
                                 const Budget& budget) {
    std::set<int> selected;
    for (const auto& clause : s._clauses) {
        budget.check();
        int best = 0;
        unsigned long long cost = ULLONG_MAX;
        for (int id : clause.literals) {
            if (!truth(s, id, base, budget)) continue;
            auto score = complexity(s, id, budget);
            if (!best || score < cost) { best = id; cost = score; }
        }
        if (!best) throw Unsupported{};
        selected.insert(best);
    }
    return {selected.begin(), selected.end()};
}
std::vector<bool> choose_fixed(const std::vector<Polynomial>& polynomials,
                              const std::vector<Integer>& base,
                              const std::set<size_t>& objective_variables,
                              unsigned variant, const Budget& budget,
                              const std::vector<double>* keep_free = nullptr) {
    std::vector<bool> fixed(base.size(), false);
    for (;;) {
        budget.check();
        Factors conflict;
        for (const auto& p : polynomials) {
            auto residual = substitute(p, fixed, base, budget);
            for (const auto& item : residual) if (nonlinear(item.first)) { conflict = item.first; break; }
            if (!conflict.empty()) break;
        }
        if (conflict.empty()) return fixed;
        auto rank = [&](size_t v) {
            const bool objective = objective_variables.count(v) != 0;
            // Alternate anchors without consuming the caller's RNG. Early
            // variants protect objective variables; later ones reverse it.
            unsigned priority = variant < 4 ? unsigned(objective) : unsigned(!objective);
            unsigned zero = (variant % 2 == 0) ? unsigned(base[v] != 0) : unsigned(base[v] == 0);
            size_t order = (variant % 4 < 2) ? v : base.size() - 1 - v;
            if (variant % 2) order = base.size() - 1 - order;
            return std::make_tuple(priority, zero, order);
        };
        size_t pick = conflict.front().first;
        for (auto f : conflict) {
            if (keep_free) {
                // Activity and previous failed direction rows are soft costs
                // of freezing a coordinate, never facts about feasibility.
                const double a = (*keep_free)[f.first], b = (*keep_free)[pick];
                if (a < b || (a == b && rank(f.first) < rank(pick))) pick = f.first;
            } else if (rank(f.first) < rank(pick)) pick = f.first;
        }
        fixed[pick] = true;
    }
}
Integer slope(const Polynomial& p, const std::vector<Integer>& direction) {
    Integer result = 0;
    for (const auto& item : p) {
        if (nonlinear(item.first)) throw Unsupported{};
        if (!item.first.empty()) result += item.second * direction[item.first.front().first];
    }
    return result;
}
bool invariant(const lit& p, int signed_id, const Integer& value, const Integer& derivative) {
    if (p.is_equal && signed_id > 0) return value == 0 && derivative == 0;
    if (!p.is_equal && signed_id > 0) return value <= 0 && derivative <= 0;
    if (!p.is_equal) return value >= 1 && derivative >= 0;
    // Negated equality retains the sign branch true at this base.
    return value >= 1 ? derivative >= 0 : value <= -1 && derivative <= 0;
}
// This verifier rereads the original CNF and polynomials. It never consumes a
// Z3 expression, a model assertion, or the rows used to construct the query.
bool verify(const ls_solver& s, const std::vector<Integer>& base,
            const std::vector<Integer>& direction, const std::vector<bool>& fixed,
            const std::vector<int>& selected, Integer& objective_slope,
            const Budget& budget) {
    if (direction.size() != s._num_vars || base.size() != s._num_vars) return false;
    for (size_t v = 0; v < base.size(); ++v) {
        budget.check();
        if (fixed[v] && direction[v] != 0) return false;
        if (!s._vars[v].is_nia && ((base[v] != 1 && base[v] != -1) || direction[v] != 0)) return false;
    }
    std::set<int> chosen(selected.begin(), selected.end()), occurs;
    for (const auto& clause : s._clauses) {
        bool satisfied = false, covered = false;
        for (int id : clause.literals) {
            bool holds = truth(s, id, base, budget);
            satisfied |= holds;
            covered |= holds && chosen.count(id);
            occurs.insert(id);
        }
        if (!satisfied || !covered) return false;
    }
    for (int id : selected) {
        budget.check();
        if (!occurs.count(id) || !truth(s, id, base, budget)) return false;
        const auto& p = s._lits[literal_index(s, id)];
        if (!p.is_nia_lit) {
            if (direction[boolean_index(s, p)] != 0) return false;
            continue;
        }
        auto original = polynomial(s, p.key, p.coff_terms, budget);
        auto residual = substitute(original, fixed, base, budget);
        if (!linear(residual) || !invariant(p, id, evaluate(original, base, budget), slope(residual, direction))) return false;
    }
    auto objective = polynomial(s, s.omt_objective_constant, s.omt_objective_terms, budget);
    auto residual = substitute(objective, fixed, base, budget);
    if (!linear(residual)) return false;
    objective_slope = slope(residual, direction);
    return s.omt_direction == "max" ? objective_slope >= 1 : objective_slope <= -1;
}

struct AxisPolynomial {
    Polynomial slope;
    Polynomial intercept;
};

AxisPolynomial along_axis(Polynomial input, size_t axis, int sign, TrajectoryWork& work) {
    AxisPolynomial result;
    for (const auto& [factors, coefficient] : input) {
        work.use(factors.size() + 1);
        const auto entry = std::find_if(factors.begin(), factors.end(),
                                        [&](auto factor) { return factor.first == axis; });
        if (entry == factors.end()) {
            accumulate(result.intercept, factors, coefficient);
        } else {
            if (entry->second != 1) throw Unsupported{};
            Factors remaining = factors;
            remaining.erase(remaining.begin() + (entry - factors.begin()));
            accumulate(result.slope, remaining, sign * coefficient);
        }
    }
    return result;
}

class AxisProjection {
    const ls_solver& native;
    const size_t axis;
    const int sign;
    TrajectoryWork& work;
    size_t variables;
    std::vector<std::string> atoms;
    std::vector<std::vector<int>> clauses;
    std::map<std::string, int> atom_ids;
    std::map<int, int> witnesses;
    std::map<size_t, AxisPolynomial> arithmetic;

    int atom(std::string text) {
        work.use();
        if (auto found = atom_ids.find(text); found != atom_ids.end()) return found->second;
        const int id = int(atoms.size() + 1);
        atom_ids.emplace(text, id);
        atoms.push_back(std::move(text));
        return id;
    }

    int comparison(const Polynomial& polynomial, bool equality, int sign = 1) {
        const auto constant = polynomial.find({});
        const size_t terms = polynomial.size() - (constant != polynomial.end());
        std::ostringstream text;
        text << (equality ? 'E' : 'L') << ' '
             << (constant == polynomial.end() ? Integer(0) : Integer(sign * constant->second))
             << ' ' << terms;
        for (const auto& [factors, coefficient] : polynomial) {
            if (factors.empty()) continue;
            work.use(factors.size() + 1);
            text << ' ' << sign * coefficient << ' ' << factors.size();
            for (const auto& [variable, exponent] : factors) text << ' ' << variable << ' ' << exponent;
        }
        return atom(text.str());
    }

    int witness(int id) {
        if (auto found = witnesses.find(id); found != witnesses.end()) return found->second;
        const size_t index = literal_index(native, id);
        const auto& lit = native._lits[index];
        int result;
        if (!lit.is_nia_lit) {
            const int boolean = atom("B " + std::to_string(boolean_index(native, lit)));
            result = id > 0 ? boolean : -boolean;
        } else {
            auto found = arithmetic.find(index);
            if (found == arithmetic.end()) {
                auto original = polynomial(native, lit.key, lit.coff_terms, work.budget, &work);
                found = arithmetic.emplace(index, along_axis(std::move(original), axis, sign, work)).first;
            }
            const auto& [a, b] = found->second;
            const int at_zero = comparison(b, lit.is_equal);
            if (a.empty()) result = id > 0 ? at_zero : -at_zero;
            else {
                // Only an activated witness must hold at the tail. The
                // original disjunction chooses which witness to activate.
                result = atom("B " + std::to_string(variables++));
                const int nonpositive = comparison(a, lit.is_equal);
                if (lit.is_equal) {
                    if (id > 0) {
                        clauses.push_back({-result, nonpositive});
                        clauses.push_back({-result, at_zero});
                    } else clauses.push_back({-result, -nonpositive, -at_zero});
                } else {
                    const int nonnegative = comparison(a, false, -1);
                    if (id > 0) {
                        clauses.push_back({-result, nonpositive});
                        clauses.push_back({-result, -nonnegative, at_zero});
                    } else {
                        clauses.push_back({-result, nonnegative});
                        clauses.push_back({-result, -nonpositive, -at_zero});
                    }
                }
            }
        }
        witnesses.emplace(id, result);
        return result;
    }

public:
    AxisProjection(const ls_solver& solver, size_t coordinate, int direction, TrajectoryWork& allowance)
        : native(solver), axis(coordinate), sign(direction), work(allowance), variables(solver._num_vars) {}

    std::string build() {
        for (const auto& clause : native._clauses) {
            work.use(clause.literals.size() + 1);
            std::vector<int> image;
            for (int lit : clause.literals) image.push_back(witness(lit));
            clauses.push_back(std::move(image));
        }
        std::ostringstream output;
        output << "NIA_LS_OMT 1\nSTATUS ready\nSOURCE -\nORIGINAL_OBJECTIVE 30\nDIRECTION min\nVARIABLES "
               << variables << '\n';
        constexpr char hex[] = "0123456789abcdef";
        for (size_t v = 0; v < variables; ++v) {
            work.use();
            const bool is_integer = v < native._num_vars && native._vars[v].is_nia;
            output << v << ' ' << (is_integer ? 'I' : 'B') << ' ';
            for (unsigned char letter : "v" + std::to_string(v)) output << hex[letter >> 4] << hex[letter & 15];
            output << '\n';
        }
        output << "LITERALS " << atoms.size() << '\n';
        for (size_t i = 0; i < atoms.size(); ++i) {
            work.use();
            output << i + 1 << ' ' << atoms[i] << '\n';
        }
        output << "CLAUSES " << clauses.size() << '\n';
        for (const auto& clause : clauses) {
            work.use(clause.size() + 1);
            output << clause.size();
            for (int id : clause) output << ' ' << id;
            output << '\n';
        }
        output << "OBJECTIVE 0 0\nEND\n";
        return output.str();
    }

    std::optional<Integer> tail_start(int id, const std::vector<Integer>& stationary) const {
        const size_t index = literal_index(native, id);
        const auto& lit = native._lits[index];
        if (!lit.is_nia_lit)
            return truth(native, id, stationary, work.budget) ? std::optional<Integer>(0) : std::nullopt;
        const auto& [a, b] = arithmetic.at(index);
        const Integer slope = evaluate(a, stationary, work.budget);
        const Integer origin = evaluate(b, stationary, work.budget);
        if (invariant(lit, id, origin, slope)) return Integer(0);
        using direction_sls::detail::ceil_div;
        if (lit.is_equal && id < 0 && slope != 0) {
            const Integer numerator = slope > 0 ? Integer(1 - origin) : Integer(origin + 1);
            return std::max(Integer(0), ceil_div(numerator, abs(slope)));
        }
        if (!lit.is_equal) {
            if (id > 0 && slope < 0) return std::max(Integer(0), ceil_div(origin,-slope));
            if (id < 0 && slope > 0) return std::max(Integer(0), ceil_div(1-origin,slope));
        }
        return std::nullopt;
    }
};
direction_sls::Row direction_row(const Polynomial& row, bool equality,
                                      bool negate, Integer rhs = 0) {
    direction_sls::Row result;
    result.equality = equality;
    result.rhs = std::move(rhs);
    for (const auto& item : row) {
        if (nonlinear(item.first)) throw Unsupported{};
        if (!item.first.empty()) {
            const Integer coefficient = negate ? Integer(-item.second) : item.second;
            result.terms.emplace_back(item.first.front().first, coefficient);
        }
    }
    return result;
}
std::vector<size_t> variables_in(const Polynomial& polynomial) {
    std::set<size_t> variables;
    for (const auto& item : polynomial)
        for (auto factor : item.first) variables.insert(factor.first);
    return {variables.begin(), variables.end()};
}
std::vector<double> search_preferences(const ls_solver& s,
                                       const OmtUnboundedSearchHints* hints,
                                       const Budget& budget) {
    std::vector<double> result(s._num_vars, 0.0);
    if (!hints) return result;
    auto activity = [](const std::vector<uint64_t>& counts, size_t v) {
        return v < counts.size() ? std::log1p(double(counts[v])) : 0.0;
    };
    for (size_t v = 0; v < result.size(); ++v) {
        budget.check();
        result[v] = 4 * activity(hints->improvement_activity, v)
                    + activity(hints->move_activity, v);
    }
    for (size_t c = 0; c < s._clauses.size() && c < hints->clause_pressure.size(); ++c) {
        budget.check();
        if (!hints->clause_pressure[c]) continue;
        std::set<size_t> variables;
        for (int id : s._clauses[c].literals) {
            const auto& literal = s._lits[literal_index(s, id)];
            if (!literal.is_nia_lit) continue;
            for (const auto& term : literal.coff_terms)
                for (auto factor : s._terms[term.term_idx].var_epxs)
                    variables.insert(size_t(factor.var_index));
        }
        const double pressure = std::log1p(double(hints->clause_pressure[c]));
        for (size_t v : variables) result[v] += pressure;
    }
    return result;
}
std::string certificate(const ls_solver& s, const std::vector<Integer>& base,
                        const std::vector<Integer>& direction, const std::vector<bool>& fixed,
                        const std::vector<int>& selected, const Integer& objective_slope, const Budget& budget) {
    std::ostringstream out;
    out << "{\"kind\":\"lia_ray\",\"version\":1,\"base\":[";
    for (size_t v = 0; v < base.size(); ++v) { budget.check(); if (v) out << ','; out << '"' << base[v] << '"'; }
    out << "],\"direction\":[";
    for (size_t v = 0; v < direction.size(); ++v) { budget.check(); if (v) out << ','; out << '"' << direction[v] << '"'; }
    out << "],\"fixed\":[";
    bool comma = false;
    for (size_t v = 0; v < fixed.size(); ++v) if (fixed[v] && s._vars[v].is_nia) {
        budget.check();
        if (comma) out << ',';
        comma = true;
        out << v;
    }
    out << "],\"literals\":[";
    for (size_t i = 0; i < selected.size(); ++i) { budget.check(); if (i) out << ','; out << selected[i]; }
    out << "],\"objective_slope\":\"" << objective_slope << "\"}";
    return out.str();
}

void certify_affine_direction(OmtUnboundedResult& result, const ls_solver& s,
                              const std::vector<Integer>& base, const std::vector<Integer>& direction,
                              const std::vector<bool>& fixed, const Budget& budget) {
    const auto objective = polynomial(s, s.omt_objective_constant, s.omt_objective_terms, budget);
    const auto residual_objective = substitute(objective, fixed, base, budget);
    if (!linear(residual_objective)) return;
    Integer objective_slope = slope(residual_objective, direction);
    if (s.omt_direction == "max" ? objective_slope <= 0 : objective_slope >= 0) return;

    std::map<int, bool> stable;
    std::set<int> chosen;
    for (const auto& clause : s._clauses) {
        budget.check();
        bool covered = false;
        for (int id : clause.literals) {
            budget.check();
            auto [entry, fresh] = stable.try_emplace(id, false);
            if (fresh) {
                const auto& atom = s._lits[literal_index(s, id)];
                if (!atom.is_nia_lit) {
                    entry->second = truth(s, id, base, budget);
                } else {
                    const auto original = polynomial(s, atom.key, atom.coff_terms, budget);
                    const auto residual = substitute(original, fixed, base, budget);
                    entry->second = linear(residual)
                        && invariant(atom, id, evaluate(residual, base, budget), slope(residual, direction));
                }
            }
            if (entry->second) {
                chosen.insert(id);
                covered = true;
                break;
            }
        }
        if (!covered) return;
    }
    const std::vector<int> selected(chosen.begin(), chosen.end());
    if (!verify(s, base, direction, fixed, selected, objective_slope, budget)) return;
    auto json = certificate(s, base, direction, fixed, selected, objective_slope, budget);
    budget.check();
    result.certificate_json = std::move(json);
    result.status = "proved";
    result.proved = true;
}

// The clause witnesses impose closed ranges on the mixing weight. The
// strict improvement condition is applied when choosing a point afterward.
struct WeightInterval {
    std::optional<mpq_class> lower, upper;
};
using WeightDomain = std::vector<WeightInterval>;

WeightDomain intersect_weights(const WeightDomain& left, const WeightDomain& right, const Budget& budget) {
    WeightDomain overlaps;
    for (const auto& a : left) {
        for (const auto& b : right) {
            budget.check();
            auto interval = a;
            if (b.lower && (!interval.lower || *b.lower > *interval.lower)) interval.lower = b.lower;
            if (b.upper && (!interval.upper || *b.upper < *interval.upper)) interval.upper = b.upper;
            if (!interval.lower || !interval.upper || *interval.lower <= *interval.upper)
                overlaps.push_back(std::move(interval));
        }
    }
    std::sort(overlaps.begin(), overlaps.end(), [&](const WeightInterval& a, const WeightInterval& b) {
        budget.check();
        return b.lower && (!a.lower || *a.lower < *b.lower);
    });
    WeightDomain merged;
    for (auto& interval : overlaps) {
        budget.check();
        if (merged.empty() || (merged.back().upper && interval.lower && *merged.back().upper < *interval.lower)) {
            merged.push_back(std::move(interval));
        } else if (!interval.upper || (merged.back().upper && *interval.upper > *merged.back().upper)) {
            merged.back().upper = std::move(interval.upper);
        }
    }
    return merged;
}

WeightDomain literal_weights(const ls_solver& s, int id, const std::vector<Integer>& base,
                             const std::vector<Integer>& first, const std::vector<Integer>& second,
                             const std::vector<bool>& fixed, bool& nonlinear_seen, const Budget& budget) {
    const auto& atom = s._lits[literal_index(s, id)];
    if (!atom.is_nia_lit) return truth(s, id, base, budget) ? WeightDomain{WeightInterval{}} : WeightDomain{};
    const auto residual = substitute(polynomial(s, atom.key, atom.coff_terms, budget), fixed, base, budget);
    if (!linear(residual)) {
        nonlinear_seen = true;
        return {};
    }
    const Integer value = evaluate(residual, base, budget);
    if ((atom.is_equal ? value == 0 : value <= 0) != (id > 0)) return {};
    Integer intercept = slope(residual, first), scale = slope(residual, second);
    const bool equality = atom.is_equal && id > 0;
    if (id < 0 && (!atom.is_equal || value > 0)) { intercept = -intercept; scale = -scale; }
    if (scale == 0)
        return (equality ? intercept == 0 : intercept <= 0) ? WeightDomain{WeightInterval{}} : WeightDomain{};
    mpq_class boundary(-intercept, scale);
    boundary.canonicalize();
    if (equality) return {{boundary, boundary}};
    if (scale > 0) return {{std::nullopt, boundary}};
    return {{boundary, std::nullopt}};
}

std::optional<mpq_class> improving_weight(const WeightDomain& domain, const Integer& intercept,
                                         const Integer& scale, const Budget& budget) {
    if (scale == 0 && intercept <= 0) return std::nullopt;
    mpq_class beyond_root;
    if (scale != 0) {
        beyond_root = mpq_class(-intercept, scale);
        beyond_root.canonicalize();
        beyond_root += (scale > 0 ? 1 : -1);
    }
    for (const auto& interval : domain) {
        budget.check();
        mpq_class value = scale == 0 ? interval.lower.value_or(interval.upper.value_or(0)) : beyond_root;
        if (scale > 0 && interval.upper) value = *interval.upper;
        if (scale < 0 && interval.lower) value = *interval.lower;
        if (interval.lower && value < *interval.lower) value = *interval.lower;
        if (interval.upper && value > *interval.upper) value = *interval.upper;
        if (intercept + scale * value > 0) return value;
    }
    return std::nullopt;
}

// Coefficients are ordered from constant to leading. The zero polynomial is
// empty, including when used for a coordinate that stays at zero.
using TimePolynomial = std::vector<Integer>;
constexpr size_t max_trajectory_degree = 32;
constexpr size_t max_trajectory_coefficient_bits = 4096;

void check_trajectory_coefficient(const Integer& value) {
    if (mpz_sizeinbase(value.get_mpz_t(), 2) > max_trajectory_coefficient_bits) throw Unsupported{};
}

const Integer& at_zero(const TimePolynomial& value) {
    static const Integer zero;
    return value.empty() ? zero : value.front();
}

TimePolynomial multiply(const TimePolynomial& a, const TimePolynomial& b, TrajectoryWork& work) {
    if (a.empty() || b.empty()) return {};
    const size_t degree = a.size() + b.size() - 2;
    if (degree > max_trajectory_degree) throw Unsupported{};
    work.use(a.size() * b.size());
    TimePolynomial result(degree + 1);
    for (size_t i = 0; i < a.size(); ++i) {
        for (size_t j = 0; j < b.size(); ++j) {
            mpz_addmul(result[i + j].get_mpz_t(), a[i].get_mpz_t(), b[j].get_mpz_t());
            check_trajectory_coefficient(result[i + j]);
        }
    }
    return result;
}

TimePolynomial time_power(const TimePolynomial& value, unsigned long exponent, TrajectoryWork& work) {
    if (value.empty()) return {};
    if (value.size() > 1 && exponent > max_trajectory_degree / (value.size() - 1)) throw Unsupported{};
    if (exponent == 1) return value;
    TimePolynomial result{1}, factor = value;
    while (exponent) {
        if (exponent & 1) result = multiply(result, factor, work);
        exponent >>= 1;
        if (exponent) factor = multiply(factor, factor, work);
    }
    return result;
}

TimePolynomial substitute_trajectory(const Polynomial& source, const std::vector<TimePolynomial>& coordinates,
                                     TrajectoryWork& work, size_t omit_pivot = std::numeric_limits<size_t>::max()) {
    TimePolynomial value;
    for (const auto& [factors, coefficient] : source) {
        work.use(factors.size() + 1);
        if (factors.size() == 1 && factors.front() == std::make_pair(omit_pivot, 1UL)) continue;
        if (std::any_of(factors.begin(), factors.end(), [&](auto factor) { return coordinates[factor.first].empty(); })) continue;
        TimePolynomial product{coefficient};
        for (auto factor : factors) {
            product = multiply(product, time_power(coordinates[factor.first], factor.second, work), work);
        }
        work.use(product.size());
        if (value.size() < product.size()) value.resize(product.size());
        for (size_t i = 0; i < product.size(); ++i) {
            value[i] += product[i];
            check_trajectory_coefficient(value[i]);
        }
    }
    while (!value.empty() && value.back() == 0) value.pop_back();
    return value;
}

struct TrajectoryDefinition {
    const Polynomial* equation;
    size_t pivot;
    Integer coefficient;
    std::vector<size_t> dependencies;
};

bool creates_definition_cycle(size_t pivot, const std::map<size_t, size_t>& variables,
                              const std::vector<std::vector<size_t>>& graph, TrajectoryWork& work) {
    std::vector<size_t> pending;
    for (const auto& [v, count] : variables)
        if (v != pivot && !graph[v].empty()) pending.push_back(v);
    std::set<size_t> visited;
    while (!pending.empty()) {
        work.use();
        const size_t v = pending.back();
        pending.pop_back();
        if (v == pivot) return true;
        if (visited.insert(v).second) {
            work.use(graph[v].size());
            pending.insert(pending.end(), graph[v].begin(), graph[v].end());
        }
    }
    return false;
}

std::vector<TrajectoryDefinition> trajectory_definitions(const std::vector<const Polynomial*>& equalities,
        std::vector<bool>& derived, TrajectoryWork& work, bool for_search) {
    std::vector<TrajectoryDefinition> definitions;
    std::vector<std::vector<size_t>> graph(for_search ? derived.size() : 0);
    for (const auto* equation : equalities) {
        work.use();
        std::map<size_t, size_t> occurrences;
        for (const auto& item : *equation) {
            work.use(item.first.size() + 1);
            for (auto factor : item.first) ++occurrences[factor.first];
        }
        std::optional<std::pair<size_t, Integer>> pivot;
        for (const auto& [factors, coefficient] : *equation) {
            work.use();
            if (factors.size() != 1 || factors.front().second != 1) continue;
            const size_t v = factors.front().first;
            if (derived[v] || occurrences.at(v) != 1) continue;
            const bool unit = coefficient == 1 || coefficient == -1;
            if (!unit && (!for_search || (pivot && abs(coefficient) >= abs(pivot->second)))) continue;
            // An equation skipped during orientation still constrains the
            // step domain. Cutting a dependency never drops a hard clause.
            if (for_search && creates_definition_cycle(v, occurrences, graph, work)) continue;
            pivot.emplace(v, coefficient);
            if (unit) break;
        }
        if (!pivot) continue;
        TrajectoryDefinition definition{equation, pivot->first, std::move(pivot->second), {}};
        work.use(occurrences.size());
        for (const auto& occurrence : occurrences)
            if (occurrence.first != definition.pivot) definition.dependencies.push_back(occurrence.first);
        if (for_search) graph[definition.pivot] = definition.dependencies;
        derived[definition.pivot] = true;
        definitions.push_back(std::move(definition));
    }
    return definitions;
}

std::vector<TrajectoryDefinition> hard_trajectory_definitions(const ls_solver& solver,
        std::map<size_t, Polynomial>& expressions, std::vector<bool>& derived, TrajectoryWork& work,
        bool for_search = false) {
    // Nonlinear definitions get first choice of pivot. Affine links then extend
    // the same set of dependent coordinates without displacing those pivots.
    std::vector<const Polynomial*> equations, affine;
    for (const auto& clause : solver._clauses) {
        work.use();
        if (clause.literals.empty()) throw Unsupported{};
        if (clause.literals.size() != 1 || clause.literals.front() < 0) continue;
        const size_t id = literal_index(solver, clause.literals.front());
        const auto& atom = solver._lits[id];
        if (!atom.is_nia_lit || !atom.is_equal) continue;
        const auto [entry, fresh] = expressions.try_emplace(id);
        if (!fresh) continue;
        entry->second = polynomial(solver, atom.key, atom.coff_terms, work.budget, &work);
        (linear(entry->second) ? affine : equations).push_back(&entry->second);
    }
    work.use(affine.size());
    equations.insert(equations.end(), affine.begin(), affine.end());
    return trajectory_definitions(equations, derived, work, for_search);
}

Integer divisibility_stride(const TimePolynomial& polynomial, const Integer& denominator, TrajectoryWork& work) {
    Integer step = 1;
    for (size_t degree = 1; degree < polynomial.size(); ++degree) {
        work.use();
        Integer divisor;
        mpz_gcd(divisor.get_mpz_t(), denominator.get_mpz_t(), polynomial[degree].get_mpz_t());
        Integer missing = denominator / divisor;
        Integer factor = 1;
        // A prime power p^e in the reduced denominator needs only p^ceil(e/degree)
        // in the step. The unfactored part can be used in full.
        for (unsigned prime : {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31}) {
            if (missing == 1) break;
            unsigned power = 0;
            while (mpz_divisible_ui_p(missing.get_mpz_t(), prime)) {
                work.use();
                mpz_divexact_ui(missing.get_mpz_t(), missing.get_mpz_t(), prime);
                ++power;
            }
            if (power == 0) continue;
            Integer partial;
            mpz_ui_pow_ui(partial.get_mpz_t(), prime, (power + degree - 1) / degree);
            factor *= partial;
        }
        factor *= missing;
        mpz_lcm(step.get_mpz_t(), step.get_mpz_t(), factor.get_mpz_t());
        check_trajectory_coefficient(step);
    }
    return step;
}

void scale_step(TimePolynomial& polynomial, const Integer& step, TrajectoryWork& work) {
    Integer power = 1;
    for (size_t degree = 1; degree < polynomial.size(); ++degree) {
        work.use();
        power *= step;
        check_trajectory_coefficient(power);
        polynomial[degree] *= power;
        check_trajectory_coefficient(polynomial[degree]);
    }
}

void lift_trajectory_definitions(const std::vector<TrajectoryDefinition>& definitions,
                                 const std::vector<bool>& derived, const std::vector<Integer>& base,
                                 std::vector<TimePolynomial>& coordinates, TrajectoryWork& work) {
    work.use(coordinates.size());
    std::vector<std::vector<size_t>> dependents(coordinates.size());
    std::vector<size_t> pending(definitions.size(), 0), ready;
    for (size_t i = 0; i < definitions.size(); ++i) {
        work.use(definitions[i].dependencies.size() + 1);
        for (size_t v : definitions[i].dependencies) {
            if (!derived[v]) continue;
            ++pending[i];
            dependents[v].push_back(i);
        }
        if (pending[i] == 0) ready.push_back(i);
    }
    for (size_t i = 0; i < ready.size(); ++i) {
        work.use();
        const auto& definition = definitions[ready[i]];
        const size_t pivot = definition.pivot;
        auto value = substitute_trajectory(*definition.equation, coordinates, work, pivot);
        if (definition.coefficient == 1) {
            for (auto& coefficient : value) coefficient = -coefficient;
        } else if (definition.coefficient != -1 && !value.empty()) {
            const Integer denominator = abs(definition.coefficient);
            if (!mpz_divisible_p(value.front().get_mpz_t(), denominator.get_mpz_t())) throw Unsupported{};
            const Integer step = divisibility_stride(value, denominator, work);
            if (step > 1) {
                work.use(coordinates.size());
                for (auto& path : coordinates) scale_step(path, step, work);
                scale_step(value, step, work);
            }
            for (auto& coefficient : value) {
                if (!mpz_divisible_p(coefficient.get_mpz_t(), denominator.get_mpz_t())) throw Unsupported{};
                coefficient /= definition.coefficient;
                coefficient = -coefficient;
            }
        }
        if (at_zero(value) != base[pivot]) throw Unsupported{};
        coordinates[pivot] = std::move(value);
        work.use(dependents[pivot].size());
        for (size_t dependent : dependents[pivot]) if (--pending[dependent] == 0) ready.push_back(dependent);
    }
    if (ready.size() != definitions.size()) throw Unsupported{};
}

namespace steps = omt_step_domain_detail;

std::optional<steps::Polynomial> quadratic(const TimePolynomial& expression) {
    if (expression.size() > 3) return std::nullopt;
    steps::Polynomial result{};
    std::copy(expression.begin(), expression.end(), result.begin());
    return result;
}

struct ArcPolynomials {
    const ls_solver& solver;
    const std::vector<TimePolynomial>& coordinates;
    TrajectoryWork& work;

    std::optional<steps::Polynomial> sum(__int128_t constant, const std::vector<coff_term>& terms) {
        return quadratic(substitute_trajectory(polynomial(solver, constant, terms, work.budget, &work),
                                                coordinates, work));
    }
};

steps::Domain clip_arc_coordinate(steps::Domain domain, const TimePolynomial& path,
                                  const Integer& lower, const Integer& upper, steps::Budget& budget) {
    auto upper_constraint = *quadratic(path);
    auto lower_constraint = upper_constraint;
    upper_constraint[0] -= upper;
    for (auto& coefficient : lower_constraint) coefficient = -coefficient;
    lower_constraint[0] += lower;
    domain = steps::intersect(domain, steps::nonpositive(upper_constraint, budget), budget);
    return steps::intersect(domain, steps::nonpositive(lower_constraint, budget), budget);
}

std::vector<size_t> arc_seeds(const Polynomial& objective, size_t count,
                              const std::vector<TrajectoryDefinition>& definitions, TrajectoryWork& work) {
    constexpr size_t seed_limit = 6;
    std::vector<const TrajectoryDefinition*> producer(count);
    for (const auto& definition : definitions) producer[definition.pivot] = &definition;
    std::set<size_t> visited;
    std::vector<size_t> seeds, pending;
    for (const auto& [factors, coefficient] : objective) {
        work.use(factors.size() + 1);
        for (const auto& factor : factors)
            if (visited.insert(factor.first).second) pending.push_back(factor.first);
    }
    for (size_t i = 0; i < pending.size() && seeds.size() < seed_limit; ++i) {
        work.use();
        const size_t variable = pending[i];
        if (const auto* definition = producer[variable]) {
            work.use(definition->dependencies.size());
            for (size_t dependent : definition->dependencies)
                if (visited.insert(dependent).second) pending.push_back(dependent);
        } else seeds.push_back(variable);
    }
    return seeds;
}

steps::Move best_arc_move(const ls_solver& solver, const steps::Assignment& base,
                         const steps::Assignment& lower, const steps::Assignment& upper,
                         const std::vector<TimePolynomial>& coordinates, const Polynomial& source_objective,
                         TrajectoryWork& work, steps::Budget& step_budget) {
    if (std::none_of(coordinates.begin(), coordinates.end(), [](const auto& curve) { return curve.size() == 3; }))
        return {}; // The existing affine operator handles straight directions.
    const auto objective = quadratic(substitute_trajectory(source_objective, coordinates, work));
    if (!objective || ((*objective)[1] == 0 && (*objective)[2] == 0)) return {};

    const Integer native_upper = (Integer(1) << 127) - 1, native_lower = -native_upper - 1;
    std::vector<size_t> moving;
    std::set<size_t> affected;
    steps::Domain safe{steps::Interval{}}, representable = safe;
    for (size_t v = 0; v < coordinates.size(); ++v) {
        work.use();
        const auto& path = coordinates[v];
        if (path.size() <= 1) continue;
        if (path.size() > 3 || lower[v] > upper[v]) return {};
        moving.push_back(v);
        representable = clip_arc_coordinate(std::move(representable), path, native_lower, native_upper, step_budget);
        if (integer(lower[v]) > native_lower || integer(upper[v]) < native_upper)
            safe = clip_arc_coordinate(std::move(safe), path, integer(lower[v]), integer(upper[v]), step_budget);
        if (safe.empty() || representable.empty()) return {};
        for (int clause : solver._vars[v].clause_idxs) {
            work.use();
            affected.insert(size_t(clause));
        }
    }
    ArcPolynomials polynomials{solver, coordinates, work};
    for (size_t clause : affected) {
        const auto permitted = steps::clause_domain(solver, base, solver._clauses[clause], polynomials,
                                                    step_budget, std::nullopt);
        safe = steps::intersect(safe, permitted.steps, step_budget);
        if (safe.empty()) return {};
    }
    std::optional<std::pair<Integer, Integer>> best;
    for (const auto& span : representable) {
        const auto ranked = steps::improving_steps(safe, span, *objective, solver.omt_direction == "min", step_budget);
        if (!ranked.empty() && (!best || best->second < ranked.front().second)) best = ranked.front();
    }
    if (!best) return {};
    steps::Move move;
    for (size_t v : moving) {
        work.use();
        const auto& path = coordinates[v];
        const auto& t = best->first;
        Integer value = path.front() + t * path[1];
        if (path.size() == 3) value += t * t * path[2];
        __int128_t native;
        if (!parse_omt_integer(value.get_str(), native)) return {};
        if (native != base[v]) move.emplace_back(v, native);
    }
    return move;
}

Integer eventual_cutoff(const TimePolynomial& value) {
    if (value.size() < 2) return 0;
    // For t >= 1, the sum of lower terms has magnitude at most
    // sum(abs(a_i)) * t^(degree-1). Strict dominance excludes all roots.
    Integer lower = 0;
    for (size_t i = 0; i + 1 < value.size(); ++i) lower += abs(value[i]);
    Integer cutoff = lower / abs(value.back()) + 1;
    check_trajectory_coefficient(cutoff);
    return cutoff;
}

void write_trajectory_integer(std::ostream& out, const Integer& value, TrajectoryWork& work) {
    const auto decimal = value.get_str();
    work.use(decimal.size() + 2);
    out << '"' << decimal << '"';
}

void write_trajectory_array(std::ostream& out, const std::vector<Integer>& values, TrajectoryWork& work) {
    out << '[';
    for (size_t i = 0; i < values.size(); ++i) {
        if (i) out << ',';
        write_trajectory_integer(out, values[i], work);
    }
    out << ']';
}

std::string trajectory_certificate(const std::vector<Integer>& base, const std::vector<TimePolynomial>& coordinates,
                                   const Integer& start, const std::set<int>& witnesses, const TimePolynomial& objective,
                                   TrajectoryWork& work) {
    std::ostringstream out;
    out << "{\"kind\":\"polynomial_ray\",\"version\":1,\"base\":";
    write_trajectory_array(out, base, work);
    out << ",\"coordinates\":[";
    for (size_t v = 0; v < coordinates.size(); ++v) {
        work.use();
        if (v) out << ',';
        write_trajectory_array(out, coordinates[v], work);
    }
    out << "],\"start\":";
    write_trajectory_integer(out, start, work);
    out << ",\"literals\":[";
    bool comma = false;
    for (int id : witnesses) {
        work.use();
        if (comma) out << ',';
        out << id;
        comma = true;
    }
    out << "],\"objective_polynomial\":";
    write_trajectory_array(out, objective, work);
    out << '}';
    return out.str();
}
}

OmtAxisProjectionResult prove_omt_axis_projection(const ls_solver& s, double seconds) {
    OmtAxisProjectionResult result;
    result.proof.direction_backend = "axis_projection";
    if (!std::isfinite(seconds) || !(seconds > 0)) { result.proof.status = "budget"; return result; }
    Budget budget(seconds);
    TrajectoryWork work{budget};
    try {
        if (!s.omt_loaded || s.build_unsat || s._vars.size() < s._num_vars ||
            (s.omt_direction != "min" && s.omt_direction != "max")) return result;
        const auto objective = polynomial(s, s.omt_objective_constant, s.omt_objective_terms, budget, &work);
        const auto term = objective.upper_bound({});
        if (term == objective.end() || std::next(term) != objective.end() ||
            term->first.size() != 1 || term->first.front().second != 1) return result;
        const size_t axis = term->first.front().first;
        const int sign = (term->second > 0 ? 1 : -1) * (s.omt_direction == "max" ? 1 : -1);
        AxisProjection projection(s, axis, sign, work);
        std::istringstream input(projection.build());

        auto rng = s.mt;
        const unsigned seed = rng() % unsigned(INT_MAX);
        ls_solver projected(int(seed), UINT64_MAX, true);
        std::string error;
        if (!projected.load_omt_instance(input, error) || projected.build_unsat) return result;
        projected.restart_repair_enabled = false;
        projected.equality_protection = s.equality_protection;
        budget.check();
        OmtFeasibilityContinuation search(projected);
        const double remaining = budget.remaining();
        ++result.proof.queries;
        const auto answer = search.resume_for(remaining * .8, remaining * .8);
        result.proof.direction_steps = search.steps_completed();
        budget.check();
        if (answer != OmtFeasibilityContinuation::Status::sat || projected._solution.size() < s._num_vars) return result;

        std::vector<Integer> base(s._num_vars), direction(s._num_vars);
        std::vector<bool> fixed(s._num_vars);
        std::vector<__int128_t> values(s._num_vars);
        for (size_t v = 0; v < s._num_vars; ++v) {
            work.use();
            if (v == axis) continue;
            values[v] = projected._solution[v];
            base[v] = integer(values[v]);
            fixed[v] = s._vars[v].is_nia;
        }
        direction[axis] = sign;
        Integer cutoff = 0;
        std::set<int> witnesses;
        for (const auto& clause : s._clauses) {
            work.use(clause.literals.size() + 1);
            std::optional<Integer> start;
            int chosen = 0;
            for (int id : clause.literals) {
                auto candidate = projection.tail_start(id, base);
                if (candidate && (!start || *candidate < *start)) {
                    start = std::move(candidate);
                    chosen = id;
                }
                if (start && *start == 0) break;
            }
            if (!start) return result;
            cutoff = std::max(cutoff, *start);
            witnesses.insert(chosen);
        }
        base[axis] = sign * cutoff;
        if (!parse_omt_integer(base[axis].get_str(), values[axis])) return result;
        Integer objective_slope;
        const std::vector<int> selected(witnesses.begin(), witnesses.end());
        if (!verify(s, base, direction, fixed, selected, objective_slope, budget)) return result;
        auto json = certificate(s, base, direction, fixed, selected, objective_slope, budget);
        budget.check();
        result.base = std::move(values);
        result.proof.proved = true;
        result.proof.status = "proved";
        result.proof.certificate_json = std::move(json);
    } catch (const Expired&) {
        result.proof.status = "budget";
    } catch (const Unsupported&) {
        // This axis cannot be projected within the supported affine fragment.
    } catch (...) {
        result.proof.status = "unknown";
    }
    return result;
}

std::vector<steps::Move> omt_polynomial_arc_moves(const ls_solver& s, const steps::Assignment& assignment,
        const steps::Assignment& lower, const steps::Assignment& upper, double seconds) {
    const size_t count = s._num_vars;
    if (!(seconds > 0) || !std::isfinite(seconds) || !s.omt_loaded || s.build_unsat ||
        assignment.size() < count || lower.size() < count || upper.size() < count ||
        s._vars.size() < count || (s.omt_direction != "min" && s.omt_direction != "max")) return {};
    Budget budget(seconds);
    TrajectoryWork work{budget};
    const std::function<bool()> in_budget = [&]() { return budget.remaining() > 0; };
    steps::Budget step_budget(in_budget);
    try {
        work.use(count);
        std::map<size_t, Polynomial> equations;
        std::vector<bool> derived(count, false);
        const auto definitions = hard_trajectory_definitions(s, equations, derived, work, true);
        if (std::none_of(definitions.begin(), definitions.end(),
                         [](const auto& definition) { return !linear(*definition.equation); })) return {};
        const auto objective = polynomial(s, s.omt_objective_constant, s.omt_objective_terms, budget, &work);
        const auto seeds = arc_seeds(objective, count, definitions, work);
        std::vector<Integer> base(count);
        std::vector<TimePolynomial> stationary(count);
        for (size_t v = 0; v < count; ++v) {
            work.use();
            if (assignment[v] < lower[v] || assignment[v] > upper[v]) return {};
            base[v] = integer(assignment[v]);
            if (base[v] != 0) stationary[v] = {base[v]};
        }
        std::vector<steps::Move> proposals;
        for (size_t seed : seeds) {
            if (!s._vars[seed].is_nia || lower[seed] == upper[seed]) continue;
            work.use(count);
            auto coordinates = stationary;
            coordinates[seed] = {base[seed], 1};
            try {
                lift_trajectory_definitions(definitions, derived, base, coordinates, work);
                auto candidate = best_arc_move(s, assignment, lower, upper, coordinates, objective, work, step_budget);
                if (!candidate.empty()) proposals.push_back(std::move(candidate));
            } catch (const Unsupported&) {
                // Another seed may stay inside the supported quadratic fragment.
            }
        }
        budget.check();
        return proposals;
    } catch (const Expired&) {
        return {};
    } catch (const Unsupported&) {
        return {};
    } catch (const steps::Expired&) {
        return {};
    }
}

OmtUnboundedResult prove_omt_unbounded(const ls_solver& s,
                                    const std::vector<__int128_t>& supplied_base,
                                    double seconds) {
    return prove_omt_unbounded(s, supplied_base, seconds, nullptr);
}
OmtUnboundedResult prove_omt_unbounded(const ls_solver& s,
                                    const std::vector<__int128_t>& supplied_base,
                                    double seconds,
                                    const OmtUnboundedSearchHints* hints) {
    OmtUnboundedResult result;
    if (!std::isfinite(seconds) || !(seconds > 0)) { result.status = "budget"; return result; }
    Budget budget(seconds);
    try {
        if (!s.omt_loaded || s._vars.size() < s._num_vars || supplied_base.size() < s._num_vars ||
            (s.omt_direction != "min" && s.omt_direction != "max")) return result;
        std::vector<Integer> base;
        base.reserve(s._num_vars);
        for (size_t v = 0; v < s._num_vars; ++v) {
            budget.check();
            if (!s._vars[v].is_nia && supplied_base[v] != 1 && supplied_base[v] != -1) return result;
            base.push_back(integer(supplied_base[v]));
        }
        auto selected = select_literals(s, base, budget);
        std::vector<Polynomial> polynomials;
        for (int id : selected) {
            const auto& p = s._lits[literal_index(s, id)];
            if (p.is_nia_lit) polynomials.push_back(polynomial(s, p.key, p.coff_terms, budget));
        }
        auto objective = polynomial(s, s.omt_objective_constant, s.omt_objective_terms, budget);
        polynomials.push_back(objective);
        std::set<size_t> objective_variables;
        for (const auto& item : objective) for (auto f : item.first) objective_variables.insert(f.first);
        std::set<std::vector<bool>> tried;
        struct Attempt {
            unsigned variant;
            bool guided;
            std::vector<bool> fixed;
            std::vector<Integer> initial;
            bool resumed = false;
        };
        std::deque<Attempt> pending, retry;
        unsigned retries = 0;
        auto preferences = search_preferences(s, hints, budget);
        const bool has_search_information = std::any_of(preferences.begin(), preferences.end(),
                                                       [](double value) { return value > 0; });
        if (has_search_information) pending.push_back({0, true, {}});
        // Keep every old static strategy available. A guided miss cannot
        // permanently blacklist a coordinate or a legacy fixed set.
        for (unsigned variant = 0; variant < 8; ++variant) pending.push_back({variant, false, {}});
        unsigned adjustments = 0;
        bool saw_unknown = false;
        std::vector<Integer> previous_direction;
        while (!pending.empty() || !retry.empty()) {
            budget.check();
            if (pending.empty()) {
                // Duplicate static variants must not throw away the rest of
                // this probe's allowance. Continue missed local searches using
                // their own best point and a fresh private seed.
                Attempt resumed = std::move(retry.front());
                retry.pop_front();
                resumed.resumed = true;
                pending.push_back(std::move(resumed));
                ++retries;
            }
            Attempt attempt = std::move(pending.front());
            pending.pop_front();
            auto fixed = attempt.fixed.empty()
                ? choose_fixed(polynomials, base, objective_variables, attempt.variant, budget,
                               attempt.guided ? &preferences : nullptr)
                : std::move(attempt.fixed);
            if (!attempt.resumed && !tried.insert(fixed).second) continue;
            std::vector<direction_sls::Row> rows;
            std::vector<std::vector<size_t>> origins;
            for (size_t v = 0; v < base.size(); ++v) {
                budget.check();
                if (fixed[v] || !s._vars[v].is_nia) {
                    direction_sls::Row row;
                    row.equality = true;
                    row.terms.emplace_back(v, 1);
                    rows.push_back(std::move(row));
                    origins.push_back({v});
                }
            }
            for (int id : selected) {
                budget.check();
                const auto& p = s._lits[literal_index(s, id)];
                if (!p.is_nia_lit) continue;
                auto original = polynomial(s, p.key, p.coff_terms, budget);
                auto residual = substitute(original, fixed, base, budget);
                if (!linear(residual)) throw Unsupported{};
                const bool equality = p.is_equal && id > 0;
                const bool negate = id < 0 && (!p.is_equal || evaluate(original, base, budget) > 0);
                rows.push_back(direction_row(residual, equality, negate));
                // Keep pre-substitution factors: the frozen variables no
                // longer occur in the slope row but may cause its failure.
                origins.push_back(variables_in(original));
            }
            auto residual_objective = substitute(objective, fixed, base, budget);
            rows.push_back(direction_row(residual_objective, false, s.omt_direction == "max", -1));
            origins.push_back(variables_in(objective));
            budget.check();
            const double remaining = budget.remaining();
            if (!(remaining > 0)) throw Expired{};
            direction_sls::Options options;
            options.seconds = remaining / double(std::max<size_t>(1,
                attempt.resumed ? retry.size() + 1 : pending.size() + 1));
            options.checkpoint = [&budget]() { budget.check(); };
            options.seed = 1469598103934665603ULL;
            for (bool value : fixed) options.seed = (options.seed ^ unsigned(value)) * 1099511628211ULL;
            if (attempt.resumed) options.seed ^= 0x9e3779b97f4a7c15ULL * retries;
            if (!attempt.initial.empty()) previous_direction = attempt.initial;
            if (previous_direction.size() == base.size()) {
                options.initial = previous_direction;
                for (size_t v = 0; v < fixed.size(); ++v)
                    if (fixed[v] || !s._vars[v].is_nia) options.initial[v] = 0;
            }
            ++result.queries;
            if (attempt.guided) ++result.guided_attempts;
            const auto answer = direction_sls::solve(rows, base.size(), options);
            result.direction_steps += answer.steps;
            saw_unknown |= answer.expired;
            if (answer.found) {
                Integer objective_slope;
                if (verify(s, base, answer.direction, fixed, selected, objective_slope, budget)) {
                    auto json = certificate(s, base, answer.direction, fixed, selected, objective_slope, budget);
                    budget.check();
                    result.proved = true;
                    result.status = "proved";
                    result.certificate_json = std::move(json);
                    return result;
                }
            }
            previous_direction = answer.direction;
            if (answer.expired || answer.steps)
                retry.push_back({attempt.variant, attempt.guided, fixed, answer.direction, true});
            if (adjustments >= 4 || pending.empty()) continue;
            std::vector<double> pressure(base.size(), 0.0);
            for (size_t r = 0; r < answer.row_pressure.size() && r < origins.size(); ++r) {
                budget.check();
                if (!answer.row_pressure[r]) continue;
                const double amount = std::log1p(double(answer.row_pressure[r]));
                for (size_t v : origins[r]) pressure[v] += amount;
            }
            size_t release = base.size();
            for (size_t v = 0; v < fixed.size(); ++v) if (fixed[v] && pressure[v] > 0) {
                if (release == base.size() || pressure[v] + preferences[v] > pressure[release] + preferences[release])
                    release = v;
            }
            if (release == base.size()) continue;
            // Exchange an implicated anchor for other factors while retaining
            // exact affine residuals. This is advisory feedback, not UNSAT.
            const double largest = *std::max_element(preferences.begin(), preferences.end());
            preferences[release] = largest + 8 + pressure[release];
            auto revised = choose_fixed(polynomials, base, objective_variables,
                                        adjustments % 4, budget, &preferences);
            ++adjustments;
            if (tried.count(revised)) continue;
            pending.push_front({adjustments % 4, true, std::move(revised)});
            ++result.fixed_set_adjustments;
        }
        if (saw_unknown) result.status = "unknown";
    } catch (const Expired&) {
        result.status = "budget";
    } catch (const Unsupported&) {
        // Unsupported linearizations and invalid inputs are conservative misses.
    } catch (const std::exception&) {
        result.status = "unknown";
    } catch (...) {
        result.status = "unknown";
    }
    return result;
}

OmtUnboundedResult prove_omt_trajectory_ray(const ls_solver& s,
                                           const std::vector<__int128_t>& previous,
                                           const std::vector<__int128_t>& supplied_base,
                                           double seconds) {
    OmtUnboundedResult result;
    result.direction_backend = "trajectory";
    if (!std::isfinite(seconds) || !(seconds > 0)) { result.status = "budget"; return result; }
    Budget budget(seconds);
    try {
        const size_t count = s._num_vars;
        if (!s.omt_loaded || s._vars.size() < count || supplied_base.size() < count || previous.size() < count ||
            (s.omt_direction != "min" && s.omt_direction != "max")) return result;
        std::vector<Integer> base, direction(count);
        std::vector<bool> fixed(count, false);
        Integer divisor = 0;
        base.reserve(count);
        for (size_t v = 0; v < count; ++v) {
            budget.check();
            const auto value = supplied_base[v];
            if (!s._vars[v].is_nia && value != 1 && value != -1) return result;
            base.push_back(integer(value));
            if (!s._vars[v].is_nia) continue; // The ray keeps the current Boolean value.
            if (previous[v] == value) {
                fixed[v] = true;
            } else {
                direction[v] = base[v] - integer(previous[v]);
                mpz_gcd(divisor.get_mpz_t(), divisor.get_mpz_t(), direction[v].get_mpz_t());
            }
        }
        if (divisor == 0) return result;
        if (divisor > 1) {
            for (auto& coordinate : direction) {
                budget.check();
                coordinate /= divisor;
            }
        }

        certify_affine_direction(result, s, base, direction, fixed, budget);
    } catch (const Expired&) {
        result.status = "budget";
    } catch (const Unsupported&) {
        // Keep unsupported inputs on the ordinary direction search path.
    } catch (...) {
        result.status = "unknown";
    }
    return result;
}

OmtUnboundedResult prove_omt_mixed_trajectory_ray(const ls_solver& s,
                                                const std::vector<__int128_t>& older,
                                                const std::vector<__int128_t>& previous,
                                                const std::vector<__int128_t>& supplied_base,
                                                double seconds) {
    OmtUnboundedResult result;
    result.direction_backend = "mixed_trajectory";
    if (!std::isfinite(seconds) || !(seconds > 0)) { result.status = "budget"; return result; }
    Budget budget(seconds);
    try {
        const size_t count = s._num_vars;
        if (!s.omt_loaded || s._vars.size() < count || older.size() != count || previous.size() != count
            || supplied_base.size() != count || (s.omt_direction != "min" && s.omt_direction != "max")) return result;
        std::vector<Integer> base(count), first(count), second(count);
        std::vector<bool> fixed(count);
        size_t pivot = count;
        for (size_t v = 0; v < count; ++v) {
            budget.check();
            base[v] = integer(supplied_base[v]);
            if (!s._vars[v].is_nia) {
                if (base[v] != 1 && base[v] != -1) return result;
                continue;
            }
            const Integer middle = integer(previous[v]);
            first[v] = base[v] - middle;
            second[v] = middle - integer(older[v]);
            fixed[v] = first[v] == 0 && second[v] == 0;
            if (pivot == count && first[v] != 0) pivot = v;
        }
        if (pivot == count) return result;
        bool independent = false;
        for (size_t v = 0; v < count; ++v) {
            budget.check();
            if (first[pivot] * second[v] != second[pivot] * first[v]) { independent = true; break; }
        }
        if (!independent) return result;

        auto certify_at = [&](const mpq_class& weight) {
            std::vector<Integer> direction(count);
            std::vector<bool> stationary(count);
            Integer divisor = 0;
            const Integer numerator = weight.get_num(), denominator = weight.get_den();
            for (size_t v = 0; v < count; ++v) {
                budget.check();
                direction[v] = first[v] * denominator + second[v] * numerator;
                stationary[v] = s._vars[v].is_nia && direction[v] == 0;
                mpz_gcd(divisor.get_mpz_t(), divisor.get_mpz_t(), direction[v].get_mpz_t());
            }
            if (divisor == 0) return;
            if (divisor > 1) for (auto& coordinate : direction) { budget.check(); coordinate /= divisor; }
            certify_affine_direction(result, s, base, direction, stationary, budget);
        };

        auto objective = substitute(polynomial(s, s.omt_objective_constant, s.omt_objective_terms, budget),
                                    fixed, base, budget);
        bool nonlinear_seen = !linear(objective);
        if (!nonlinear_seen) {
            WeightDomain feasible{WeightInterval{}};
            std::map<int, WeightDomain> allowed;
            for (const auto& clause : s._clauses) {
                budget.check();
                WeightDomain witnesses;
                for (int id : clause.literals) {
                    budget.check();
                    auto [entry, fresh] = allowed.try_emplace(id);
                    if (fresh) entry->second = literal_weights(s, id, base, first, second, fixed, nonlinear_seen, budget);
                    const auto& ranges = entry->second;
                    if (ranges.size() == 1 && !ranges[0].lower && !ranges[0].upper) {
                        witnesses = ranges;
                        break;
                    }
                    witnesses.insert(witnesses.end(), ranges.begin(), ranges.end());
                }
                feasible = intersect_weights(feasible, witnesses, budget);
                if (feasible.empty()) break;
            }
            const Integer sign = s.omt_direction == "max" ? 1 : -1;
            if (auto weight = improving_weight(feasible, sign * slope(objective, first),
                                               sign * slope(objective, second), budget)) {
                certify_at(*weight);
                if (result.proved) return result;
            }
        }
        if (nonlinear_seen) {
            // At a cancellation weight, additional variables are stationary.
            // A product that was nonlinear across the plane may become affine.
            std::map<mpq_class, size_t> cancellations;
            for (size_t v = 0; v < count; ++v) {
                budget.check();
                if (first[v] == 0 || second[v] == 0) continue;
                mpq_class weight(-first[v], second[v]);
                weight.canonicalize();
                ++cancellations[weight];
            }
            std::vector<std::pair<mpq_class, size_t>> ranked(cancellations.begin(), cancellations.end());
            std::stable_sort(ranked.begin(), ranked.end(), [&](const auto& a, const auto& b) {
                budget.check();
                return a.second > b.second;
            });
            for (size_t i = 0; i < std::min<size_t>(ranked.size(), 4); ++i) {
                certify_at(ranked[i].first);
                if (result.proved) return result;
            }
        }
    } catch (const Expired&) {
        result.status = "budget";
    } catch (const Unsupported&) {
        // The full search and other certificate routes remain available.
    } catch (...) {
        result.status = "unknown";
    }
    return result;
}

OmtUnboundedResult prove_omt_step_domain_ray(const ls_solver& s,
                                           const std::vector<__int128_t>& assignment,
                                           double seconds) {
    OmtUnboundedResult result;
    result.direction_backend = "step_domain_ray";
    if (!std::isfinite(seconds) || !(seconds > 0)) {
        result.status = "budget";
        return result;
    }
    Budget deadline(seconds);
    const std::function<bool()> available = [&] {
        deadline.check();
        return true;
    };
    TrajectoryWork work{deadline};
    // A native certificate may have to cover every clause. Use the proof
    // work allowance while keeping the short wall-clock deadline.
    steps::Budget budget(available, work.remaining);
    auto coefficients = [](const steps::Polynomial& value, int stride) {
        TimePolynomial polynomial{value[0], Integer(value[1] * stride), value[2]};
        while (!polynomial.empty() && polynomial.back() == 0) polynomial.pop_back();
        for (const auto& coefficient : polynomial) check_trajectory_coefficient(coefficient);
        return polynomial;
    };
    try {
        const size_t count = s._num_vars;
        if (!s.omt_loaded || s._vars.size() < count || assignment.size() < count ||
            (s.omt_direction != "min" && s.omt_direction != "max")) return result;
        for (size_t v = 0; v < count; ++v) {
            budget.step();
            if (!s._vars[v].is_nia && assignment[v] != 1 && assignment[v] != -1) return result;
        }
        std::set<size_t> axes;
        for (const auto& entry : s.omt_objective_terms) {
            for (const auto& factor : s._terms[entry.term_idx].var_epxs) {
                budget.step();
                if (entry.coff) axes.insert(factor.var_index);
            }
        }
        size_t checked = 0;
        const bool minimize = s.omt_direction == "min";
        struct AtomTail {
            bool evaluated = false;
            bool supported = false;
            bool base_truth = false;
            bool tail_truth = false;
            Integer cutoff = 0;
        };
        for (size_t axis : axes) {
            if (checked++ == steps::max_coordinates) break;
            budget.check();
            const steps::Direction direction{{axis, Integer(1)}};
            steps::LinePolynomials polynomials(s, assignment, direction, budget);
            const auto target = polynomials.sum(s.omt_objective_constant, s.omt_objective_terms);
            if (!target) continue;
            for (int stride : {1, -1}) {
                const auto objective = coefficients(*target, stride);
                if (objective.size() < 2 || (minimize ? objective.back() >= 0 : objective.back() <= 0))
                    continue;
                work.use(s._lits.size());
                std::vector<AtomTail> tails(s._lits.size());
                Integer start = eventual_cutoff(objective);
                std::set<int> witnesses;
                bool all_clauses = true;
                for (const auto& clause : s._clauses) {
                    budget.step();
                    bool feasible_base = false;
                    int witness = 0;
                    Integer witness_start;
                    for (int signed_id : clause.literals) {
                        budget.step();
                        const size_t id = literal_index(s, signed_id);
                        auto& tail = tails[id];
                        if (!tail.evaluated) {
                            tail.evaluated = true;
                            const auto& atom = s._lits[id];
                            if (atom.is_nia_lit) {
                                const auto line = polynomials.sum(atom.key, atom.coff_terms);
                                if (!line) continue;
                                const auto value = coefficients(*line, stride);
                                tail.base_truth = atom.is_equal ? at_zero(value) == 0 : at_zero(value) <= 0;
                                tail.tail_truth = value.empty() || (!atom.is_equal && value.back() < 0);
                                tail.cutoff = eventual_cutoff(value);
                            } else {
                                tail.base_truth = tail.tail_truth = assignment[boolean_index(s, atom)] == 1;
                            }
                            tail.supported = true;
                        }
                        if (!tail.supported) continue;
                        const bool positive = signed_id > 0;
                        feasible_base |= tail.base_truth == positive;
                        if (tail.tail_truth == positive && (!witness || tail.cutoff < witness_start)) {
                            witness = signed_id;
                            witness_start = tail.cutoff;
                        }
                        if (feasible_base && witness && witness_start == 0) break;
                    }
                    if (!feasible_base || !witness) {
                        all_clauses = false;
                        break;
                    }
                    witnesses.insert(witness);
                    start = std::max(start, witness_start);
                }
                if (!all_clauses) continue;
                std::vector<Integer> base;
                base.reserve(count);
                std::vector<TimePolynomial> coordinates(count);
                for (size_t v = 0; v < count; ++v) {
                    budget.step();
                    base.push_back(integer(assignment[v]));
                    if (v == axis) coordinates[v] = {base.back(), Integer(stride)};
                    else if (base.back() != 0) coordinates[v] = {base.back()};
                }
                auto certificate = trajectory_certificate(base, coordinates, start, witnesses, objective, work);
                budget.check();
                result.certificate_json = std::move(certificate);
                result.proved = true;
                result.status = "proved";
                return result;
            }
        }
    } catch (const steps::Expired&) {
        result.status = "budget";
    } catch (const Expired&) {
        result.status = "budget";
    } catch (const Unsupported&) {
        // Only fully witnessed hard clauses can establish a step tail.
    } catch (const std::exception&) {
        result.status = "unknown";
    }
    return result;
}

// Search subsets of the observed displacement. A failed clause cannot
// become true by dropping only variables that it does not mention. Search
// one child per active variable of a small failed clause, retaining all
// other changes. Recheck the winning mask without caches before certifying.
template <typename PolynomialAt>
static bool select_displacement_mask(const ls_solver& s, const Polynomial& objective,
                                     const std::vector<Integer>& base,
                                     std::vector<TimePolynomial>& coordinates,
                                     PolynomialAt& polynomial_at, TrajectoryWork& work) {
    using Mask = std::vector<bool>;
    using Indices = std::set<size_t>;
    const auto full = coordinates;
    Mask initial(base.size(), false);
    for (size_t v = 0; v < base.size(); ++v) initial[v] = full[v].size() == 2;
    auto variables = [&](const Polynomial& p) {
        Indices vars;
        for (const auto& term : p) {
            work.use(1 + term.first.size());
            for (const auto& factor : term.first)
                if (initial.at(factor.first)) vars.insert(factor.first);
        }
        return vars;
    };
    const Indices goal = variables(objective);
    struct LocalTable {
        Indices variables;
        std::map<Mask, bool> truth;
    };
    std::map<size_t, LocalTable> cache;
    std::vector<Mask> pending{initial};
    std::set<Mask> seen;
    Mask current = initial;
    while (!pending.empty() && seen.size() < 256) {
        work.use(1 + base.size());
        Mask mask = std::move(pending.back());
        pending.pop_back();
        if (!seen.insert(mask).second) continue;
        if (std::none_of(goal.begin(), goal.end(), [&](size_t v){return mask[v];})) continue;
        for (size_t v = 0; v < base.size(); ++v) {
            if (mask[v] == current[v]) continue;
            if (mask[v]) coordinates[v] = full[v];
            else coordinates[v].resize(base[v] == 0 ? 0 : 1);
        }
        current = mask;
        auto valid = [&](size_t id) {
            const auto& atom = s._lits[id];
            if (!atom.is_nia_lit) return base.at(boolean_index(s, atom)) == 1;
            auto [entry, first] = cache.try_emplace(id);
            auto& table = entry->second;
            if (first) table.variables = variables(polynomial_at(id));
            Mask key;
            work.use(table.variables.size());
            for (size_t v : table.variables) key.push_back(mask[v]);
            auto [item, fresh] = table.truth.try_emplace(std::move(key), false);
            if (fresh) {
                const auto p = substitute_trajectory(polynomial_at(id), coordinates, work);
                item->second = p.empty() || (!atom.is_equal && p.back() < 0);
            }
            return item->second;
        };
        const auto p = substitute_trajectory(objective, coordinates, work);
        std::optional<Indices> conflict;
        if (p.size() < 2 || (s.omt_direction == "max" ? p.back() <= 0 : p.back() >= 0)) {
            conflict.emplace();
            for (size_t v : goal) if (mask[v]) conflict->insert(v);
        } else {
            for (const auto& clause : s._clauses) {
                work.use(1 + clause.literals.size());
                bool satisfied = false;
                for (int lit : clause.literals) {
                    if (valid(literal_index(s, lit)) == (lit > 0)) {
                        satisfied = true;
                        break;
                    }
                }
                if (satisfied) continue;
                Indices movable;
                for (int lit : clause.literals) {
                    auto pos = cache.find(literal_index(s, lit));
                    if (pos == cache.end()) continue; // Boolean, fixed on the entire tail.
                    for (size_t v : pos->second.variables) if (mask[v]) movable.insert(v);
                }
                if (!conflict || movable.size() < conflict->size()) conflict = std::move(movable);
                if (conflict->empty()) break;
            }
            if (!conflict) return true;
        }
        // LIFO. Visit deletions outside the objective first, then by index.
        for (bool in_goal : {true, false}) {
            for (auto it = conflict->rbegin(); it != conflict->rend(); ++it) {
                if ((goal.count(*it) != 0) != in_goal) continue;
                work.use(1 + (mask.size() + 63) / 64);
                auto child = mask;
                child[*it] = false;
                if (seen.count(child) == 0) pending.push_back(std::move(child));
            }
        }
    }
    return false; // No witness under this budget. No global conclusion.
}


static OmtUnboundedResult check_trajectory_tail(const ls_solver& s,
                                                const std::vector<__int128_t>& previous,
                                                const std::vector<__int128_t>& supplied_base,
                                                double seconds, std::optional<unsigned> restorations,
                                                bool search_masks = false) {
    OmtUnboundedResult result;
    result.direction_backend = "polynomial_trajectory";
    if (!std::isfinite(seconds) || !(seconds > 0)) { result.status = "budget"; return result; }
    Budget budget(seconds);
    TrajectoryWork work{budget};
    try {
        const size_t count = s._num_vars;
        if (!s.omt_loaded || s._vars.size() < count || supplied_base.size() < count || previous.size() < count ||
            (s.omt_direction != "min" && s.omt_direction != "max")) return result;
        work.use(count);

        std::map<size_t, Polynomial> native_polynomials;
        auto native_polynomial = [&](size_t id) -> const Polynomial& {
            auto [entry, fresh] = native_polynomials.try_emplace(id);
            if (fresh) {
                const auto& atom = s._lits[id];
                entry->second = polynomial(s, atom.key, atom.coff_terms, budget, &work);
            }
            return entry->second;
        };

        std::vector<bool> derived(count, false);
        const auto definitions = (restorations || search_masks) ? std::vector<TrajectoryDefinition>{}
                                              : hard_trajectory_definitions(s, native_polynomials, derived, work);

        work.use(count);
        std::vector<TimePolynomial> coordinates(count), prior(count);
        std::vector<Integer> base(count), differences(count);
        Integer divisor = 0;
        for (size_t v = 0; v < count; ++v) {
            work.use();
            if (!s._vars[v].is_nia && ((supplied_base[v] != 1 && supplied_base[v] != -1) ||
                                     (previous[v] != 1 && previous[v] != -1))) return result;
            base[v] = integer(supplied_base[v]);
            if (previous[v] != 0) prior[v].push_back(integer(previous[v]));
            if (!s._vars[v].is_nia || derived[v]) continue;
            differences[v] = base[v] - at_zero(prior[v]);
            mpz_gcd(divisor.get_mpz_t(), divisor.get_mpz_t(), differences[v].get_mpz_t());
        }
        if (divisor == 0) return result;
        const auto source_objective = polynomial(s, s.omt_objective_constant, s.omt_objective_terms, budget, &work);
        std::vector<bool> active(count, !restorations);
        if (restorations) {
            for (const auto& term : source_objective) {
                work.use(term.first.size() + 1);
                for (const auto& factor : term.first) active[factor.first] = true;
            }
        }
        for (unsigned round = 0; ; ++round) {
            for (size_t v = 0; v < count; ++v) {
                work.use();
                if (derived[v]) continue;
                if (active[v] && differences[v] != 0) coordinates[v] = {base[v], Integer(differences[v] / divisor)};
                else if (base[v] != 0) coordinates[v] = {base[v]};
            }
            lift_trajectory_definitions(definitions, derived, base, coordinates, work);
            if (search_masks) {
                result.direction_backend = "mask_trajectory";
                if (!select_displacement_mask(s, source_objective, base, coordinates, native_polynomial, work))
                    return result;
            }

            const auto objective = substitute_trajectory(source_objective, coordinates, work);
            const auto prior_objective = substitute_trajectory(source_objective, prior, work);
            const bool maximize = s.omt_direction == "max";
            if (objective.size() < 2 || (maximize ? objective.back() <= 0 : objective.back() >= 0) ||
                (maximize ? objective.front() <= at_zero(prior_objective) : objective.front() >= at_zero(prior_objective)))
                return result;

            struct EvaluatedAtom {
                bool at_previous = false;
                bool at_base = false;
                bool eventual = false;
                Integer cutoff = 0;
            };
            std::map<size_t, EvaluatedAtom> evaluated;
            std::set<int> witnesses;
            std::set<size_t> restore;
            Integer start = 0;
            for (const auto& clause : s._clauses) {
                work.use();
                bool previous_satisfied = false, base_satisfied = false;
                int witness = 0;
                Integer witness_start = 0;
                for (int signed_id : clause.literals) {
                    work.use();
                    const size_t id = literal_index(s, signed_id);
                    auto [entry, fresh] = evaluated.try_emplace(id);
                    auto& values = entry->second;
                    if (fresh) {
                        const auto& atom = s._lits[id];
                        if (atom.is_nia_lit) {
                            const auto& source = native_polynomial(id);
                            const auto earlier = substitute_trajectory(source, prior, work);
                            const auto along = substitute_trajectory(source, coordinates, work);
                            values.at_previous = atom.is_equal ? earlier.empty() : at_zero(earlier) <= 0;
                            values.at_base = atom.is_equal ? at_zero(along) == 0 : at_zero(along) <= 0;
                            values.eventual = atom.is_equal ? along.empty() : along.empty() || along.back() < 0;
                            values.cutoff = eventual_cutoff(along);
                        } else {
                            const size_t v = boolean_index(s, atom);
                            values.at_previous = at_zero(prior[v]) == 1;
                            values.at_base = values.eventual = base[v] == 1;
                        }
                    }

                    const bool positive = signed_id > 0;
                    previous_satisfied |= values.at_previous == positive;
                    base_satisfied |= values.at_base == positive;
                    if (values.eventual == positive && (!witness || values.cutoff < witness_start)) {
                        witness = signed_id;
                        witness_start = values.cutoff;
                    }
                }
                if (!previous_satisfied || !base_satisfied) return result;
                if (!witness) {
                    if (!restorations || round >= *restorations) return result;
                    // If a clause is false on this tail, every successful extension
                    // of the current support must change some coordinate it uses.
                    // Restore those recorded displacements, then recheck all clauses.
                    bool repairable = false;
                    for (int signed_id : clause.literals) {
                        work.use();
                        const size_t id = literal_index(s, signed_id);
                        if (!s._lits[id].is_nia_lit) continue;
                        for (const auto& term : native_polynomial(id)) {
                            work.use(term.first.size() + 1);
                            for (const auto& factor : term.first) {
                                const size_t v = factor.first;
                                if (!active[v] && differences[v] != 0) {
                                    restore.insert(v);
                                    repairable = true;
                                }
                            }
                        }
                    }
                    if (!repairable) return result;
                    continue;
                }
                witnesses.insert(witness);
                if (witness_start > start) start = witness_start;
            }

            if (!restore.empty()) {
                for (size_t v : restore) active[v] = true;
                continue;
            }
            if (restorations)
                result.direction_backend = round ? "restored_trajectory" : "projected_trajectory";
            auto json = trajectory_certificate(base, coordinates, start, witnesses, objective, work);
            budget.check();
            result.certificate_json = std::move(json);
            result.status = "proved";
            result.proved = true;
            break;
        }
    } catch (const Expired&) {
        result.status = "budget";
    } catch (const Unsupported&) {
        // Unsupported and cyclic candidates are conservative misses.
    } catch (...) {
        result.status = "unknown";
    }
    return result;
}

OmtUnboundedResult prove_omt_polynomial_trajectory_ray(const ls_solver& s,
                                                      const std::vector<__int128_t>& previous,
                                                      const std::vector<__int128_t>& base,
                                                      double seconds) {
    return check_trajectory_tail(s, previous, base, seconds, std::nullopt);
}

OmtUnboundedResult prove_omt_mask_trajectory_ray(const ls_solver& s,
                                                const std::vector<__int128_t>& previous,
                                                const std::vector<__int128_t>& base,
                                                double seconds) {
    return check_trajectory_tail(s, previous, base, seconds, std::nullopt, true);
}

OmtUnboundedResult prove_omt_projected_trajectory_ray(const ls_solver& s,
                                                     const std::vector<__int128_t>& previous,
                                                     const std::vector<__int128_t>& base,
                                                     double seconds, unsigned max_restorations) {
    return check_trajectory_tail(s, previous, base, seconds, max_restorations);
}
}
