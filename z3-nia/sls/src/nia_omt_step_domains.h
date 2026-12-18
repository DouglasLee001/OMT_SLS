#pragma once

#include "nia_ls.h"
#include "nia_omt_direction_sls.h"
#include "nia_omt_input.h"
#include <algorithm>
#include <array>
#include <cstdlib>
#include <functional>
#include <map>
#include <optional>
#include <set>
#include <utility>
#include <vector>

namespace nia {
namespace omt_step_domain_detail {

using Int = mpz_class;
using Assignment = std::vector<__int128_t>;
using Move = std::vector<std::pair<size_t, __int128_t>>;
using Direction = std::map<size_t, Int>;
using Polynomial = std::array<Int, 3>;
using direction_sls::detail::ceil_div;
using direction_sls::detail::floor_div;

constexpr size_t max_work = 32768;
constexpr size_t max_intervals = 128;
constexpr size_t max_power_bits = 4096;
constexpr size_t max_coordinates = 12;
constexpr size_t max_proposals = 32;

struct Expired {};

class Budget {
    const std::function<bool()>& available;
    const size_t limit;
    size_t work = 0;
public:
    explicit Budget(const std::function<bool()>& permit, size_t work_limit = max_work)
        : available(permit), limit(work_limit) {}
    void check() const {
        if (available && !available()) throw Expired{};
    }
    void step() {
        if (++work > limit) throw Expired{};
        if ((work % 32) == 0) check();
    }
};

inline Int integer(__int128_t value) {
    return Int(format_omt_integer(value), 10);
}

struct Interval {
    std::optional<Int> lower, upper;

    bool empty() const { return lower && upper && *lower > *upper; }
    bool whole() const { return !lower && !upper; }
    bool contains(const Int& value) const {
        return (!lower || *lower <= value) && (!upper || value <= *upper);
    }
};
using Domain = std::vector<Interval>;

inline Interval overlap(Interval a, const Interval& b) {
    if (b.lower && (!a.lower || *a.lower < *b.lower)) a.lower = b.lower;
    if (b.upper && (!a.upper || *b.upper < *a.upper)) a.upper = b.upper;
    return a;
}

inline Domain normalize(Domain intervals, Budget& budget) {
    std::sort(intervals.begin(), intervals.end(), [](const Interval& a, const Interval& b) {
        return b.lower && (!a.lower || *a.lower < *b.lower);
    });
    Domain result;
    for (auto& interval : intervals) {
        budget.step();
        if (interval.empty()) continue;
        if (result.empty() || (result.back().upper && interval.lower &&
                               *result.back().upper + 1 < *interval.lower)) {
            result.push_back(std::move(interval));
            if (result.size() > max_intervals) throw Expired{};
        } else if (result.back().upper && (!interval.upper || *interval.upper > *result.back().upper)) {
            result.back().upper = std::move(interval.upper);
        }
    }
    return result;
}

inline Domain intersect(const Domain& a, const Domain& b, Budget& budget) {
    Domain result;
    size_t i = 0, j = 0;
    while (i < a.size() && j < b.size()) {
        budget.step();
        auto common = overlap(a[i], b[j]);
        if (!common.empty()) {
            result.push_back(std::move(common));
            if (result.size() > max_intervals) throw Expired{};
        }
        if (!b[j].upper || (a[i].upper && *a[i].upper <= *b[j].upper)) ++i;
        else ++j;
    }
    return result;
}

inline Domain complement(const Domain& covered, Budget& budget) {
    Domain result;
    std::optional<Int> next;
    for (const auto& interval : covered) {
        budget.step();
        if (interval.lower) result.push_back({next, Int(*interval.lower - 1)});
        if (!interval.upper) return result;
        next = Int(*interval.upper + 1);
    }
    result.push_back({next, std::nullopt});
    return result;
}

inline Domain zeros(const Polynomial& p) {
    const auto& [c, b, a] = p;
    if (a == 0 && b == 0) return c == 0 ? Domain{Interval{}} : Domain{};
    if (a == 0) {
        if (!mpz_divisible_p(c.get_mpz_t(), b.get_mpz_t())) return {};
        const Int root = -c / b;
        return {{root, root}};
    }
    const Int discriminant = b * b - 4 * a * c;
    if (discriminant < 0) return {};
    Int square_root, remainder;
    mpz_sqrtrem(square_root.get_mpz_t(), remainder.get_mpz_t(), discriminant.get_mpz_t());
    if (remainder != 0) return {};
    const Int denominator = 2 * a;
    Domain result;
    for (int sign : {-1, 1}) {
        const Int numerator = -b + sign * square_root;
        if (mpz_divisible_p(numerator.get_mpz_t(), denominator.get_mpz_t())) {
            const Int root = numerator / denominator;
            if (result.empty() || result.front().lower != root) result.push_back({root, root});
        }
    }
    if (result.size() == 2 && *result[1].lower < *result[0].lower) std::swap(result[0], result[1]);
    if (result.size() == 2 && *result[0].upper + 1 == *result[1].lower) {
        result[0].upper = result[1].upper;
        result.pop_back();
    }
    return result;
}

inline Domain nonpositive(const Polynomial& p, Budget& budget) {
    const auto& [c, b, a] = p;
    if (a == 0) {
        if (b == 0) return c <= 0 ? Domain{Interval{}} : Domain{};
        if (b > 0) return {{std::nullopt, floor_div(-c, b)}};
        return {{ceil_div(-c, b), std::nullopt}};
    }
    // Over integer points, p <= 0 is the complement of 1 - p <= 0.
    if (a < 0) return complement(nonpositive({Int(1 - c), Int(-b), Int(-a)}, budget), budget);
    const Int discriminant = b * b - 4 * a * c;
    if (discriminant < 0) return {};
    Int square_root;
    mpz_sqrt(square_root.get_mpz_t(), discriminant.get_mpz_t());
    // For integral t, (2*a*t+b)^2 <= discriminant is exact with floor sqrt.
    const Int denominator = 2 * a;
    Interval result{ceil_div(-square_root - b, denominator), floor_div(square_root - b, denominator)};
    if (result.empty()) return {};
    return {std::move(result)};
}

class LinePolynomials {
    const ls_solver& solver;
    const Assignment& base;
    const Direction& direction;
    Budget& budget;
    std::map<int, std::optional<Polynomial>> monomials;

    std::optional<Polynomial> substitute(const term& native) {
        for (const auto& factor : native.var_epxs) {
            budget.step();
            if (base[factor.var_index] == 0 && !direction.count(factor.var_index)) return Polynomial{};
        }
        Polynomial image{Int(1), Int(0), Int(0)};
        size_t degree = 0;
        for (const auto& factor : native.var_epxs) {
            budget.step();
            const size_t variable = factor.var_index;
            const Int origin = integer(base[variable]);
            const auto moving = direction.find(variable);
            if (moving != direction.end()) {
                if (degree + size_t(factor.exponent) > 2) return std::nullopt;
                for (int e = 0; e < factor.exponent; ++e) {
                    for (size_t d = ++degree; d > 0; --d)
                        image[d] = image[d] * origin + image[d - 1] * moving->second;
                    image[0] *= origin;
                }
            } else if (origin != 1) {
                Int power;
                if (origin == -1) power = factor.exponent % 2 ? -1 : 1;
                else {
                    const size_t bits = mpz_sizeinbase(origin.get_mpz_t(), 2);
                    if (size_t(factor.exponent) > max_power_bits / bits) return std::nullopt;
                    mpz_pow_ui(power.get_mpz_t(), origin.get_mpz_t(), factor.exponent);
                }
                for (size_t d = 0; d <= degree; ++d) image[d] *= power;
            }
            for (size_t d = 0; d <= degree; ++d)
                if (mpz_sizeinbase(image[d].get_mpz_t(), 2) > max_power_bits) return std::nullopt;
        }
        return image;
    }

public:
    LinePolynomials(const ls_solver& solver, const Assignment& base, const Direction& direction, Budget& budget)
        : solver(solver), base(base), direction(direction), budget(budget) {}

    std::optional<Polynomial> sum(__int128_t constant, const std::vector<coff_term>& terms) {
        Polynomial result{integer(constant), Int(0), Int(0)};
        for (const auto& entry : terms) {
            budget.step();
            if (!entry.coff) continue;
            const auto [slot, fresh] = monomials.try_emplace(entry.term_idx);
            if (fresh) slot->second = substitute(solver._terms[entry.term_idx]);
            if (!slot->second) return std::nullopt;
            const Int coefficient = integer(entry.coff);
            for (size_t i = 0; i < result.size(); ++i) result[i] += coefficient * (*slot->second)[i];
        }
        return result;
    }
};

struct ClauseDomain {
    Domain steps;
    bool complete = true;
};

template<class StepPolynomials>
inline ClauseDomain clause_domain(const ls_solver& solver, const Assignment& base, const clause& hard_clause,
                                   StepPolynomials& polynomials, Budget& budget,
                                   std::optional<size_t> switched_guard) {
    Domain supported;
    bool complete = true;
    for (int id : hard_clause.literals) {
        budget.step();
        const auto& literal = solver._lits[std::abs(id)];
        if (!literal.is_nia_lit) {
            const size_t variable = size_t(literal.delta);
            bool truth = base[variable] > 0;
            if (switched_guard == variable) truth = !truth;
            if (truth == (id > 0)) return {{Interval{}}, true};
            continue;
        }
        const auto polynomial = polynomials.sum(literal.key, literal.coff_terms);
        // A supported witness is enough to retain this interval for the clause.
        if (!polynomial) {
            complete = false;
            continue;
        }
        auto truth = literal.is_equal ? zeros(*polynomial) : nonpositive(*polynomial, budget);
        if (id < 0) truth = complement(truth, budget);
        if (truth.size() == 1 && truth.front().whole()) return {std::move(truth), true};
        for (auto& interval : truth) supported.push_back(std::move(interval));
        if (supported.size() > 2 * max_intervals) supported = normalize(std::move(supported), budget);
    }
    return {normalize(std::move(supported), budget), complete};
}

inline std::vector<std::pair<Int, Int>> improving_steps(const Domain& safe, const Interval& representable,
                                                       const Polynomial& objective, bool minimize, Budget& budget) {
    const auto& [constant, linear, quadratic] = objective;
    std::optional<Int> stationary;
    if (quadratic != 0) stationary = floor_div(-linear, 2 * quadratic);
    std::map<Int, Int> improving;
    for (const auto& interval : safe) {
        const auto available = overlap(interval, representable);
        if (available.empty()) continue;
        auto consider = [&](const Int& step) {
            budget.step();
            if (step == 0 || !available.contains(step)) return;
            Int gain = step * (linear + step * quadratic);
            if (minimize) gain = -gain;
            if (gain > 0) improving.try_emplace(step, std::move(gain));
        };
        const Int near = std::clamp(Int(0), *available.lower, *available.upper);
        consider(near);
        const bool bounded_lower = interval.lower && interval.lower == available.lower;
        const bool bounded_upper = interval.upper && interval.upper == available.upper;
        if (bounded_lower) consider(*available.lower);
        if (bounded_upper) consider(*available.upper);
        if (stationary) {
            consider(*stationary);
            consider(*stationary + 1);
        }
        for (int radius : {1, 2, 16, 256, 4096}) {
            if (!bounded_lower) consider(near - radius);
            if (!bounded_upper) consider(near + radius);
        }
    }
    std::vector<std::pair<Int, Int>> ranked(improving.begin(), improving.end());
    std::sort(ranked.begin(), ranked.end(), [](const auto& a, const auto& b) {
        if (a.second != b.second) return a.second > b.second;
        return abs(a.first) < abs(b.first);
    });
    return ranked;
}

inline std::vector<Move> best_steps(const Domain& safe, const Interval& representable,
                                    const Polynomial& objective, bool minimize, const Direction& direction,
                                    const Assignment& base, size_t cap, Budget& budget) {
    std::vector<Move> proposals;
    for (const auto& [step, gain] : improving_steps(safe, representable, objective, minimize, budget)) {
        budget.step();
        Move move;
        for (const auto& [variable, slope] : direction) {
            const Int value = integer(base[variable]) + slope * step;
            __int128_t native;
            if (!parse_omt_integer(value.get_str(), native)) break;
            move.emplace_back(variable, native);
        }
        if (move.size() != direction.size()) continue;
        proposals.push_back(std::move(move));
        if (proposals.size() == cap) break;
    }
    return proposals;
}

} // namespace omt_step_domain_detail

inline omt_step_domain_detail::Move omt_step_domain_direction(
    const ls_solver& solver, const omt_step_domain_detail::Assignment& previous,
    const omt_step_domain_detail::Assignment& current) {
    using namespace omt_step_domain_detail;
    if (previous.size() != solver._num_vars || current.size() != solver._num_vars) return {};
    std::vector<std::pair<size_t, Int>> displacement;
    Int divisor = 0;
    for (size_t v = 0; v < current.size(); ++v) {
        if (current[v] == previous[v] || !solver._vars[v].is_nia) continue;
        if (displacement.size() == max_coordinates) return {};
        Int delta = integer(current[v]) - integer(previous[v]);
        mpz_gcd(divisor.get_mpz_t(), divisor.get_mpz_t(), delta.get_mpz_t());
        displacement.emplace_back(v, std::move(delta));
    }
    Move direction;
    for (auto& [coordinate, delta] : displacement) {
        delta /= divisor;
        __int128_t stride;
        if (!parse_omt_integer(delta.get_str(), stride)) return {};
        direction.emplace_back(coordinate, stride);
    }
    return direction;
}

// The direction changes arithmetic coordinates and can activate one new Boolean branch.
// These are primal proposals for the caller's complete constraint and objective checks.
inline std::vector<std::vector<std::pair<size_t, __int128_t>>> omt_step_domain_moves(
    const ls_solver& solver, const std::vector<__int128_t>& assignment,
    const std::vector<__int128_t>& lower, const std::vector<__int128_t>& upper,
    const std::vector<std::pair<size_t, __int128_t>>& sparse_direction,
    const std::function<bool()>& in_budget, size_t cap = 8,
    std::optional<size_t> switched_guard = std::nullopt) {
    using namespace omt_step_domain_detail;
    if (!cap || solver.build_unsat || sparse_direction.empty() || sparse_direction.size() > max_coordinates ||
        assignment.size() != solver._num_vars ||
        lower.size() != assignment.size() || upper.size() != assignment.size()) return {};
    Budget budget(in_budget);
    try {
        budget.check();
        const Int native_max = (Int(1) << 127) - 1, native_min = -native_max - 1;
        Interval bounds, representable;
        Direction direction;
        std::set<size_t> affected;
        if (switched_guard) {
            const size_t v = *switched_guard;
            if (v >= assignment.size() || solver._vars[v].is_nia ||
                (assignment[v] != 1 && assignment[v] != -1)) return {};
            const __int128_t flipped = -assignment[v];
            if (flipped < lower[v] || flipped > upper[v]) return {};
            for (int index : solver._vars[v].clause_idxs) {
                budget.step();
                affected.insert(index);
            }
        }
        for (const auto& [coordinate, stride] : sparse_direction) {
            if (coordinate >= assignment.size() || !solver._vars[coordinate].is_nia || stride == 0 ||
                assignment[coordinate] < lower[coordinate] || assignment[coordinate] > upper[coordinate]) return {};
            const Int slope = integer(stride);
            if (!direction.emplace(coordinate, slope).second) return {};
            const Int origin = integer(assignment[coordinate]);
            const Int lo = integer(lower[coordinate]), hi = integer(upper[coordinate]);
            const bool increasing = slope > 0;
            const Int first = ceil_div((increasing ? lo : hi) - origin, slope);
            const Int last = floor_div((increasing ? hi : lo) - origin, slope);
            representable = overlap(representable, {first, last});
            const bool lower_bounded = increasing ? lo > native_min : hi < native_max;
            const bool upper_bounded = increasing ? hi < native_max : lo > native_min;
            bounds = overlap(bounds, {lower_bounded ? std::optional<Int>(first) : std::nullopt,
                                      upper_bounded ? std::optional<Int>(last) : std::nullopt});
            for (int index : solver._vars[coordinate].clause_idxs) {
                budget.step();
                affected.insert(index);
            }
        }
        if (representable.lower == representable.upper) return {};
        LinePolynomials polynomials(solver, assignment, direction, budget);
        const auto objective = polynomials.sum(solver.omt_objective_constant, solver.omt_objective_terms);
        if (!objective || ((*objective)[1] == 0 && (*objective)[2] == 0)) return {};
        Domain safe{bounds};
        for (size_t index : affected) {
            const auto permitted = clause_domain(solver, assignment, solver._clauses[index], polynomials, budget,
                                                  switched_guard);
            if (!switched_guard && permitted.complete && std::none_of(permitted.steps.begin(), permitted.steps.end(),
                                                                     [](const Interval& i) { return i.contains(Int(0)); }))
                return {};
            safe = intersect(safe, permitted.steps, budget);
            if (safe.empty()) return {};
        }
        auto proposals = best_steps(safe, representable, *objective, solver.omt_direction == "min", direction,
                                    assignment, std::min(cap, max_proposals), budget);
        if (switched_guard)
            for (auto& move : proposals) move.emplace_back(*switched_guard, -assignment[*switched_guard]);
        budget.check();
        return proposals;
    } catch (const Expired&) {
        return {};
    }
}

inline std::vector<std::vector<std::pair<size_t, __int128_t>>> omt_step_domain_moves(
    const ls_solver& solver, const std::vector<__int128_t>& assignment,
    const std::vector<__int128_t>& lower, const std::vector<__int128_t>& upper,
    size_t coordinate, const std::function<bool()>& in_budget, size_t cap = 8) {
    return omt_step_domain_moves(solver, assignment, lower, upper,
                                 std::vector<std::pair<size_t, __int128_t>>{{coordinate, 1}}, in_budget, cap);
}

} // namespace nia
