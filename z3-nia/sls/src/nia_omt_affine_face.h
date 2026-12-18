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
namespace omt_affine_face_detail {

using Int = mpz_class;
using Assignment = std::vector<__int128_t>;
using Move = std::vector<std::pair<size_t, __int128_t>>;
using Coefficients = std::map<size_t, Int>;
using direction_sls::detail::ceil_div;
using direction_sls::detail::floor_div;

constexpr size_t max_variables = 10;
constexpr size_t max_equalities = 24;
constexpr size_t max_inequalities = 64;
constexpr size_t max_proposals = 32;
constexpr size_t max_work = 16384;
constexpr size_t max_power_bits = 4096;

struct BudgetExpired {};

class Budget {
    const std::function<bool()>& available;
    size_t work = 0;
public:
    explicit Budget(const std::function<bool()>& permit) : available(permit) {}
    void check() const {
        if (available && !available()) throw BudgetExpired{};
    }
    void step() {
        if (++work > max_work) throw BudgetExpired{};
        if ((work % 32) == 0) check();
    }
};

inline Int integer(__int128_t value) {
    return Int(format_omt_integer(value), 10);
}

struct AffineRow {
    Coefficients coefficients;
    Int residual;
};

// Native NIA polynomials record signed literals as p <= 0 or p = 0.
// Over integers, the negation of p <= 0 is 1 - p <= 0.
inline std::optional<AffineRow> affine_row(const ls_solver& solver, const lit& literal,
                                           bool positive, const Assignment& base, Budget& budget) {
    AffineRow row{{}, integer(literal.key)};
    for (const auto& entry : literal.coff_terms) {
        budget.step();
        if (!entry.coff) continue;
        const auto& factors = solver._terms[entry.term_idx].var_epxs;
        if (factors.empty()) {
            row.residual += integer(entry.coff);
            continue;
        }
        if (factors.size() != 1 || factors.front().exponent != 1) return std::nullopt;
        const size_t coordinate = factors.front().var_index;
        direction_sls::detail::add(row.coefficients, coordinate, integer(entry.coff));
    }
    for (const auto& [coordinate, coefficient] : row.coefficients) {
        budget.step();
        row.residual += coefficient * integer(base[coordinate]);
    }
    if (!positive) {
        row.residual = 1 - row.residual;
        for (auto& [coordinate, coefficient] : row.coefficients) {
            budget.step();
            coefficient = -coefficient;
        }
    }
    return row;
}

struct Face {
    std::vector<size_t> variables;
    std::vector<AffineRow> equalities, inequalities;
};

// Follow unit affine equalities from an objective coordinate. Fixed domain
// variables contribute to the residual and stay outside the direction matrix.
inline bool find_face(const ls_solver& solver, const Assignment& base, const Assignment& lower,
                      const Assignment& upper, size_t seed, Face& face, Budget& budget) {
    std::set<size_t> present{seed};
    std::set<int> seen_literals;
    face.variables.push_back(seed);
    for (size_t i = 0; i < face.variables.size(); ++i) {
        const size_t coordinate = face.variables[i];
        if (base[coordinate] < lower[coordinate] || base[coordinate] > upper[coordinate]) return false;
        for (int index : solver._vars[coordinate].clause_idxs) {
            budget.step();
            const auto& clause = solver._clauses[index];
            if (clause.literals.size() != 1) continue;
            const int id = clause.literals.front();
            if (seen_literals.count(id)) continue;
            const auto& literal = solver._lits[std::abs(id)];
            if (!literal.is_nia_lit || (literal.is_equal && id < 0)) continue;
            auto row = affine_row(solver, literal, id > 0, base, budget);
            if (!row) {
                seen_literals.insert(id);
                continue;
            }
            if (!row->coefficients.count(coordinate)) continue;
            seen_literals.insert(id);
            if (literal.is_equal) {
                if (row->residual != 0 || face.equalities.size() == max_equalities) return false;
                for (const auto& [variable, coefficient] : row->coefficients) {
                    if (lower[variable] == upper[variable] || !present.insert(variable).second) continue;
                    if (face.variables.size() == max_variables) return false;
                    face.variables.push_back(variable);
                }
                face.equalities.push_back(std::move(*row));
            } else {
                if (row->residual > 0 || face.inequalities.size() == max_inequalities) return false;
                face.inequalities.push_back(std::move(*row));
            }
        }
    }
    return face.variables.size() > 1 && !face.equalities.empty();
}

struct Interval {
    Int lower = -(Int(1) << 128), upper = Int(1) << 128;
    bool hard_lower = false, hard_upper = false;

    // Intersect with slope * step <= slack.
    void clip(const Int& slope, const Int& slack, bool hard) {
        if (slope > 0) {
            Int endpoint = floor_div(slack, slope);
            if (endpoint < upper) {
                upper = std::move(endpoint);
                hard_upper = hard;
            } else if (endpoint == upper) hard_upper |= hard;
        } else if (slope < 0) {
            Int endpoint = ceil_div(slack, slope);
            if (endpoint > lower) {
                lower = std::move(endpoint);
                hard_lower = hard;
            } else if (endpoint == lower) hard_lower |= hard;
        }
    }
};

inline Interval step_interval(const Face& face, const Coefficients& direction,
                              const Assignment& base, const Assignment& lower,
                              const Assignment& upper, Budget& budget) {
    const Int max_native = (Int(1) << 127) - 1, min_native = -max_native - 1;
    Interval interval;
    for (const auto& [variable, slope] : direction) {
        const Int origin = integer(base[variable]);
        const Int lo = integer(lower[variable]), hi = integer(upper[variable]);
        interval.clip(slope, hi - origin, hi != max_native);
        interval.clip(-slope, origin - lo, lo != min_native);
    }
    for (const auto& row : face.inequalities) {
        Int slope = 0;
        for (const auto& [variable, coefficient] : row.coefficients) {
            budget.step();
            const auto moving = direction.find(variable);
            if (moving != direction.end()) slope += coefficient * moving->second;
        }
        interval.clip(slope, -row.residual, true);
    }
    return interval;
}

using Polynomial = std::array<Int, 3>;

// Substitute x + step * d into the native objective. Degree above two or
// expensive fixed powers leave the sample points to the caller's exact scorer.
inline std::optional<Polynomial> objective_along(const ls_solver& solver, const Assignment& base,
                                                 const Coefficients& direction, Budget& budget) {
    Polynomial result{};
    for (const auto& entry : solver.omt_objective_terms) {
        budget.step();
        if (!entry.coff) continue;
        Polynomial term{integer(entry.coff), Int(0), Int(0)};
        size_t degree = 0;
        for (const auto& factor : solver._terms[entry.term_idx].var_epxs) {
            budget.step();
            const size_t variable = factor.var_index;
            const Int origin = integer(base[variable]);
            const auto moving = direction.find(variable);
            if (moving == direction.end()) {
                if (origin == 0) {
                    term = {};
                    break;
                }
                if (origin == 1 || origin == -1) {
                    if (origin == -1 && factor.exponent % 2)
                        for (auto& coefficient : term) coefficient = -coefficient;
                    continue;
                }
                const size_t bits = mpz_sizeinbase(origin.get_mpz_t(), 2);
                if (size_t(factor.exponent) > max_power_bits / bits) return std::nullopt;
                Int power;
                mpz_pow_ui(power.get_mpz_t(), origin.get_mpz_t(), factor.exponent);
                for (auto& coefficient : term) coefficient *= power;
            } else {
                if (degree + size_t(factor.exponent) > 2) return std::nullopt;
                for (int power = 0; power < factor.exponent; ++power) {
                    for (size_t p = ++degree; p > 0; --p)
                        term[p] = term[p] * origin + term[p - 1] * moving->second;
                    term[0] *= origin;
                }
            }
            for (const auto& coefficient : term)
                if (mpz_sizeinbase(coefficient.get_mpz_t(), 2) > max_power_bits) return std::nullopt;
        }
        for (size_t p = 1; p < result.size(); ++p) result[p] += term[p];
    }
    return result;
}

struct Proposal {
    Move move;
    std::optional<Int> gain;
};

inline bool higher_gain(const Proposal& left, const Proposal& right) {
    if (!left.gain) return false;
    return !right.gain || *left.gain > *right.gain;
}

inline void propose_steps(const ls_solver& solver, const Face& face, const Coefficients& direction,
                          const Assignment& base, const Assignment& lower, const Assignment& upper,
                          size_t cap, std::vector<Proposal>& proposals, Budget& budget) {
    const auto objective = objective_along(solver, base, direction, budget);
    if (objective && (*objective)[1] == 0 && (*objective)[2] == 0) return;
    const auto interval = step_interval(face, direction, base, lower, upper, budget);
    std::set<Int> steps{-256, -16, -2, -1, 1, 2, 16, 256};
    if (interval.hard_lower) steps.insert(interval.lower);
    if (interval.hard_upper) steps.insert(interval.upper);
    if (objective && (*objective)[2] != 0) {
        const Int floor = floor_div(-(*objective)[1], 2 * (*objective)[2]);
        steps.insert(floor);
        steps.insert(floor + 1);
    }
    for (const auto& step : steps) {
        budget.step();
        if (step == 0 || step < interval.lower || step > interval.upper) continue;
        Proposal proposal;
        if (objective) {
            Int gain = step * ((*objective)[1] + step * (*objective)[2]);
            if (solver.omt_direction == "min") gain = -gain;
            if (gain <= 0) continue;
            proposal.gain = std::move(gain);
        }
        for (const auto& [variable, slope] : direction) {
            const Int value = integer(base[variable]) + step * slope;
            __int128_t native;
            if (!parse_omt_integer(value.get_str(), native)) break;
            proposal.move.emplace_back(variable, native);
        }
        if (proposal.move.size() != direction.size()) continue;
        const auto position = std::upper_bound(proposals.begin(), proposals.end(), proposal, higher_gain);
        if (proposals.size() == cap && position == proposals.end()) continue;
        proposals.insert(position, std::move(proposal));
        if (proposals.size() > cap) proposals.pop_back();
    }
}

} // namespace omt_affine_face_detail

// Generate primal moves from an already feasible point. The caller still
// checks all original constraints and the exact objective before acceptance.
inline std::vector<std::vector<std::pair<size_t, __int128_t>>> omt_affine_face_moves(
    const ls_solver& solver, const std::vector<__int128_t>& assignment,
    const std::vector<__int128_t>& lower, const std::vector<__int128_t>& upper,
    const std::function<bool()>& in_budget, size_t cap = 16) {
    using namespace omt_affine_face_detail;
    if (!cap || solver.build_unsat || assignment.size() != solver._num_vars ||
        lower.size() != assignment.size() || upper.size() != assignment.size()) return {};
    cap = std::min(cap, max_proposals);
    Budget budget(in_budget);
    std::vector<Proposal> proposals;
    try {
        budget.check();
        Coefficients sensitivity;
        for (const auto& entry : solver.omt_objective_terms) {
            budget.step();
            if (!entry.coff) continue;
            const Int weight = abs(integer(entry.coff));
            for (const auto& factor : solver._terms[entry.term_idx].var_epxs) {
                budget.step();
                sensitivity[factor.var_index] += weight * factor.exponent;
            }
        }
        std::vector<size_t> seeds;
        for (const auto& [variable, weight] : sensitivity)
            if (lower[variable] < upper[variable]) seeds.push_back(variable);
        std::stable_sort(seeds.begin(), seeds.end(), [&](size_t first, size_t second) {
            return sensitivity.at(first) > sensitivity.at(second);
        });
        const Int zero = 0;
        auto importance = [&](size_t variable) -> const Int& {
            const auto found = sensitivity.find(variable);
            return found == sensitivity.end() ? zero : found->second;
        };
        std::set<size_t> covered;
        for (size_t seed : seeds) {
            budget.step();
            if (covered.count(seed)) continue;
            Face face;
            const bool eligible = find_face(solver, assignment, lower, upper, seed, face, budget);
            covered.insert(face.variables.begin(), face.variables.end());
            if (!eligible) continue;

            // Pivot less objective-sensitive columns first, leaving the
            // stronger objective coordinates free when the rows permit it.
            std::stable_sort(face.variables.begin(), face.variables.end(), [&](size_t first, size_t second) {
                return importance(first) < importance(second);
            });
            std::vector<direction_sls::detail::LinearRow> rows;
            for (const auto& equality : face.equalities) {
                direction_sls::detail::LinearRow row;
                row.equality = true;
                row.rhs = 0;
                row.origin = rows.size();
                for (size_t column = 0; column < face.variables.size(); ++column) {
                    const auto found = equality.coefficients.find(face.variables[column]);
                    if (found != equality.coefficients.end())
                        row.terms.emplace_back(column, found->second);
                }
                rows.push_back(std::move(row));
            }
            direction_sls::Options options;
            options.checkpoint = [&] { budget.check(); };
            direction_sls::detail::Budget linear_budget(options);
            const auto basis = direction_sls::detail::nullspace(rows, face.variables.size(), linear_budget);
            for (size_t free = 0; free < basis.free_variables.size(); ++free) {
                budget.step();
                Coefficients direction;
                Int divisor = 0;
                bool touches_objective = false;
                for (size_t column = 0; column < face.variables.size(); ++column) {
                    for (const auto& [index, coefficient] : basis.expressions[column]) {
                        if (index != free || coefficient == 0) continue;
                        const size_t variable = face.variables[column];
                        direction.emplace(variable, coefficient);
                        mpz_gcd(divisor.get_mpz_t(), divisor.get_mpz_t(), coefficient.get_mpz_t());
                        touches_objective |= sensitivity.count(variable) != 0;
                    }
                }
                if (direction.size() < 2 || !touches_objective) continue;
                if (divisor > 1)
                    for (auto& [variable, coefficient] : direction) coefficient /= divisor;
                propose_steps(solver, face, direction, assignment, lower, upper, cap, proposals, budget);
            }
        }
        budget.check();
    } catch (const BudgetExpired&) {
        return {};
    } catch (const direction_sls::detail::Expired&) {
        return {};
    } catch (const direction_sls::detail::TooLarge&) {
        return {};
    }
    std::vector<Move> moves;
    moves.reserve(proposals.size());
    for (auto& proposal : proposals) moves.push_back(std::move(proposal.move));
    return moves;
}

} // namespace nia
