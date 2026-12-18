#pragma once

#include "nia_ls.h"
#include "nia_omt_legacy_arithmetic.h"

#include <algorithm>
#include <chrono>
#include <cmath>
#include <map>
#include <optional>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace nia {

struct OmtGoalSeedResult {
    std::vector<std::vector<__int128_t>> candidates;
    std::vector<size_t> variable_order;
    unsigned unit_rows = 0;
    std::string reason;
};

namespace omt_goal_seed_detail {

using Integer = mpz_class;
using Assignment = std::vector<__int128_t>;
using Clock = std::chrono::steady_clock;
using omt_legacy_arithmetic::integer;

inline constexpr size_t max_coordinates = 48;
inline constexpr size_t max_clauses = 192;
inline constexpr size_t max_incidence_per_coordinate = 96;
inline constexpr unsigned max_depth = 6;
inline const Integer native_min = -(Integer(1) << 127);
inline const Integer native_max = (Integer(1) << 127) - 1;

struct Stopped { const char* reason; };

struct Budget {
    double seconds;
    Clock::time_point started = Clock::now();
    size_t available_work = 100000;

    void spend(size_t amount = 1) {
        if (std::chrono::duration<double>(Clock::now() - started).count() >= seconds)
            throw Stopped{"goal seed time allowance exhausted"};
        if (amount > available_work) throw Stopped{"goal seed work limit reached"};
        available_work -= amount;
    }
};

struct Domain {
    std::optional<Integer> lower, upper;

    bool fixed() const { return lower && upper && *lower == *upper; }
    bool empty() const { return lower && upper && *lower > *upper; }

    Integer clamp(Integer value) const {
        if (lower && value < *lower) value = *lower;
        if (upper && value > *upper) value = *upper;
        return std::max(native_min, std::min(native_max, value));
    }
};

struct Row {
    Integer constant;
    std::vector<std::pair<size_t, Integer>> coefficients;
};

struct GoalTerm {
    Integer coefficient;
    std::vector<std::pair<size_t, unsigned>> factors;
};

struct Proposal {
    Assignment assignment;
    Integer objective;
};

enum class Preference { objective, midpoint, baseline };

class Search {
public:
    Search(const ls_solver& solver, const Assignment& baseline, Budget& budget)
        : solver_(solver), baseline_(baseline), budget_(budget), minimize_(solver.omt_direction == "min") {}

    bool better(const Integer& left, const Integer& right) const {
        return minimize_ ? left < right : left > right;
    }

    bool prepare(OmtGoalSeedResult& result) {
        collect_objective();
        if (goal_size_ == 0) return false;
        collect_dependencies();
        for (size_t variable : order_) base_values_.push_back(integer(baseline_[variable]));
        forced_booleans_.resize(order_.size());
        for (size_t clause_id : clauses_) {
            if (!collect_unit(clause_id)) return false;
        }
        result.variable_order = order_;
        result.unit_rows = unsigned(rows_.size());
        domains_.resize(order_.size());
        return propagate(domains_);
    }

    std::optional<Proposal> propose(Preference preference) {
        auto domains = domains_;
        for (size_t i = 0; i < order_.size(); ++i) {
            budget_.spend();
            if (!solver_._vars[order_[i]].is_nia || domains[i].fixed()) continue;

            const bool score_values = preference == Preference::objective && i < goal_size_;
            std::optional<std::vector<Domain>> selected;
            Integer best_score;
            for (const auto& value : choices(i, domains[i], preference)) {
                budget_.spend();
                auto trial = domains;
                trial[i] = {value, value};
                if (!propagate(trial)) continue;
                if (!score_values) {
                    selected = std::move(trial);
                    break;
                }
                auto score = objective(trial);
                if (!selected || better(score, best_score)) {
                    best_score = std::move(score);
                    selected = std::move(trial);
                }
            }
            if (!selected) return std::nullopt;
            domains = std::move(*selected);
        }
        if (!propagate(domains)) return std::nullopt;

        budget_.spend(baseline_.size());
        auto candidate = baseline_;
        for (size_t i = 0; i < order_.size(); ++i) {
            const size_t variable = order_[i];
            if (forced_booleans_[i]) candidate[variable] = forced_booleans_[i];
            if (solver_._vars[variable].is_nia &&
                !parse_omt_integer(domains[i].clamp(base_values_[i]).get_str(), candidate[variable]))
                return std::nullopt;
        }
        auto value = objective(domains);
        budget_.spend();
        if (candidate == baseline_) return std::nullopt;
        return Proposal{std::move(candidate), std::move(value)};
    }

private:
    const ls_solver& solver_;
    const Assignment& baseline_;
    Budget& budget_;
    bool minimize_;
    size_t goal_size_ = 0;
    std::vector<size_t> order_, clauses_;
    std::vector<unsigned> depth_;
    std::unordered_map<size_t, size_t> position_;
    std::vector<Integer> base_values_;
    std::vector<int> forced_booleans_;
    std::vector<Row> rows_;
    std::vector<GoalTerm> objective_;
    std::vector<Domain> domains_;

    void discover(size_t variable, unsigned depth) {
        if (order_.size() == max_coordinates) return;
        if (!position_.emplace(variable, order_.size()).second) return;
        order_.push_back(variable);
        depth_.push_back(depth);
    }

    void collect_objective() {
        for (const auto& term : solver_.omt_objective_terms) {
            budget_.spend();
            GoalTerm compiled{integer(term.coff), {}};
            unsigned degree = 0;
            for (const auto& power : solver_._terms[term.term_idx].var_epxs) {
                budget_.spend();
                if (power.exponent < 1 || (degree += unsigned(power.exponent)) > 64)
                    throw Stopped{"goal seed objective degree limit reached"};
                discover(size_t(power.var_index), 0);
                const auto position = position_.find(size_t(power.var_index));
                if (position == position_.end()) throw Stopped{"goal seed objective dimension limit reached"};
                compiled.factors.emplace_back(position->second, unsigned(power.exponent));
            }
            objective_.push_back(std::move(compiled));
        }
        goal_size_ = order_.size();
    }

    void collect_dependencies() {
        std::unordered_set<size_t> visited;
        for (size_t i = 0; i < order_.size() && clauses_.size() < max_clauses; ++i) {
            const auto& incidence = solver_._vars[order_[i]].clause_idxs;
            const auto count = std::min(incidence.size(), max_incidence_per_coordinate);
            for (bool unit : {true, false}) {
                for (size_t n = 0; n < count && clauses_.size() < max_clauses; ++n) {
                    budget_.spend();
                    const size_t clause_id = size_t(incidence[n]);
                    const auto& clause = solver_._clauses[clause_id];
                    if ((clause.literals.size() == 1) != unit || clause.literals.size() > 16 ||
                        !visited.insert(clause_id).second) continue;
                    clauses_.push_back(clause_id);
                    if (depth_[i] >= max_depth) continue;
                    for (int id : clause.literals) {
                        budget_.spend();
                        const auto& literal = solver_._lits[std::abs(id)];
                        if (!literal.is_nia_lit) discover(size_t(literal.delta), depth_[i] + 1);
                        for (const auto& occurrence : literal.var_lit_terms) {
                            budget_.spend();
                            discover(size_t(occurrence.var_idx), depth_[i] + 1);
                        }
                    }
                }
            }
        }
    }

    bool collect_unit(size_t clause_id) {
        budget_.spend();
        const auto& clause = solver_._clauses[clause_id];
        if (clause.literals.size() != 1) return true;
        const int id = clause.literals.front();
        const auto& literal = solver_._lits[std::abs(id)];
        if (!literal.is_nia_lit) {
            const auto position = position_.find(size_t(literal.delta));
            if (position == position_.end()) return true;
            int& assigned = forced_booleans_[position->second];
            const int truth = id > 0 ? 1 : -1;
            if (assigned && assigned != truth) return false;
            assigned = truth;
            return true;
        }
        if (literal.is_equal && id < 0) return true;

        Row row{integer(literal.key), {}};
        std::map<size_t, Integer> coefficients;
        for (const auto& term : literal.coff_terms) {
            budget_.spend();
            const auto& factors = solver_._terms[term.term_idx].var_epxs;
            if (factors.size() != 1 || factors.front().exponent != 1) return true;
            const auto position = position_.find(size_t(factors.front().var_index));
            if (position == position_.end()) return true;
            coefficients[position->second] += integer(term.coff);
        }
        for (const auto& [position, coefficient] : coefficients)
            if (coefficient != 0) row.coefficients.emplace_back(position, coefficient);

        // A negated L atom p > 0 is the integer half-space 1 - p <= 0.
        if (id < 0 || literal.is_equal) {
            Row opposite = row;
            opposite.constant = -row.constant + (id < 0 ? 1 : 0);
            for (auto& entry : opposite.coefficients) entry.second = -entry.second;
            rows_.push_back(std::move(opposite));
        }
        if (id > 0) rows_.push_back(std::move(row));
        return true;
    }

    bool propagate(std::vector<Domain>& domains) {
        for (unsigned round = 0; round < 12; ++round) {
            bool changed = false;
            for (const auto& row : rows_) {
                budget_.spend(1 + row.coefficients.size());
                Integer minimum = row.constant;
                size_t missing = 0;
                for (const auto& [position, coefficient] : row.coefficients) {
                    const auto& endpoint = coefficient > 0 ? domains[position].lower : domains[position].upper;
                    if (!endpoint) ++missing;
                    else minimum += coefficient * *endpoint;
                }
                if (missing > 1) continue;
                if (missing == 0 && minimum > 0) return false;
                for (const auto& [position, coefficient] : row.coefficients) {
                    budget_.spend();
                    auto& domain = domains[position];
                    const auto& endpoint = coefficient > 0 ? domain.lower : domain.upper;
                    if (missing && endpoint) continue;
                    Integer numerator = -minimum;
                    if (endpoint) numerator += coefficient * *endpoint;
                    Integer bound;
                    if (coefficient > 0) {
                        mpz_fdiv_q(bound.get_mpz_t(), numerator.get_mpz_t(), coefficient.get_mpz_t());
                        if (bound < native_min) return false;
                        if (bound <= native_max && (!domain.upper || bound < *domain.upper)) {
                            domain.upper = std::move(bound);
                            changed = true;
                        }
                    } else {
                        mpz_cdiv_q(bound.get_mpz_t(), numerator.get_mpz_t(), coefficient.get_mpz_t());
                        if (bound > native_max) return false;
                        if (bound >= native_min && (!domain.lower || bound > *domain.lower)) {
                            domain.lower = std::move(bound);
                            changed = true;
                        }
                    }
                    if (domain.empty()) return false;
                }
            }
            if (!changed) break;
        }
        return true;
    }

    std::vector<Integer> choices(size_t position, const Domain& domain, Preference preference) const {
        const auto base = domain.clamp(base_values_[position]);
        std::vector<Integer> values;
        auto append = [&](const Integer& value) {
            auto picked = domain.clamp(value);
            if (std::find(values.begin(), values.end(), picked) == values.end()) values.push_back(std::move(picked));
        };
        if (preference == Preference::midpoint && domain.lower && domain.upper)
            append(*domain.lower + (*domain.upper - *domain.lower) / 2);
        append(base);
        if (domain.lower) append(*domain.lower);
        else if (position < goal_size_) append(base - 4);
        if (domain.upper) append(*domain.upper);
        else if (position < goal_size_) append(base + 4);
        if (domain.lower && domain.upper) append(*domain.lower + (*domain.upper - *domain.lower) / 2);
        return values;
    }

    Integer objective(const std::vector<Domain>& domains) {
        Integer value = 0;
        std::vector<Integer> projected;
        for (size_t i = 0; i < goal_size_; ++i) projected.push_back(domains[i].clamp(base_values_[i]));
        for (const auto& term : objective_) {
            budget_.spend(1 + term.factors.size());
            auto product = term.coefficient;
            for (const auto& [position, exponent] : term.factors) {
                Integer factor;
                mpz_pow_ui(factor.get_mpz_t(), projected[position].get_mpz_t(), exponent);
                product *= factor;
            }
            value += product;
        }
        return value;
    }
};

} // namespace omt_goal_seed_detail

// This initialization heuristic leaves the source solver and its bounds intact.
// Incidence determines order. Only unit affine rows narrow trial domains. A
// candidate remains a proposal until the caller validates the full formula.
inline OmtGoalSeedResult make_omt_goal_seeds(const ls_solver& solver,
    const std::vector<__int128_t>& baseline, double allowance) {
    using namespace omt_goal_seed_detail;
    OmtGoalSeedResult result;
    if (!solver.omt_loaded || solver.build_unsat || baseline.size() != solver._vars.size() ||
        !std::isfinite(allowance) || allowance <= 0) return result;

    Budget budget{allowance};
    Search search(solver, baseline, budget);
    std::vector<Proposal> proposals;
    try {
        if (!search.prepare(result)) {
            result.reason = "no consistent objective dependency seed";
            return result;
        }
        for (auto preference : {Preference::objective, Preference::midpoint, Preference::baseline}) {
            auto seed = search.propose(preference);
            if (seed && std::none_of(proposals.begin(), proposals.end(), [&](const Proposal& prior) {
                    return prior.assignment == seed->assignment;
                })) proposals.push_back(std::move(*seed));
        }
    } catch (const Stopped& stop) {
        result.reason = stop.reason;
    }
    std::stable_sort(proposals.begin(), proposals.end(), [&](const Proposal& left, const Proposal& right) {
        return search.better(left.objective, right.objective);
    });
    for (auto& proposal : proposals) result.candidates.push_back(std::move(proposal.assignment));
    return result;
}

} // namespace nia
