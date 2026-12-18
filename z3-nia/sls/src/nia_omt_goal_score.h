#pragma once

#include <algorithm>
#include <array>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <gmpxx.h>
#include <utility>
#include <vector>

namespace nia {

// Search merit for a strict integer target. Changes in this score only select
// moves, and never certify feasible assignments or objective bounds.
class OmtGoalScore {
    double hard_scale_ = 1.0;
    double goal_scale_ = 1.0;
    double goal_pressure_ = 1.0;

    static double log_gap(const mpz_class& gap) {
        if (gap <= 0) return 0;
        if (gap.fits_slong_p()) return std::log1p(gap.get_d());
        long exponent;
        const double fraction = mpz_get_d_2exp(&exponent, gap.get_mpz_t());
        return std::log(fraction) + static_cast<double>(exponent) * std::log(2.0);
    }

    static double track(double previous, double value) {
        return std::max(1.0, previous + (value - previous) / 16.0);
    }

public:
    double merit(uint64_t hard_cost, double residual, const mpz_class& gap) const {
        const double violation = std::log1p(static_cast<double>(hard_cost))
            + 0.25 * std::log1p(std::max(0.0, residual));
        return violation / hard_scale_ + goal_pressure_ * log_gap(gap) / goal_scale_;
    }

    void observe(uint64_t hard_cost, const mpz_class& gap) {
        if (hard_cost) hard_scale_ = track(hard_scale_, std::log1p(static_cast<double>(hard_cost)));
        if (gap > 0) goal_scale_ = track(goal_scale_, log_gap(gap));
    }

    bool stalled_at_feasible_point() {
        if (goal_pressure_ >= 16) return false;
        goal_pressure_ = std::min(16.0, goal_pressure_ * 1.5);
        return true;
    }

    void stalled_during_repair() {
        goal_pressure_ = std::max(0.5, goal_pressure_ * 0.75);
    }

    void tightened(const mpz_class& improvement) {
        goal_pressure_ = 1.0 + (goal_pressure_ - 1.0) / 2.0;
        goal_scale_ = track(1.0, log_gap(improvement));
    }
};

// Rejections are scoped to the current validated incumbent. The recorded
// clauses describe entry into a repair episode, so a penalty is only heuristic.
class OmtGoalEscapeHistory {
public:
    using ClauseChanges = std::vector<std::pair<std::size_t, int>>;

private:
    struct Pattern {
        std::array<std::size_t, 16> clauses{};
        std::size_t size = 0;

        bool operator==(const Pattern& other) const {
            return size == other.size && std::equal(clauses.begin(), clauses.begin() + size, other.clauses.begin());
        }
    };

    Pattern active_;
    std::array<Pattern, 16> failures_{};
    std::size_t used_ = 0;
    std::size_t next_ = 0;

    static Pattern broken_clauses(const ClauseChanges& changes) {
        Pattern result;
        for (const auto& [clause, witnesses] : changes) {
            if (witnesses) continue;
            if (result.size == result.clauses.size()) return {};
            result.clauses[result.size++] = clause;
        }
        std::sort(result.clauses.begin(), result.clauses.begin() + result.size);
        return result;
    }

public:
    void entered(const ClauseChanges& changes) { active_ = broken_clauses(changes); }

    bool failed() {
        if (!active_.size) return false;
        failures_[next_] = active_;
        next_ = (next_ + 1) % failures_.size();
        used_ = std::min(used_ + 1, failures_.size());
        active_.size = 0;
        return true;
    }

    double penalty(const ClauseChanges& changes) const {
        if (!used_) return 0;
        const auto pattern = broken_clauses(changes);
        if (!pattern.size) return 0;
        return 0.5 * std::log1p(std::count(failures_.begin(), failures_.begin() + used_, pattern));
    }

    void clear() {
        active_.size = 0;
        used_ = 0;
        next_ = 0;
    }
};

}
