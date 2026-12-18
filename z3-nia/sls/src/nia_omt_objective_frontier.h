#pragma once

#include <gmpxx.h>
#include <algorithm>
#include <optional>
#include <stdexcept>
#include <utility>

namespace nia {

// Coordinates here always minimize. The caller negates a maximization
// objective before recording either a feasible value or a proved bound.
class OmtObjectiveFrontier {
    std::optional<mpz_class> upper_;
    std::optional<mpz_class> lower_;
    mpz_class recent_gain_;
    bool scout_ = false;
    bool gap_pending_ = false;

public:
    void check_incumbent(const mpz_class& value) const {
        if (lower_ && value < *lower_)
            throw std::logic_error("a feasible value contradicts a certified objective bound");
    }

    void incumbent(const mpz_class& value) {
        check_incumbent(value);
        if (upper_ && value >= *upper_) return;
        if (upper_) {
            recent_gain_ = *upper_ - value;
            scout_ = recent_gain_ > 1;
        }
        upper_ = value;
        gap_pending_ = true;
    }

    const std::optional<mpz_class>& lower_bound() const { return lower_; }

    bool at_lower_bound() const { return upper_ && lower_ && *upper_ == *lower_; }

    mpz_class search_target() const {
        if (!upper_) throw std::logic_error("objective frontier lacks an incumbent");
        if (!lower_) return *upper_;
        return *lower_ + (*upper_ - *lower_ + 1) / 2;
    }

    mpz_class next_probe() {
        if (!upper_) throw std::logic_error("objective frontier lacks an incumbent");
        if (!std::exchange(scout_, false)) return *upper_;
        if (lower_ && *upper_ - *lower_ <= 1) return *upper_;
        if (lower_) return search_target();
        return *upper_ - 2 * recent_gain_;
    }

    mpz_class next_gap_probe() {
        if (!upper_) throw std::logic_error("objective frontier lacks an incumbent");
        if (!std::exchange(gap_pending_, false)) return *upper_;
        if (lower_) return search_target();
        const mpz_class width = std::clamp(recent_gain_, mpz_class(1), mpz_class(1000000));
        return *upper_ - width;
    }

    // An UNSAT result for f < threshold proves threshold <= optimum.
    // It proves optimality exactly when a matching feasible value is retained.
    bool proved_empty_below(const mpz_class& threshold) {
        if (!upper_ || threshold > *upper_)
            throw std::logic_error("a strict proof contradicts its incumbent");
        if (!lower_ || threshold > *lower_) lower_ = threshold;
        return at_lower_bound();
    }
};

}
