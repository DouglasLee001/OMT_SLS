#pragma once

#include <algorithm>
#include <array>
#include <cmath>
#include <cstddef>
#include <optional>

namespace nia::omt_operator_bandit {

enum class Arm { scalar, domain, affine };
enum class Context { improving, plateau, repair };
enum class Policy { round_robin, windowed_ucb };

inline constexpr std::size_t arm_count = 3;
using Mask = std::array<bool, arm_count>;
inline constexpr Mask all_arms{true, true, true};

inline constexpr std::size_t arm_index(Arm arm) noexcept {
    return static_cast<std::size_t>(arm);
}

struct Observation {
    bool accepted_improvement = false;
    bool feasible_opportunity = false;
    double repair_progress = 0;
    double cost = 0;
};

// The caller supplies measured cost in a fixed unit and normalizes repair
// progress to [0, 1]. Acceptance and opportunity refer to feasible points.
inline double reward(Context context, const Observation& observation) noexcept {
    if (!std::isfinite(observation.cost) || observation.cost < 0) return 0;
    double credit = 0;
    if (observation.accepted_improvement) credit = 1;
    else if (observation.feasible_opportunity) credit = .25;
    else if (context == Context::repair && std::isfinite(observation.repair_progress))
        credit = .5 * std::clamp(observation.repair_progress, 0., 1.);
    return credit / (1. + observation.cost);
}

class Selector {
public:
    explicit Selector(Policy policy = Policy::round_robin) noexcept : policy_(policy) {}

    std::optional<Arm> select(Context context, const Mask& available = all_arms) noexcept {
        auto& state = contexts_[static_cast<std::size_t>(context)];
        struct Statistics {
            std::size_t trials = 0;
            double total_reward = 0;
        };
        std::array<Statistics, arm_count> statistics{};
        double exploration = 0;
        if (policy_ == Policy::windowed_ucb && state.samples) {
            const auto first = (state.next_sample + window_size - state.samples) % window_size;
            for (std::size_t i = 0; i < state.samples; ++i) {
                const auto& sample = state.history[(first + i) % window_size];
                auto& arm = statistics[arm_index(sample.arm)];
                ++arm.trials;
                arm.total_reward += sample.reward;
            }
            exploration = 2. * std::log(1. + state.samples);
        }

        std::size_t choice = arm_count;
        double best_score = 0;
        for (std::size_t offset = 0; offset < arm_count; ++offset) {
            const auto i = (state.next_arm + offset) % arm_count;
            if (!available[i]) continue;
            const auto& arm = statistics[i];
            if (policy_ == Policy::round_robin || arm.trials == 0) {
                choice = i;
                break;
            }
            const double score = arm.total_reward / arm.trials + std::sqrt(exploration / arm.trials);
            if (choice == arm_count || score > best_score) {
                choice = i;
                best_score = score;
            }
        }
        if (choice == arm_count) return std::nullopt;
        state.next_arm = (choice + 1) % arm_count;
        return static_cast<Arm>(choice);
    }

    // Record one observation after an executed trial, including a miss.
    void observe(Context context, Arm arm, const Observation& observation) noexcept {
        if (policy_ == Policy::round_robin) return;
        auto& state = contexts_[static_cast<std::size_t>(context)];
        state.history[state.next_sample] = {arm, reward(context, observation)};
        state.next_sample = (state.next_sample + 1) % window_size;
        state.samples = std::min(state.samples + 1, window_size);
    }

    // Retain only the latest arm-count trials per context when the objective
    // bound changes. Scheduling cursors stay in their current positions.
    void bound_changed() noexcept {
        for (auto& state : contexts_) state.samples = std::min(state.samples, arm_count);
    }

private:
    static constexpr std::size_t window_size = 32;

    struct Sample {
        Arm arm = Arm::scalar;
        double reward = 0;
    };

    struct State {
        std::array<Sample, window_size> history{};
        std::size_t samples = 0;
        std::size_t next_sample = 0;
        std::size_t next_arm = 0;
    };

    Policy policy_;
    std::array<State, 3> contexts_{};
};

}
