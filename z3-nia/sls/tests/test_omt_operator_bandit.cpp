#include "nia_omt_operator_bandit.h"
#include <cmath>
#include <iostream>
#include <limits>
#include <string>

namespace {
using namespace nia::omt_operator_bandit;

int failures = 0;

void check(bool condition, const std::string& message) {
    if (condition) return;
    ++failures;
    std::cerr << "FAIL: " << message << '\n';
}

void cold_exploration_and_masks() {
    Selector selector(Policy::windowed_ucb);
    check(!selector.select(Context::improving, Mask{}), "an empty structural mask selects no operator");
    for (Arm expected : {Arm::scalar, Arm::domain, Arm::affine}) {
        const auto selected = selector.select(Context::improving, all_arms);
        check(selected == expected, "cold exploration follows deterministic native arm order");
        if (selected) selector.observe(Context::improving, *selected, {});
    }

    Selector masked(Policy::windowed_ucb);
    const Mask scalar_affine{true, false, true};
    check(masked.select(Context::plateau, scalar_affine) == Arm::scalar, "the first available cold arm is selected");
    masked.observe(Context::plateau, Arm::scalar, {});
    check(masked.select(Context::plateau, scalar_affine) == Arm::affine, "cold exploration skips the masked domain arm");
    masked.observe(Context::plateau, Arm::affine, {});
    check(masked.select(Context::plateau, all_arms) == Arm::domain, "an arm is explored on its first available trial");
    check(masked.select(Context::repair, Mask{false, false, true}) == Arm::affine,
          "a single structurally available arm is eligible in repair");
}

void round_robin_baseline() {
    Selector baseline(Policy::round_robin);
    for (Arm expected : {Arm::scalar, Arm::domain, Arm::affine, Arm::scalar, Arm::domain, Arm::affine}) {
        check(baseline.select(Context::improving, all_arms) == expected, "baseline rotates independently of observed reward");
        baseline.observe(Context::improving, expected, Observation{expected == Arm::affine, false, 0, 0});
    }
    check(!baseline.select(Context::improving, Mask{}), "unavailable baseline iteration chooses nothing");
    check(baseline.select(Context::improving, Mask{false, true, true}) == Arm::domain, "baseline skips unavailable arms");
    baseline.bound_changed();
    check(baseline.select(Context::improving, all_arms) == Arm::affine, "a bound change preserves baseline rotation");
    check(baseline.select(Context::repair, all_arms) == Arm::scalar, "repair starts its own round-robin rotation");
}

void balanced_trials(Selector& selector, Context context, Arm preferred, unsigned rounds) {
    for (unsigned round = 0; round < rounds; ++round) {
        for (Arm arm : {Arm::scalar, Arm::domain, Arm::affine}) {
            Mask available{};
            available[arm_index(arm)] = true;
            const auto selected = selector.select(context, available);
            check(selected == arm, "the structurally available arm supplies the observation");
            Observation observation;
            if (arm == preferred) {
                if (context == Context::repair) observation.repair_progress = 1;
                else observation.accepted_improvement = true;
            }
            if (selected) selector.observe(context, *selected, observation);
        }
    }
}

void learns_separate_recent_contexts() {
    Selector selector(Policy::windowed_ucb);
    balanced_trials(selector, Context::improving, Arm::domain, 12);
    balanced_trials(selector, Context::plateau, Arm::affine, 12);
    balanced_trials(selector, Context::repair, Arm::scalar, 12);
    check(selector.select(Context::improving, all_arms) == Arm::domain, "improving search learns its own best arm");
    check(selector.select(Context::plateau, all_arms) == Arm::affine, "plateau learns its own best arm");
    check(selector.select(Context::repair, all_arms) == Arm::scalar, "repair learns from normalized repair progress");
    check(selector.select(Context::plateau, Mask{true, true, false}) != Arm::affine,
          "a previously successful arm still obeys a structural mask");

    balanced_trials(selector, Context::improving, Arm::affine, 12);
    check(selector.select(Context::improving, all_arms) == Arm::affine, "the sliding window replaces stale observations");
    check(selector.select(Context::repair, all_arms) == Arm::scalar, "recent improving observations leave repair history independent");
}

void tightening_discards_old_experience() {
    Selector selector(Policy::windowed_ucb);
    balanced_trials(selector, Context::improving, Arm::domain, 8);
    balanced_trials(selector, Context::improving, Arm::affine, 1);
    check(selector.select(Context::improving, all_arms) == Arm::domain, "several recent bounds worth of samples favor the old winner");
    selector.bound_changed();
    check(selector.select(Context::improving, all_arms) == Arm::affine, "the new bound retains only the newest trial batch");
}

void finite_cost_sensitive_reward() {
    const auto accepted = reward(Context::improving, Observation{true, false, 0, 0});
    const auto opportunity = reward(Context::plateau, Observation{false, true, 0, 0});
    const auto cheap_repair = reward(Context::repair, Observation{false, false, .75, 0});
    check(accepted == 1 && opportunity > 0 && opportunity < accepted,
          "feasible incumbent acceptance earns more than a feasible opportunity at equal cost");
    check(cheap_repair > 0 && cheap_repair < accepted && reward(Context::improving, Observation{false, false, .75, 0}) == 0,
          "repair-only progress earns bounded credit in the repair context");
    check(reward(Context::repair, Observation{false, false, .75, 3}) < cheap_repair &&
          reward(Context::plateau, Observation{false, true, 0, 3}) < opportunity &&
          reward(Context::plateau, Observation{true, false, 0, 3}) < accepted,
          "higher measured cost reduces each kind of positive reward");
    const auto infinity = std::numeric_limits<double>::infinity();
    const auto nan = std::numeric_limits<double>::quiet_NaN();
    for (double cost : {0., 1., -1., std::numeric_limits<double>::max(), infinity, nan}) {
        const auto value = reward(Context::improving, Observation{true, false, 0, cost});
        check(std::isfinite(value) && value >= 0 && value <= 1, "even extreme costs yield a finite bounded reward");
    }
    for (double cost : {-1., infinity, nan})
        check(reward(Context::improving, Observation{true, false, 0, cost}) == 0, "invalid cost earns no reward");
    check(reward(Context::repair, Observation{false, false, nan, 0}) == 0 &&
          reward(Context::repair, Observation{false, false, -1, 0}) == 0 &&
          reward(Context::repair, Observation{false, false, 10, 0}) ==
              reward(Context::repair, Observation{false, false, 1, 0}),
          "invalid repair progress earns zero and large progress is capped");
}
}

int main() {
    cold_exploration_and_masks();
    round_robin_baseline();
    learns_separate_recent_contexts();
    tightening_discards_old_experience();
    finite_cost_sensitive_reward();
    if (failures) return 1;
    std::cout << "OMT operator selector checks passed\n";
}
