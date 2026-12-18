#include "../src/nia_omt_objective_frontier.h"
#include <cstdlib>
#include <iostream>

namespace {
void check(bool value, const char* message) {
    if (!value) {
        std::cerr << message << '\n';
        std::exit(1);
    }
}
}

int main() {
    nia::OmtObjectiveFrontier frontier;
    frontier.incumbent(105);
    check(frontier.next_probe() == 105, "the first proof query uses the exact incumbent");
    frontier.incumbent(100);
    const auto stronger = frontier.next_probe();
    check(stronger == 90, "a recent gain of five suggests a ten-unit strict jump");
    check(!frontier.proved_empty_below(stronger), "a deeper UNSAT is a lower bound, not optimality");
    check(frontier.lower_bound() == 90, "the exact integer lower bound is retained");
    check(frontier.next_probe() == 100, "a failed objective jump is followed by the strict incumbent query");
    check(frontier.search_target() == 95, "the trusted interval guides future local search");

    frontier.incumbent(93);
    check(frontier.next_probe() == 92, "later jumps use the proved interval");
    check(!frontier.proved_empty_below(92), "improving the lower bound does not certify a different incumbent");
    check(frontier.search_target() == 93, "a unit interval uses strict improvement of the incumbent");
    check(frontier.proved_empty_below(93), "UNSAT at the incumbent certifies optimality");

    bool contradicted = false;
    try { frontier.incumbent(91); }
    catch (const std::logic_error&) { contradicted = true; }
    check(contradicted, "an accepted model cannot contradict a certified lower bound");

    nia::OmtObjectiveFrontier gap;
    gap.incumbent(100);
    check(gap.next_gap_probe() == 99, "initial gap query reserves exactly one remaining objective value");
    check(!gap.proved_empty_below(99), "the bound below the incumbent only closes the first interval");
    check(gap.next_gap_probe() == 100, "the next query covers the remaining interval");

    nia::OmtObjectiveFrontier with_gain;
    with_gain.incumbent(100);
    with_gain.incumbent(87);
    check(with_gain.next_gap_probe() == 74, "the interval width follows the last verified improvement");
    check(with_gain.next_gap_probe() == 87, "a scout is attempted at most once per incumbent");
    return 0;
}
