#include "../src/nia_omt_goal_score.h"
#include <cmath>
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
    nia::OmtGoalScore score;
    check(score.merit(1, 0, 0) >= score.merit(0, 0, 1), "initial score favors feasibility");
    check(score.stalled_at_feasible_point(), "the first plateau raises target pressure");
    check(score.merit(1, 0, 0) < score.merit(0, 0, 1), "target pressure can permit a one-clause escape");
    const auto before_repair = score.merit(0, 0, 1);
    score.stalled_during_repair();
    check(score.merit(0, 0, 1) < before_repair, "stalled repair reduces soft goal pressure");
    const auto before_tightening = score.merit(0, 0, 1);
    score.tightened(mpz_class(100));
    check(score.merit(0, 0, 1) < before_tightening, "a better incumbent reduces pressure from the old bound");

    mpz_class huge(1);
    huge <<= 40000;
    const double gap = score.merit(0, 0, huge);
    check(std::isfinite(gap) && score.merit(0, 0, 0) < gap, "arbitrary-size positive objective gaps remain finite");
    const double hard = score.merit(100, 2, 0);
    for (int i = 0; i < 100; ++i) score.observe(100, huge);
    check(score.merit(100, 2, 0) < hard, "rolling hard-violation scale changes with observed local moves");
    check(score.merit(0, 0, huge) < gap, "rolling objective scale changes with observed local moves");

    nia::OmtGoalEscapeHistory history;
    const nia::OmtGoalEscapeHistory::ClauseChanges escape{{5, 0}, {8, 1}, {3, 0}};
    const nia::OmtGoalEscapeHistory::ClauseChanges same_clauses{{3, 0}, {5, 0}, {9, 2}};
    const nia::OmtGoalEscapeHistory::ClauseChanges another_escape{{11, 0}};
    history.entered(escape);
    check(history.penalty(same_clauses) == 0, "an unfinished repair has not failed");
    check(history.failed() && !history.failed(), "a repair failure is recorded once");
    const auto first_penalty = history.penalty(same_clauses);
    check(first_penalty > 0 && history.penalty(another_escape) == 0,
          "penalties follow the broken clause set regardless of its order");
    history.entered(same_clauses);
    check(history.failed() && history.penalty(escape) > first_penalty,
          "repeated failures increase the penalty for that escape");
    for (unsigned count = 0; count < 32; ++count) {
        history.entered(another_escape);
        history.failed();
    }
    check(history.penalty(escape) == 0, "old failures age out of the recent window");
    history.entered(escape);
    history.clear();
    check(history.penalty(another_escape) == 0 && !history.failed(),
          "a new incumbent clears failed and active escape paths");
    return 0;
}
