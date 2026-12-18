#include "../src/nia_omt_step_domains.h"

#include <cstdlib>
#include <iostream>
#include <sstream>
#include <string>

namespace {
using Assignment = std::vector<__int128_t>;
using Move = std::vector<std::pair<size_t, __int128_t>>;

void check(bool condition, const std::string& message) {
    if (condition) return;
    std::cerr << message << '\n';
    std::exit(1);
}

struct Fixture {
    nia::ls_solver solver{31, 0, true};

    Fixture(const std::string& sorts, const std::vector<std::string>& literals,
            const std::vector<std::vector<int>>& clauses, const std::string& direction,
            const std::string& objective) {
        std::ostringstream description;
        description << "NIA_LS_OMT 1\nSTATUS ready\nSOURCE -\nORIGINAL_OBJECTIVE 61\n"
                    << "DIRECTION " << direction << "\nVARIABLES " << sorts.size() << '\n';
        for (size_t v = 0; v < sorts.size(); ++v)
            description << v << ' ' << sorts[v] << " 6" << (1 + v) << '\n';
        description << "LITERALS " << literals.size() << '\n';
        for (size_t i = 0; i < literals.size(); ++i) description << i + 1 << ' ' << literals[i] << '\n';
        description << "CLAUSES " << clauses.size() << '\n';
        for (const auto& clause : clauses) {
            description << clause.size();
            for (int literal : clause) description << ' ' << literal;
            description << '\n';
        }
        description << "OBJECTIVE " << objective << "\nEND\n";
        std::istringstream input(description.str());
        std::string error;
        const bool loaded = solver.load_omt_instance(input, error);
        check(loaded, "native fixture did not import: " + error);
    }

    std::vector<Move> coordinate(const Assignment& base, const Assignment& lo,
                                 const Assignment& hi, size_t cap = 8) const {
        return nia::omt_step_domain_moves(solver, base, lo, hi, size_t(0), [] { return true; }, cap);
    }
};

Assignment apply_move(const Assignment& base, const Move& move) {
    Assignment result = base;
    for (const auto& [variable, value] : move) result.at(variable) = value;
    return result;
}

void disjunction_and_intersection() {
    // (x <= -4 or x > 4) and x^2 <= 36. The objective vertex x = 2 is in the gap.
    const Fixture problem("I", {"L 4 1 1 1 0 1", "L -4 1 1 1 0 1", "L -36 1 1 1 0 2"},
                          {{1, -2}, {3}}, "min", "4 2 1 1 0 2 -4 1 0 1");
    const Assignment base{-4};
    const auto proposals = problem.coordinate(base, {-100}, {100});
    check(!proposals.empty(), "expected a jump into the other true branch");
    check(apply_move(base, proposals.front()) == Assignment{5},
          "closest feasible point is the far branch's first integer");
    bool found_other_endpoint = false;
    for (const auto& move : proposals) {
        const auto x = apply_move(base, move)[0];
        check((x <= -4 || x > 4) && x * x <= 36, "all moves preserve both clauses");
        found_other_endpoint |= x == 6;
    }
    check(found_other_endpoint, "the far component ends at the quadratic boundary");
}

void roots_and_negative_steps() {
    const Fixture equality("I", {"E -9 1 1 1 0 2"}, {{1}}, "min", "0 1 1 1 0 1");
    auto proposals = equality.coordinate({3}, {-10}, {10}, 1);
    check(!proposals.empty() && apply_move({3}, proposals.front()) == Assignment{-3},
          "an equality can admit two disconnected integer points and a negative jump");

    const Fixture signed_literals("I", {"E -1 1 1 1 0 2",
                                        "L -10 2 2 1 0 2 1 1 0 1"},
                                   {{-1}, {2}}, "min", "0 1 1 1 0 1");
    proposals = signed_literals.coordinate({2}, {-100}, {100});
    check(!proposals.empty() && apply_move({2}, proposals.front()) == Assignment{-2},
          "an exact half-integer root must round inward across a negative step");
    for (const auto& move : proposals) {
        const auto x = apply_move({2}, move)[0];
        check(x * x != 1, "negated equality removes both integral roots");
    }

    const Fixture irrational("I", {"L -7 1 3 1 0 2"}, {{1}}, "min", "0 1 1 1 0 1");
    proposals = irrational.coordinate({1}, {-10}, {10}, 1);
    check(!proposals.empty() && apply_move({1}, proposals.front()) == Assignment{-1},
          "the non-square discriminant must preserve the exact integer interval");
}

void stationary_and_concavity() {
    const Fixture stationary("I", {}, {}, "min", "81 2 1 1 0 2 -18 1 0 1");
    auto proposals = stationary.coordinate({20}, {-100}, {100}, 1);
    check(!proposals.empty() && apply_move({20}, proposals.front()) == Assignment{9},
          "an interior integer stationary point must outrank the endpoints and finite probes");

    const Fixture concave("I", {"L 4 1 -1 1 0 2"}, {{1}}, "min", "0 1 1 1 0 2");
    proposals = concave.coordinate({4}, {-10}, {10});
    check(!proposals.empty(), "expected an improving boundary in the concave safe set");
    check(apply_move({4}, proposals.front())[0] * apply_move({4}, proposals.front())[0] == 4,
          "the concave inequality keeps both outer intervals and excludes the center");
}

void coupled_direction_and_incumbent_edge() {
    const Fixture problem("II", {"E -10 2 1 1 0 1 1 1 1 1"}, {{1}},
                          "min", "0 2 1 1 0 2 1 1 1 2");
    const Assignment base{10, 0}, lower{0, 0}, upper{10, 10};
    check(problem.coordinate(base, lower, upper).empty(), "a single coordinate cannot leave the incumbent");
    const auto proposals = nia::omt_step_domain_moves(problem.solver, base, lower, upper,
        Move{{0, -1}, {1, 1}}, [] { return true; }, 1);
    check(!proposals.empty() && apply_move(base, proposals.front()) == Assignment{5, 5},
          "a supplied coupled direction must preserve the equality and reach the stationary point");

    const Fixture at_bound("I", {"L -10 1 1 1 0 1"}, {{1}}, "max", "0 1 1 1 0 1");
    check(at_bound.coordinate({10}, {-100}, {100}).empty(), "the optimal bounded incumbent has no improving move");
    const Fixture invalid_origin("I", {"L -10 1 1 1 0 1"}, {{1}}, "min", "0 1 1 1 0 1");
    check(invalid_origin.coordinate({11}, {-100}, {100}).empty(),
          "the neighborhood abstains when a supported clause refutes the incumbent");
    check(nia::omt_step_domain_moves(at_bound.solver, {0}, {-100}, {100}, size_t(0),
                                    [] { return false; }).empty(), "canceled calls must abstain");
}

void directions_from_feasible_history() {
    const Fixture problem("IBI", {}, {}, "max", "0 1 1 1 0 1");
    const __int128_t largest = static_cast<__int128_t>((__uint128_t(1) << 127) - 1);
    const __int128_t smallest = -largest - 1;
    check(nia::omt_step_domain_direction(problem.solver, {smallest, -1, largest},
                                         {largest, 1, smallest}) == Move{{0, 1}, {2, -1}},
          "normalize the integer displacement before narrowing and leave Boolean values fixed");
    check(nia::omt_step_domain_direction(problem.solver, {0, 1, 0}, {0, -1, 0}).empty(),
          "a Boolean-only change supplies no arithmetic step direction");
    check(nia::omt_step_domain_direction(problem.solver, {smallest, -1, 0},
                                         {largest, -1, 1}).empty(),
          "discard an unrepresentable primitive direction");
}

void guard_switches_and_steps_are_joint_moves() {
    // b gives x <= 1, while not b activates the distant x >= 100 branch.
    const auto atoms = std::vector<std::string>{"L -1 1 1 1 0 1", "L 100 1 -1 1 0 1", "B 1"};
    const Fixture problem("IB", atoms, {{1, -3}, {2, 3}}, "max", "0 1 1 1 0 1");
    const Assignment base{1, 1}, lo{0, -1}, hi{200, 1};
    check(problem.coordinate(base, lo, hi).empty(), "keeping b true stops improvement on that side");
    const auto coupled = nia::omt_step_domain_moves(problem.solver, base, lo, hi, Move{{0, 1}},
                                                    [] { return true; }, 1, size_t(1));
    check(!coupled.empty() && apply_move(base, coupled.front()) == Assignment{200, -1},
          "the new Boolean branch and its exact best integer step must be selected together");

    const Fixture pinned("IB", atoms, {{1, -3}, {2, 3}, {3}}, "max", "0 1 1 1 0 1");
    check(nia::omt_step_domain_moves(pinned.solver, base, lo, hi, Move{{0, 1}},
                                   [] { return true; }, 1, size_t(1)).empty(),
          "a clause involving only the flipped guard must still be satisfied");
}

void unsupported_and_open() {
    const Fixture guarded("IB", {"E 0 1 1 1 0 3", "B 1"}, {{1, 2}},
                          "max", "0 1 1 1 0 1");
    const auto proposals = guarded.coordinate({0, 1}, {-5, -1}, {5, 1}, 1);
    check(!proposals.empty() && apply_move({0, 1}, proposals.front()) == Assignment{5, 1},
          "a stable true Boolean witness covers an unsupported arithmetic disjunct");
    check(guarded.coordinate({0, -1}, {-5, -1}, {5, 1}).empty(),
          "the neighborhood needs a supported witness when a clause contains a cubic");

    const Fixture alternate("I", {"E 0 1 1 1 0 3", "L 5 1 -1 1 0 1"}, {{1, 2}},
                            "max", "0 1 1 1 0 1");
    const auto crossing = alternate.coordinate({0}, {-10}, {10}, 1);
    check(!crossing.empty() && apply_move({0}, crossing.front()) == Assignment{10},
          "a supported destination branch can replace an unsupported incumbent witness");

    const Fixture open("I", {}, {}, "max", "0 1 1 1 0 1");
    const __int128_t native_max = static_cast<__int128_t>((__uint128_t(1) << 127) - 1);
    const auto finite = open.coordinate({0}, {-native_max - 1}, {native_max}, 1);
    check(!finite.empty() && apply_move({0}, finite.front())[0] > 1 &&
          apply_move({0}, finite.front())[0] < native_max,
          "an open improving side generates progress at a finite scale");
}

void intervals_match_direct_evaluation() {
    using namespace nia::omt_step_domain_detail;
    const std::function<bool()> permit = [] { return true; };
    Budget budget(permit);
    auto contains = [](const Domain& domain, int value) {
        return std::any_of(domain.begin(), domain.end(),
                           [&](const Interval& interval) { return interval.contains(Int(value)); });
    };
    for (int a = -4; a <= 4; ++a) {
        for (int b = -4; b <= 4; ++b) {
            for (int c = -4; c <= 4; ++c) {
                const Polynomial polynomial{Int(c), Int(b), Int(a)};
                const auto nonpos = nonpositive(polynomial, budget);
                const auto eq = zeros(polynomial);
                const auto pos = complement(nonpos, budget);
                const auto ne = complement(eq, budget);
                for (int t = -8; t <= 8; ++t) {
                    const int p = a * t * t + b * t + c;
                    check(contains(nonpos, t) == (p <= 0) && contains(pos, t) == (p > 0),
                          "signed inequality intervals must match direct integer evaluation");
                    check(contains(eq, t) == (p == 0) && contains(ne, t) == (p != 0),
                          "signed equality intervals must match direct integer evaluation");
                }
            }
        }
    }
}
}

int main() {
    disjunction_and_intersection();
    roots_and_negative_steps();
    stationary_and_concavity();
    coupled_direction_and_incumbent_edge();
    directions_from_feasible_history();
    guard_switches_and_steps_are_joint_moves();
    unsupported_and_open();
    intervals_match_direct_evaluation();
    std::cout << "step domain tests passed\n";
}
