#include "../src/nia_omt_affine_face.h"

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
    nia::ls_solver solver{13, 0, true};
    Assignment lower{0, 0, 0, -10};
    Assignment upper{100, 100, 100, 10};

    Fixture(const std::string& extra_literals, const std::string& extra_clauses,
            size_t extra_literal_count, size_t extra_clause_count,
            const std::string& direction, const std::string& objective) {
        std::ostringstream description;
        description << "NIA_LS_OMT 1\nSTATUS ready\nSOURCE -\nORIGINAL_OBJECTIVE 78\n"
                    << "DIRECTION " << direction << "\nVARIABLES 4\n"
                    << "0 I 78\n1 I 79\n2 I 7a\n3 I 77\n"
                    << "LITERALS " << extra_literal_count + 2 << '\n'
                    << "1 E -10 3 1 1 0 1 1 1 1 1 1 1 2 1\n"
                    << "2 E 0 2 1 1 1 1 -2 1 2 1\n"
                    << extra_literals << "CLAUSES " << extra_clause_count + 2 << "\n"
                    << "1 1\n1 2\n" << extra_clauses
                    << "OBJECTIVE " << objective << "\nEND\n";
        std::istringstream input(description.str());
        std::string error;
        const bool loaded = solver.load_omt_instance(input, error);
        check(loaded, "native fixture did not import: " + error);
    }

    std::vector<Move> propose(const Assignment& base, size_t cap = 16) const {
        return nia::omt_affine_face_moves(solver, base, lower, upper, [] { return true; }, cap);
    }
};

Assignment apply(const Assignment& base, const Move& move) {
    Assignment point = base;
    for (const auto& [coordinate, value] : move) point.at(coordinate) = value;
    return point;
}

void coordinated_endpoint() {
    const Fixture problem("", "", 0, 0, "max", "0 1 1 1 2 1");
    const Assignment base{10, 0, 0, 1};
    const auto moves = problem.propose(base, 1);
    check(moves.size() == 1, "expected an improving coordinated move");
    check(moves.front().size() == 3, "two coordinates cannot preserve both equalities");
    check(apply(base, moves.front()) == Assignment{1, 6, 3, 1},
          "largest feasible integer step must respect the x bound and leave w fixed");
}

void signed_unit_inequality() {
    // With w fixed at 1, -(4 - 2z + w <= 0) restricts z to at most 2.
    const Fixture problem("3 L 4 2 -2 1 2 1 1 1 3 1\n", "1 -3\n", 1, 1,
                          "max", "0 1 1 1 2 1");
    const Assignment base{10, 0, 0, 1};
    const auto moves = problem.propose(base);
    check(!moves.empty(), "expected moves inside the signed unit half-space");
    check(apply(base, moves.front()) == Assignment{4, 4, 2, 1},
          "signed row and nonintegral boundary must clip the step");
    for (const auto& move : moves) {
        const auto point = apply(base, move);
        check(4 - 2 * point[2] + point[3] > 0, "every proposal must preserve the signed row");
    }
}

void quadratic_stationary_point() {
    Fixture problem("", "", 0, 0, "min", "81 2 1 1 2 2 -18 1 2 1");
    problem.lower[0] = -100;
    const Assignment base{-50, 40, 20, 1};
    const auto moves = problem.propose(base, 1);
    check(!moves.empty(), "expected a negative improving step");
    check(apply(base, moves.front()) == Assignment{-17, 18, 9, 1},
          "the integer stationary point is neither a sampled step nor an endpoint");
}

void rational_pivot_and_guarded_row() {
    // The disjunct z = 0 can be bypassed by the second literal.
    const Fixture problem("3 E 0 1 1 1 2 1\n4 L -1 1 -1 1 2 1\n", "2 3 4\n", 2, 1,
                          "max", "0 1 1 1 0 1");
    const Assignment base{1, 6, 3, 1};
    const auto moves = problem.propose(base);
    check(!moves.empty(), "rational elimination must produce integer coupled moves");
    check(apply(base, moves.front()) == Assignment{10, 0, 0, 1},
          "the optimal native move is a multiple of the primitive direction");
    for (const auto& move : moves) {
        const auto point = apply(base, move);
        check((point[0] - base[0]) % 3 == 0 && point[1] == 2 * point[2],
              "a rational pivot requires moving x by a multiple of three");
    }
    check(!problem.propose({7, 2, 1, 1}).empty(),
          "a disjunctive equality does not eliminate directions on other true branches");
}

void rank_and_budget_edges() {
    const Assignment base{10, 0, 0, 1};
    const Fixture full_rank("3 E 0 1 1 1 2 1\n", "1 3\n", 1, 1,
                            "max", "0 1 1 1 2 1");
    check(full_rank.propose(base).empty(), "a full-rank face must have no direction");
    const Fixture dependent("3 E -20 3 2 1 0 1 2 1 1 1 2 1 2 1\n", "1 3\n", 1, 1,
                            "max", "0 1 1 1 2 1");
    check(!dependent.propose(base).empty(), "a redundant equation must not kill the nullspace");
    check(dependent.propose({9, 0, 0, 1}).empty(), "a violated affine equation is not an active face");
    check(dependent.propose(base, 0).empty(), "zero proposal cap must produce no work");
    check(nia::omt_affine_face_moves(dependent.solver, base, dependent.lower, dependent.upper,
                                    [] { return false; }).empty(),
          "expired budget must produce no moves");
    int checks = 0;
    check(nia::omt_affine_face_moves(dependent.solver, base, dependent.lower, dependent.upper,
                                    [&] { return ++checks < 3; }).empty() && checks == 3,
          "face search must respect cancellation during the call");
}
}

int main() {
    coordinated_endpoint();
    signed_unit_inequality();
    quadratic_stationary_point();
    rational_pivot_and_guarded_row();
    rank_and_budget_edges();
    std::cout << "affine face tests passed\n";
}
