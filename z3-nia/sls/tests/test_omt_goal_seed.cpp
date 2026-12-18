#include "nia_omt_goal_seed.h"

#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <sstream>
#include <stdexcept>

namespace {
using Assignment = std::vector<__int128_t>;

void require(bool condition, const char* message) {
    if (!condition) throw std::runtime_error(message);
}

void load(nia::ls_solver& solver, const std::string& direction, const std::string& body) {
    std::istringstream input("NIA_LS_OMT 1\nSTATUS ready\nSOURCE -\nORIGINAL_OBJECTIVE 74\nDIRECTION "
                             + direction + '\n' + body + "END\n");
    std::string error;
    if (!solver.load_omt_instance(input, error)) throw std::runtime_error(error);
}

void indirect_objective(const std::string& direction, const Assignment& expected) {
    nia::ls_solver solver;
    load(solver, direction, "VARIABLES 6\n0 I 78\n1 I 79\n2 I 77\n3 I 74\n4 B 62\n5 I 64\n"
         "LITERALS 8\n"
         "1 E -10 2\n1 1 1 1\n3 1 0 1\n"
         "2 E -1 2\n1 1 2 1\n-2 1 1 1\n"
         "3 E -3 2\n1 1 3 1\n-1 1 2 1\n"
         "4 L 1 1\n-1 1 0 1\n"
         "5 L -3 1\n1 1 0 1\n"
         "6 E -1 1\n1 1 0 1\n"
         "7 B 4\n"
         "8 L -99 1\n1 1 5 1\n"
         "CLAUSES 8\n1 1\n1 2\n1 3\n1 4\n1 5\n2 6 7\n1 7\n1 8\n"
         "OBJECTIVE 0 1\n1 1 3 1\n");

    // t = w + 3, w = 2y + 1, y = 10 - 3x. The x = 1 disjunct is optional.
    const Assignment baseline{2, 4, 9, 12, -1, 55};
    const auto original_state = solver._solution;
    const auto result = nia::make_omt_goal_seeds(solver, baseline, 1.0);
    require(!result.candidates.empty(), "indirect objective did not produce a seed");
    require(result.candidates.front() == expected, "seed did not reach the direction-correct objective endpoint");
    const std::vector<size_t> dependency_order{3, 2, 1, 0};
    require(result.variable_order.size() >= dependency_order.size() &&
            std::equal(dependency_order.begin(), dependency_order.end(), result.variable_order.begin()),
            "seed did not walk from the objective through its computed dependencies");
    require(std::find(result.variable_order.begin(), result.variable_order.end(), 5) == result.variable_order.end(),
            "an unrelated variable entered the objective component");
    require(solver._solution == original_state, "seed generation mutated the solver assignment");
}

void signed_integer_bounds() {
    nia::ls_solver solver;
    load(solver, "max", "VARIABLES 1\n0 I 74\nLITERALS 2\n"
         "1 L 2 1\n-3 1 0 1\n"
         "2 L 5 1\n-2 1 0 1\n"
         "CLAUSES 2\n1 1\n1 -2\nOBJECTIVE 0 1\n1 1 0 1\n");
    const auto result = nia::make_omt_goal_seeds(solver, Assignment{0}, 1.0);
    require(!result.candidates.empty() && result.candidates.front() == Assignment{2},
            "a complemented unit inequality lost its exact integer endpoint");
}

void incompatible_endpoint() {
    nia::ls_solver solver;
    load(solver, "min", "VARIABLES 3\n0 I 78\n1 I 79\n2 I 74\nLITERALS 6\n"
         "1 E 0 2\n1 1 0 1\n-1 1 1 1\n"
         "2 E 0 3\n1 1 2 1\n-1 1 0 1\n-1 1 1 1\n"
         "3 L 0 1\n-1 1 0 1\n"
         "4 L 0 1\n-1 1 1 1\n"
         "5 L 1 1\n-1 1 2 1\n"
         "6 L -3 1\n1 1 2 1\n"
         "CLAUSES 6\n1 1\n1 2\n1 3\n1 4\n1 5\n1 6\nOBJECTIVE 0 1\n1 1 2 1\n");
    const auto result = nia::make_omt_goal_seeds(solver, Assignment{0, 0, 0}, 1.0);
    require(!result.candidates.empty() && result.candidates.front() == Assignment{1, 1, 2},
            "an inconsistent endpoint prevented the alternate integer seed");
    for (double allowance : {0.0, -1.0, std::numeric_limits<double>::quiet_NaN(),
                             std::numeric_limits<double>::denorm_min()}) {
        require(nia::make_omt_goal_seeds(solver, Assignment{0, 0, 0}, allowance).candidates.empty(),
                "expired or invalid allowance produced a proposal");
    }
}

void wide_nonlinear_objective() {
    nia::ls_solver solver;
    const __int128_t start = (__int128_t(1) << 100) + 1;
    const std::string first = nia::format_omt_integer(start);
    const std::string last = nia::format_omt_integer(start + 3);
    load(solver, "max", "VARIABLES 1\n0 I 74\nLITERALS 2\n1 L " + first
         + " 1\n-1 1 0 1\n2 L -" + last + " 1\n1 1 0 1\n"
         "CLAUSES 2\n1 1\n1 2\nOBJECTIVE 0 1\n1 1 0 2\n");
    const auto result = nia::make_omt_goal_seeds(solver, Assignment{0}, 1.0);
    require(!result.candidates.empty() && result.candidates.front() == Assignment{start + 3},
            "wide integer endpoint or nonlinear objective score was narrowed to machine precision");
}

} // namespace

int main() {
    try {
        indirect_objective("min", {3, 1, 3, 6, 1, 55});
        indirect_objective("max", {1, 7, 15, 18, 1, 55});
        signed_integer_bounds();
        incompatible_endpoint();
        wide_nonlinear_objective();
        std::cout << "goal-directed seed tests passed\n";
        return EXIT_SUCCESS;
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return EXIT_FAILURE;
    }
}
