#include "nia_ls.h"
#include "nia_omt_incumbent_search.h"
#include "nia_omt_input.h"
#include <cstdlib>
#include <iostream>
#include <limits>
#include <sstream>

namespace {
using nia::OmtIncumbentSearch;
using Assignment = std::vector<__int128_t>;

void require(bool condition, const char* message) {
    if (!condition) {
        std::cerr << message << '\n';
        std::exit(1);
    }
}

void load(nia::ls_solver& solver, const std::string& direction, const std::string& body) {
    std::istringstream in("NIA_LS_OMT 1\nSTATUS ready\nSOURCE -\nORIGINAL_OBJECTIVE 78\nDIRECTION "
                          + direction + "\n" + body + "END\n");
    std::string error;
    if (!solver.load_omt_instance(in, error)) {
        std::cerr << error << '\n';
        std::exit(1);
    }
}

void bilinear_and_boolean(const std::string& direction) {
    nia::ls_solver solver(3, 0, true);
    const std::string y = direction == "min" ? "-10" : "10";
    load(solver, direction,
         "VARIABLES 3\n0 I 78\n1 I 79\n2 B 62\n"
         "LITERALS 7\n"
         "1 L 0 1\n-1 1 0 1\n"
         "2 L -3 1\n1 1 0 1\n"
         "3 L 0 1\n-1 1 1 1\n"
         "4 L -3 1\n1 1 1 1\n"
         "5 E 0 1\n1 2 0 1 1 1\n"
         "6 B 2\n"
         "7 L 1 1\n-1 1 1 1\n"
         "CLAUSES 7\n1 1\n1 2\n1 3\n1 4\n1 5\n2 -6 7\n2 6 -7\n"
         "OBJECTIVE 0 1\n" + y + " 1 1 1\n");
    const Assignment initial{0, 0, -1};
    const Assignment winner{0, 3, 1};
    for (auto method : {OmtIncumbentSearch::direct, OmtIncumbentSearch::affine}) {
        const auto result = nia::seek_omt_incumbent(solver, initial, "0", method, 1.5);
        require(result.candidate == winner, "bilinear search should reach the exact optimum and update the Boolean");
        require(result.queries > 0, "search should execute a real native query");
        require((result.neighborhoods > 0) == (method == OmtIncumbentSearch::affine),
                "only the affine arm should select pinned neighborhoods");
        const auto best = direction == "min" ? "-30" : "30";
        const auto finished = nia::seek_omt_incumbent(solver, winner, best, method, .5);
        require(finished.candidate.empty(), "a non-improving result must not reach the caller");
    }
}

void square_needs_direct_handoff() {
    nia::ls_solver solver(3, 0, true);
    load(solver, "min", "VARIABLES 1\n0 I 78\nLITERALS 2\n"
         "1 L -2 1\n1 1 0 1\n2 L -2 1\n-1 1 0 1\n"
         "CLAUSES 2\n1 1\n1 2\nOBJECTIVE 0 1\n-1 1 0 2\n");
    const auto affine = nia::seek_omt_incumbent(solver, {0}, "0", OmtIncumbentSearch::affine, .5);
    require(affine.neighborhoods == 1 && affine.candidate.empty(), "a free square is not affine");
    const auto direct = nia::seek_omt_incumbent(solver, {0}, "0", OmtIncumbentSearch::direct, 1);
    require(direct.candidate.size() == 1 && (direct.candidate[0] == 2 || direct.candidate[0] == -2),
            "native NIA should still improve beyond the affine neighborhood");
    const auto expired = nia::seek_omt_incumbent(solver, {0}, "0", OmtIncumbentSearch::direct, 0);
    require(expired.queries == 0 && expired.candidate.empty(), "an expired search should start no worker");
}

void signed_native_endpoint() {
    nia::ls_solver solver(3, 0, true);
    const auto edge = std::numeric_limits<__int128_t>::min();
    load(solver, "min", "VARIABLES 1\n0 I 78\nLITERALS 2\n"
         "1 E 0 1\n1 1 0 1\n2 E " + nia::format_omt_integer(edge) + " 1\n-1 1 0 1\n"
         "CLAUSES 1\n2 1 2\nOBJECTIVE 0 1\n1 1 0 1\n");
    for (auto method : {OmtIncumbentSearch::direct, OmtIncumbentSearch::affine}) {
        const auto found = nia::seek_omt_incumbent(solver, {0}, "0", method, 1);
        require(found.candidate == Assignment{edge}, "the minimum native integer should round-trip exactly");
    }
}

void overlapping_obstructions_use_one_common_coordinate() {
    nia::ls_solver solver(3, 0, true);
    load(solver, "max",
         "VARIABLES 4\n0 I 78\n1 I 61\n2 I 62\n3 I 63\n"
         "LITERALS 5\n"
         "1 L -1 1\n1 1 0 1\n"
         "2 L 1 1\n-1 1 0 1\n"
         "3 L 1 1\n-1 1 1 1\n"
         "4 L 1 1\n-1 1 2 1\n"
         "5 L 1 1\n-1 1 3 1\n"
         "CLAUSES 3\n1 1\n3 -2 3 4\n3 -2 4 5\n"
         "OBJECTIVE 0 1\n1 1 0 1\n");
    const auto found = nia::seek_omt_incumbent(solver, {0, 0, 0, 0}, "0", OmtIncumbentSearch::sparse, 1.5);
    require(found.candidate.size() == 4 && found.candidate[0] == 1 && found.candidate[1] == 0 &&
            found.candidate[2] >= 1 && found.candidate[3] == 0,
            "the two obstructions can both be repaired by releasing the shared coordinate");
    require(found.neighborhoods >= 2, "the sparse search should test multiple pin sets");
}
}

int main() {
    bilinear_and_boolean("min");
    bilinear_and_boolean("max");
    square_needs_direct_handoff();
    signed_native_endpoint();
    overlapping_obstructions_use_one_common_coordinate();
    std::cout << "native incumbent search regression passed\n";
}
