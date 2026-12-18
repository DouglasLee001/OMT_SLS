#include "../src/nia_ls.h"
#include "../src/nia_omt_repair.h"

#include <cstdlib>
#include <iostream>
#include <sstream>
#include <vector>

namespace {
using Values = std::vector<__int128_t>;

void check(bool condition, const char* message) {
    if (condition) return;
    std::cerr << message << '\n';
    std::exit(1);
}

void run(bool feasible) {
    // y=x, z=2*y, w=z*z. Changing x from 0 to 5 requires three
    // compensating integers and activation of the Boolean guard.
    std::ostringstream text;
    text << "NIA_LS_OMT 1\nSTATUS ready\nSOURCE -\nORIGINAL_OBJECTIVE 78\nDIRECTION max\n"
         << "VARIABLES 5\n0 I 78\n1 I 79\n2 I 7a\n3 I 77\n4 B 62\nLITERALS 6\n"
         << "1 E 0 2 1 1 0 1 -1 1 1 1\n2 E 0 2 2 1 1 1 -1 1 2 1\n"
         << "3 E 0 2 1 1 2 2 -1 1 3 1\n4 E 0 1 1 1 3 1\n5 B 4\n"
         << "6 L " << (feasible ? -100 : -99) << " 1 1 1 3 1\n"
         << "CLAUSES 5\n1 1\n1 2\n1 3\n2 4 5\n1 6\nOBJECTIVE 0 1 1 1 0 1\nEND\n";
    std::istringstream input(text.str());
    nia::ls_solver solver(9, 10000, true);
    std::string error;
    check(solver.load_omt_instance(input, error), "native repair fixture imports");

    const Values proposed{5, 0, 0, 0, -1};
    Values result;
    const bool found = nia::repair_omt_neighborhood(solver, proposed, {0}, {0}, "5", 1.0, result);
    check(found == feasible, "the growing scope preserves the tentative objective and every affected clause");
    if (found) check(result == Values{5, 5, 10, 100, 1}, "three integers and the guard must all move together");
    else check(result.empty(), "a failed reduced query publishes no assignment");
}
}

int main() {
    run(true);
    run(false);
    std::cout << "objective neighborhood repair tests passed\n";
}
