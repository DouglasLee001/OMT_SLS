#include "../src/nia_omt_integer_budget.h"

#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <random>
#include <string>

namespace {
void check(bool ok, const std::string& message) {
    if (ok) return;
    std::cerr << message << '\n';
    std::exit(1);
}

void exact_shifted_polynomials() {
    z3::context ctx;
    const auto x = ctx.int_const("x"), y = ctx.int_const("y"), z = ctx.int_const("z");
    const auto objective = ctx.int_const("objective");
    std::mt19937 random(17);
    std::uniform_int_distribution<int> coefficient(-5, 5);
    for (unsigned trial = 0; trial < 28; ++trial) {
        const std::array<int, 6> c{coefficient(random), coefficient(random), coefficient(random),
                                   coefficient(random), coefficient(random), coefficient(random)};
        const auto polynomial = c[0] * x * y * z + c[1] * x * z + c[2] * y * z +
                                c[3] * x + c[4] * y + c[5];
        z3::expr_vector hard(ctx);
        hard.push_back(x + y + z == 5);
        hard.push_back(z3::mk_and(z3::expr_vector(ctx)));
        hard.push_back(x > -3);
        hard.push_back(x <= 4);
        hard.push_back(y >= -1);
        hard.push_back(y <= 5);
        hard.push_back(z >= 0);
        hard.push_back(z <= 6);
        hard.push_back(objective == polynomial);
        int lower = std::numeric_limits<int>::max(), upper = std::numeric_limits<int>::min();
        for (int a = -2; a <= 4; ++a) for (int b = -1; b <= 5; ++b) {
            const int d = 5 - a - b;
            if (d < 0 || d > 6) continue;
            const int value = c[0] * a * b * d + c[1] * a * d + c[2] * b * d + c[3] * a + c[4] * b + c[5];
            lower = std::min(lower, value);
            upper = std::max(upper, value);
        }
        check(nia::refute_omt_integer_budget(hard, objective, false, std::to_string(upper), 1).proved,
              "must certify a true maximum with shifted integer coordinates");
        check(nia::refute_omt_integer_budget(hard, objective, true, std::to_string(lower), 1).proved,
              "must certify a true minimum of a signed polynomial");
        check(!nia::refute_omt_integer_budget(hard, objective, false, std::to_string(upper-1), 1).proved,
              "must preserve an improving feasible allocation");
        check(!nia::refute_omt_integer_budget(hard, objective, true, std::to_string(lower+1), 1).proved,
              "must preserve an improving allocation when minimizing");
    }
}

void validity_guards() {
    z3::context ctx;
    const auto x = ctx.int_const("x"), y = ctx.int_const("y"), objective = ctx.int_const("score");
    const auto choose = ctx.bool_const("choice");
    z3::expr_vector optional(ctx);
    optional.push_back(x >= 0);
    optional.push_back(y >= 0);
    optional.push_back(choose || x + y == 4);
    check(!nia::refute_omt_integer_budget(optional, x*y, false, "4", 1).proved,
          "must not use a budget from one disjunct as a global assumption");

    z3::expr_vector hard(ctx);
    hard.push_back((x >= 0) && (y >= 0) && (x + y == 4));
    check(!nia::refute_omt_integer_budget(hard, x*y, false, "3", 1).proved,
          "must keep the interior integer stationary point");
    check(nia::refute_omt_integer_budget(hard, x*y, false, "4", 1).proved,
          "must close a feasible two-coordinate budget");
    check(!nia::refute_omt_integer_budget(hard, x*y, false, "4", 0).proved,
          "must respect a canceled proof allowance");
    check(!nia::refute_omt_integer_budget(hard, x*x, false, "3", 1).proved,
          "must not apply the multi-affine kernel to a square");
    hard.push_back(choose || objective == x*y);
    check(!nia::refute_omt_integer_budget(hard, objective, false, "4", 1).proved,
          "must not expand an objective using a guarded equality");
}
}

int main() {
    exact_shifted_polynomials();
    validity_guards();
    std::cout << "integer budget proof tests passed\n";
}
