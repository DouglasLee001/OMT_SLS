#include "nia_omt_quadratic_ellipsoid.h"

#include <cassert>
#include <iostream>

int main() {
    z3::context context;
    const auto x = context.int_const("x");
    const auto y = context.int_const("y");
    z3::expr_vector hard(context);
    hard.push_back(x + y >= 2);
    hard.push_back(x == 0 || y >= 0);
    const auto objective = x*x + 2*x*y + 2*y*y - 4*x + y;
    auto result = nia::solve_omt_quadratic_ellipsoid(hard, objective, true, "8", 2.0);
    assert(result.applicable && result.exhausted && result.model);
    assert(result.value == "-4" && !result.certificate.empty());
    assert(result.model->eval(objective, true).get_numeral_int() == -4);
    z3::solver original(context);
    original.add(hard);
    original.add(objective < -4);
    assert(original.check() == z3::unsat);

    z3::expr_vector negative(context);
    negative.push_back(!(x <= 0));
    result = nia::solve_omt_quadratic_ellipsoid(negative, x*x, true, "25", 2.0);
    assert(result.exhausted && result.model && result.value == "1");
    result = nia::solve_omt_quadratic_ellipsoid(negative, x*x, true, "1", 2.0, {{"x", "1"}});
    assert(result.exhausted && !result.model && result.value == "1" && result.incumbent_validated);
    result = nia::solve_omt_quadratic_ellipsoid(negative, x*x, true, "0", 2.0, {{"x", "0"}});
    assert(result.exhausted && !result.model && !result.incumbent_validated);
    assert(!nia::solve_omt_quadratic_ellipsoid(negative, -x*x, true, "-25", 2.0).applicable);
    assert(!nia::solve_omt_quadratic_ellipsoid(hard, x*x, true, "25", 2.0).applicable);
    assert(!nia::solve_omt_quadratic_ellipsoid(negative, x*x, true, "25", 0.0).exhausted);

    const auto center = context.int_val("1361129467683753853853498429727072845824");
    z3::expr_vector unconstrained(context);
    const auto displaced = -(x-center)*(x-center);
    result = nia::solve_omt_quadratic_ellipsoid(unconstrained, displaced, false, "-49", 2.0);
    assert(result.exhausted && result.model && result.value == "0");
    assert(z3::eq(result.model->eval(x,true),center));

    z3::expr_vector affine(context);
    affine.push_back(2*x + 3*y == 1);
    affine.push_back(!(y <= -2));
    affine.push_back(y >= 0 || x == 2);
    const auto constrained = x*x + x*y + 2*y*y - 3*x + 2*y + 5;
    result = nia::solve_omt_quadratic_ellipsoid(affine, 17-constrained, false, "-28", 2.0,
                                                 {{"x", "-4"}, {"y", "3"}});
    assert(result.exhausted && result.model && result.value == "16");
    assert(result.model->eval(x,true).get_numeral_int() == 2);
    assert(result.model->eval(y,true).get_numeral_int() == -1);

    // Shared Boolean subexpressions should be evaluated once per assignment.
    auto shared = x == 1;
    for (unsigned i = 0; i < 32; ++i)
        shared = (shared && x == 1) || (shared && x >= 1);
    z3::expr_vector repeated(context);
    repeated.push_back(shared);
    result = nia::solve_omt_quadratic_ellipsoid(repeated, x*x, true, "1", 2.0, {{"x", "1"}});
    assert(result.exhausted && result.incumbent_validated && !result.model);

    const auto z = context.int_const("z");
    const auto cost = context.int_const("cost");
    z3::expr_vector defined(context);
    defined.push_back(x >= 0 && y >= 0 && z >= 0);
    defined.push_back(x + y + z == 3);
    defined.push_back(cost == x*y + x*z + y*z);
    defined.push_back(cost <= 4);
    result = nia::solve_omt_quadratic_ellipsoid(defined, cost, false, "0", 2.0,
                                                 {{"x", "0"}, {"y", "0"}, {"z", "3"}});
    assert(result.exhausted && result.model && result.value == "3");
    assert(result.model->eval(cost,true).get_numeral_int() == 3);
    for (const auto& formula : defined)
        assert(result.model->eval(formula,true).is_true());
    std::cout << "quadratic ellipsoid tests passed\n";
}
