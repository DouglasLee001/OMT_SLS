#include "nia_omt_residue_bound.h"

#include <cstdlib>
#include <iostream>
#include <limits>
#include <stdexcept>

namespace {

void require(bool condition, const char* reason) {
    if (!condition) throw std::runtime_error(reason);
}

void check_replay(const nia::OmtResidueBoundResult& result) {
    require(result.applicable && result.answer == z3::unsat, "residue contradiction missed");
    require(result.modulus == 5 && !result.smt2.empty(), "missing modulo-5 replay input");

    z3::context replay_context;
    z3::solver replay(replay_context, "QF_BV");
    replay.from_string(result.smt2.c_str());
    require(replay.check() == z3::unsat, "residue replay was not unsatisfiable");
}

void test_incumbent_windows() {
    z3::context context;
    const auto x = context.int_const("x"), y = context.int_const("y"), t = context.int_const("t");
    z3::expr_vector hard(context);
    hard.push_back(x * x == 5 * y + t);
    hard.push_back(!(t < 2));
    hard.push_back(t <= 4);
    check_replay(nia::solve_omt_residue_bound(context, hard, t, true, "4", 2.0));

    z3::expr_vector maximize(context);
    maximize.push_back(x * x == 5 * y + t);
    maximize.push_back(t >= 1);
    maximize.push_back(t <= 3);
    check_replay(nia::solve_omt_residue_bound(context, maximize, t, false, "1", 2.0));
}

void test_signed_atoms() {
    z3::context context;
    const auto x = context.int_const("x"), y = context.int_const("y"), t = context.int_const("t");
    const auto guard = context.bool_const("guard");
    z3::expr_vector hard(context);
    hard.push_back(t >= 2);
    hard.push_back(t <= 4);
    hard.push_back(z3::implies(guard, x * x == 5 * y + t));
    hard.push_back(!guard);
    hard.push_back(!(t + 5 == t));
    hard.push_back(t + 5 != t);
    z3::expr_vector distinct_terms(context);
    distinct_terms.push_back(t);
    distinct_terms.push_back(t + 5);
    distinct_terms.push_back(t + 10);
    hard.push_back(z3::distinct(distinct_terms));
    hard.push_back(x == 210 * y);
    hard.push_back(x > 0);
    auto result = nia::solve_omt_residue_bound(context, hard, t, true, "4", 2.0);
    require(result.applicable && result.answer == z3::unknown && result.smt2.empty(),
            "the supported feasible predicate did not produce an inconclusive residue check");

    z3::expr_vector optional_bounds(context);
    optional_bounds.push_back(t <= 4);
    optional_bounds.push_back(guard || t >= 2);
    optional_bounds.push_back(guard);
    optional_bounds.push_back(x * x == 5 * y + t);
    result = nia::solve_omt_residue_bound(context, optional_bounds, t, true, "4", 2.0);
    require(result.answer == z3::unknown && result.smt2.empty(),
            "an optional bound was used as an unconditional premise");
}

void test_wide_negative_bounds() {
    z3::context context;
    const mpz_class base = -5 * (mpz_class(1) << 130);
    const mpz_class lower_magnitude = -(base + 2);
    const mpz_class incumbent_magnitude = -(base + 4);
    const auto input = std::string("(declare-const x Int)(declare-const y Int)(declare-const t Int)")
        + "(assert (= (* x x) (+ (* 5 y) t)))"
        + "(assert (>= t (- " + lower_magnitude.get_str() + ")))"
        + "(assert (<= t (- " + incumbent_magnitude.get_str() + ")))";
    const auto hard = context.parse_string(input.c_str());
    check_replay(nia::solve_omt_residue_bound(context, hard, context.int_const("t"), true,
                                             "-" + incumbent_magnitude.get_str(), 2.0));
}

void test_abstention() {
    z3::context context;
    const auto t = context.int_const("t"), x = context.int_const("x");
    z3::expr_vector hard(context);
    hard.push_back(t >= 2);
    hard.push_back(t <= 4);
    hard.push_back(t == x / 5);
    auto result = nia::solve_omt_residue_bound(context, hard, t, true, "4", 2.0);
    require(result.answer == z3::unknown && result.smt2.empty(), "unsupported division was used in a proof");

    for (double seconds : {0.0, -1.0, std::numeric_limits<double>::quiet_NaN(),
                           std::numeric_limits<double>::denorm_min()}) {
        const auto budget = nia::solve_omt_residue_bound(context, hard, t, true, "4", seconds);
        require(!budget.applicable && budget.answer == z3::unknown && budget.smt2.empty(),
                "invalid or exhausted budget produced evidence");
    }
}

} // namespace

int main() {
    try {
        test_incumbent_windows();
        test_signed_atoms();
        test_wide_negative_bounds();
        test_abstention();
        std::cout << "residue bound tests passed\n";
        return EXIT_SUCCESS;
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return EXIT_FAILURE;
    }
}
