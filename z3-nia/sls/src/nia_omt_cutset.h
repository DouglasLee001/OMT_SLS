#pragma once
#include <z3++.h>
#include <cstdint>
#include <memory>
#include <string>

namespace nia {
struct OmtCutsetResult {
    bool applicable = false;
    z3::check_result answer = z3::unknown;
    std::unique_ptr<z3::model> model;
    uint64_t branches = 0;
    uint64_t guard_splits = 0;
    uint64_t joined_disjunctions = 0;
    std::string reason;
};

// The caller supplies the complete original hard formula and its strict bound.
// UNSAT requires inconsistent necessary intervals or an exhausted finite cover.
OmtCutsetResult solve_omt_finite_cutset(z3::context&,
    const z3::expr_vector& hard_with_strict_bound, double seconds, bool join_disjunctions = false);

struct OmtSymbolicCoverResult {
    bool proved = false;
    unsigned queries = 0;
    size_t exact_products = 0;
    size_t relaxed_products = 0;
    std::string script, certificate, reason;
};

// All original models extend to this integer projection. Finite product
// links are exact within domains entailed by the complete strict query.
OmtSymbolicCoverResult refute_omt_symbolic_cover(const z3::expr_vector& hard_with_strict_bound, double seconds);

struct OmtProductThresholdResult {
    bool proved = false;
    std::unique_ptr<z3::model> model;
    unsigned queries = 0;
    unsigned products = 0;
    unsigned boxes = 0;
    unsigned shifted_products = 0;
    std::string script, reason;
};

// Lower affine bilinear threshold atoms to integer difference comparisons.
// With model recovery enabled, return a SAT model in the original signature.
// The caller validates the model and its strict objective improvement.
OmtProductThresholdResult solve_omt_product_threshold(const z3::expr_vector& hard_with_strict_bound,
                                                      double seconds, bool recover_model=false);
}
