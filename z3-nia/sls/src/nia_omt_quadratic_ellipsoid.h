#pragma once

#include <cstdint>
#include <map>
#include <memory>
#include <string>
#include <z3++.h>

namespace nia {
struct OmtQuadraticEllipsoidResult {
    bool applicable = false;
    bool exhausted = false;
    bool budget_exhausted = false;
    bool incumbent_validated = false;
    std::unique_ptr<z3::model> model;
    std::string value;
    std::string reason;
    std::string certificate;
    uint64_t nodes = 0;
    uint64_t affine_prunes = 0;
};

// The search covers the complete original hard formula below a verified
// incumbent. A model is a strict improvement. Exhaustion certifies value,
// which is either the supplied incumbent or the returned model's value.
OmtQuadraticEllipsoidResult solve_omt_quadratic_ellipsoid(
    const z3::expr_vector& hard, const z3::expr& objective, bool minimize,
    const std::string& incumbent, double seconds,
    const std::map<std::string, std::string>& anchor = {});
}
