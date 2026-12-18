#pragma once

#include <string>
#include <z3++.h>

namespace nia {
struct OmtIntegerBudgetProof {
    bool proved = false;
    std::string reason, certificate;
};

// Refute strict improvement using an exact integer budget relaxation. The
// caller must already have validated the incumbent against the source formula.
OmtIntegerBudgetProof refute_omt_integer_budget(const z3::expr_vector& hard,
                                               const z3::expr& objective,
                                               bool minimize, const std::string& incumbent,
                                               double seconds);
}
