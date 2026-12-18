#pragma once
#include <string>
#include <utility>
#include <vector>
#include <z3++.h>

namespace nia {
class ls_solver;
struct OmtModelBridgeResult {
    bool imported = false;
    bool source_validated = false;
    std::string status = "unknown", reason;
    std::vector<__int128_t> assignment;
    std::string objective;
    double seconds = 0;
};

// Restore a source SAT model into the complete native variable space. Failure
// rejects only this candidate and must never be used as an UNSAT proof.
OmtModelBridgeResult restore_omt_native_model(
    const ls_solver&, const z3::model& original_model,
    const z3::expr_vector& original_hard, const z3::expr& original_objective,
    double seconds);

// Translate signed native arithmetic literals using only declared source integers.
std::vector<std::pair<int, z3::expr>> translate_omt_source_guards(
    const ls_solver&, const z3::expr_vector& original_hard, const z3::expr& original_objective,
    const std::vector<int>& literals, double seconds);
}
