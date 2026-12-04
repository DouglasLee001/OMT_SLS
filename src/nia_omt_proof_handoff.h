#pragma once
// Search feedback ranks valid proof operations and supplies support points.
// These values never become proof premises or sampled domain restrictions.
#include <z3++.h>
#include <gmpxx.h>
#include <algorithm>
#include <cstdint>
#include <functional>
#include <limits>
#include <map>
#include <memory>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace nia {
// A separately typed source-coordinate observation. Diagnostic formula/model
// checks never become premises; consumers must re-evaluate the source objective
// and verify every support cut. Native frame coordinates remain independent.
struct OmtProofSourceValueProvenance {
    std::string method, native_name;
    bool native_binding_preserved = false;
};
struct OmtProofSourceObservation {
    std::string status = "unavailable";
    std::string role = "unverified_values";
    std::string reason = "projection_not_requested";
    std::map<std::string, std::string> values;
    std::map<std::string, bool> boolean_values;
    std::map<std::string, OmtProofSourceValueProvenance> provenance;
    bool source_objective_available = false;
    std::string source_objective;
    bool native_objective_available = false;
    std::string native_objective;
    bool source_formula_checked = false, source_formula_satisfied = false;
    bool native_formula_checked = false, native_formula_satisfied = false;
    bool objective_agreement_checked = false, objective_agrees = false;
};
// One actually evaluated, infeasible improving move from local search. Values
// are heuristic observations; the certificate generator re-evaluates source
// atoms and verifies every algebraic premise independently.
struct OmtProofBlockedMove {
    std::map<std::string, std::string> values;
    std::vector<std::string> changed_variables;
    std::string objective_gain;
    // Native search coordinates and metadata; neither claims a source model
    // nor identifies the native objective with the original objective.
    std::map<std::string, bool> boolean_values;
    bool metadata_present = false;
    std::string kind;
    uint64_t sequence = 0, episode = 0;
    std::string native_objective, incumbent_at_capture;
    OmtProofSourceObservation source_observation;
};
using OmtProofFrame = OmtProofBlockedMove;
struct OmtProofHandoffHints {
    // Private live handoff only, never a trace or proof premise. These bytes
    // come from the same retained import as the source-model checks. Workers
    // must not reopen a mutable filename in place of that original problem.
    std::shared_ptr<const std::string> immutable_source;
    std::map<std::string, uint64_t> variable_pressure;
    // A verified incumbent supplies support points for globally valid rules;
    // coordinates never become extra hard assumptions or sampled domains.
    std::map<std::string, std::string> variable_values;
    std::map<std::string, bool> variable_boolean_values;
    OmtProofSourceObservation incumbent_source_observation;
    std::vector<std::map<std::string, std::string>> support_points;
    std::vector<OmtProofBlockedMove> blocked_moves;
    std::vector<OmtProofFrame> repair_states;
    // Current necessary-relaxation countermodel, kept separate from SLS
    // observations for matched template-selection experiments.
    std::map<std::string, std::string> relaxation_values;
};
} // namespace nia
