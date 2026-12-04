#pragma once
#include <string>
#include "nia_omt_source_view.h"
namespace nia {
class ls_solver;
struct OmtOptimalityOptions {
    bool enabled = false;
    // Direct full-source default Z3 check, with no auxiliary proof stages.
    bool plain_z3_proof = false;
    // Search selects certified source consequences; one default Z3 query.
    bool search_guided_proof = false;
    // Retained only for the synchronous parent-thread SMT import. Native-only
    // callers have no converter and keep the default unavailable fallback.
    omt::SourceViewHandle source_view;
    bool proof_cache = true;
    std::string certificate_selection = "off";
    std::string certificate_backend = "ihs";
    std::string certificate_catalog = "truncated";
    std::string certificate_observation_scope = "combined";
    bool certificate_feedback = true;
    bool certificate_reuse = true;
    unsigned certificate_seed = 1;
    std::string proof_trace_output;
    // Experimental pure acquisition. Zero retains the original proof path;
    // positive values stop SLS at this invocation time (including import),
    // then use only the remaining overall timeout for source/trace export.
    double proof_collection_seconds = 0;
    double stall_seconds = 50.0;
    double timeout_seconds = 30.0;
    double search_window_seconds = 0.0;
    std::string query_output;
    double initial_z3_after_seconds = 0.0;
    double initial_z3_timeout_seconds = 120.0;
    bool resume = false;
    bool burst = false;
    bool cutset = false;
    bool balanced = false;
    bool tail = false;
    double advisory_share = 0.0;
    // Zero keeps the original proof solver. Positive values bound the native
    // BV tactic in wall time before the original default strategy resumes.
    double bv_seconds = 0.0;
    // Optional source-polynomial cubic consequences; relaxation SAT is ignored.
    bool guarded_product = false;
    bool objective_slice = false;
    double objective_slice_budget_seconds = 2.0;
    bool isolate_exchange_context = false;
    bool slack_repair = false;
    unsigned smt_exchange = 0; // 0: omit; 1: prepend the bounded arith2 tactic branch.
};
int run_omt_optimization(ls_solver& solver, const std::string& input,
    bool initialize_enabled, double timeout, double import_seconds,
    const std::string& model_output, const std::string& target,
    const std::string& large_target = "",
    const std::string& unbounded_threshold = "",
    const OmtOptimalityOptions& optimality = OmtOptimalityOptions());
}
