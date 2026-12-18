#pragma once
#include "nia_omt_incumbent_search.h"
#include <string>
namespace nia {
class ls_solver;
enum class OmtOperatorSchedule { fixed, round_robin, windowed_ucb };
enum class OmtObjectiveActivity { off, initial, all };
struct OmtOptimalityOptions {
    bool enabled = false;
    // Direct full-source default Z3 check, with no auxiliary proof stages.
    bool plain_z3_proof = false;
    bool independent_optimize = false;
    bool seed_optimize_bound = false;
    bool source_projection_proof = false;
    bool integer_budget_proof = false;
    bool quadratic_ellipsoid = false;
    bool symbolic_cover_proof = false;
    bool product_threshold_proof = false;
    bool product_threshold_witness = false;
    // Use strict source queries to improve the incumbent after feasibility.
    bool smt_improvement = false;
    bool strict_bound_sls = false;
    bool no_objective_sls = false;
    OmtIncumbentSearch incumbent_search = OmtIncumbentSearch::disabled;
    bool axis_projection = false;
    bool coordinate_core = false;
    bool direct_coordinate_repair = false;
    bool affine_face_search = false;
    bool step_domain_search = false;
    bool polynomial_arc_search = false;
    bool guarded_step_jumps = false;
    bool objective_neighborhood_repair = false;
    bool adaptive_goal_score = false;
    bool goal_escape_memory = false;
    bool goal_initialization = false;
    bool repair_goal_seed = false;
    bool objective_frontier = false;
    bool certified_gap_proof = false;
    bool conditional_objective_bound = false;
    OmtOperatorSchedule operator_schedule = OmtOperatorSchedule::fixed;
    double stall_seconds = 50.0;
    double timeout_seconds = 30.0;
    double proof_budget_seconds = 0.0; // Zero leaves the dedicated finite proof phase unrestricted.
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
    bool residue_bound_proof = false;
    bool objective_slice = false;
    bool sls_guided_slice = false;
    OmtObjectiveActivity objective_activity = OmtObjectiveActivity::off;
    double objective_slice_budget_seconds = 2.0;
    bool isolate_exchange_context = false;
    bool slack_repair = false;
    unsigned smt_exchange = 0; // 0: omit; 1: prepend the bounded arith2 tactic branch.
};
struct OmtTrajectoryOptions {
    bool enabled = false;
    bool polynomial = false;
    bool mixed = false;
    bool skip_direction_search = false;
    bool step_domain = false;
    bool stalled_axis = false;
    bool projected = false;
    bool restore_projection = false;
    bool projection_only = false;
    bool mask = false;
};
int run_omt_optimization(ls_solver& solver, const std::string& input,
    bool initialize_enabled, double timeout, double import_seconds,
    const std::string& model_output, const std::string& target,
    const std::string& large_target = "",
    const std::string& unbounded_threshold = "",
    const OmtOptimalityOptions& optimality = OmtOptimalityOptions(),
    const OmtTrajectoryOptions& trajectory = OmtTrajectoryOptions());
}
