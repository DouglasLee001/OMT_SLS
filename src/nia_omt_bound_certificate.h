#pragma once
#include "nia_omt_proof_handoff.h"
#include <z3++.h>
#include <cstdint>
#include <functional>
#include <map>
#include <memory>
#include <string>
#include <vector>

namespace nia {
enum class OmtCertificateSelection { structural, random, relaxation, trajectory };
enum class OmtCertificateObservationScope { incumbent, boundary, repair, combined };
enum class OmtCertificateBackend { support_ihs, column_generation, source_gram };
enum class OmtCertificateCatalog { truncated, complete_factory };
struct OmtBoundCertificateProgress {
    // Complete actual root/child plan, never a specification hash or proof.
    std::string pool_state = "planned";
    std::string candidate_pool_fingerprint;
    uint64_t planned_regions = 0;
};
struct OmtBoundCertificateOptions {
    unsigned max_templates = 48;
    unsigned max_candidates = 512;
    unsigned seed = 1;
    OmtCertificateSelection selection = OmtCertificateSelection::trajectory;
    OmtCertificateObservationScope observation_scope = OmtCertificateObservationScope::combined;
    OmtCertificateBackend backend = OmtCertificateBackend::support_ihs;
    OmtCertificateCatalog catalog = OmtCertificateCatalog::truncated;
    unsigned max_observations = 16;
    bool record_pricing_trace = false;
    bool cache_verified_quadratics = true;
    bool reuse = true;
    std::function<void(const OmtBoundCertificateProgress&)> progress_callback;
};
struct OmtBoundCertificateStats {
    uint64_t candidates = 0, selected_templates = 0, used_templates = 0;
    uint64_t coefficient_checks = 0, coefficient_unknown = 0;
    uint64_t column_expansions = 0, core_columns = 0;
    uint64_t coefficient_retries = 0, syntax_cache_hits = 0;
    uint64_t unique_premises = 0, objective_anchors = 0, psd_forms = 0;
    uint64_t planned_regions = 0, conflict_goals = 0, verified_conflicts = 0, cover_attempts = 0;
    uint64_t restricted_master_variables_max = 0, dual_checks = 0, dual_unknown = 0;
    uint64_t dual_verifications = 0, dual_verification_failures = 0;
    uint64_t evaluation_separators = 0, observations_complete = 0, observations_incomplete = 0;
    uint64_t observations_partial = 0, partial_lift_separators = 0;
    uint64_t observations_stale = 0, observations_derived = 0;
    uint64_t priced_columns = 0, no_eligible_columns = 0, active_capacity_stops = 0;
    uint64_t support_checks = 0, support_unknown = 0, support_unsat = 0;
    uint64_t support_replacements = 0, support_removed_columns = 0, support_capacity_increases = 0;
    uint64_t support_cuts = 0, seed_cuts = 0, learned_cuts = 0, duplicate_cuts = 0;
    uint64_t seed_zero_completed = 0, cut_size_max = 0;
    uint64_t boundary_available = 0, repair_available = 0, boundary_eligible = 0, repair_eligible = 0;
    uint64_t boundary_selected = 0, repair_selected = 0, observation_scope_filtered = 0, observation_capacity_dropped = 0;
    uint64_t boundary_used = 0, repair_used = 0;
    // Frame availability counts are independent of selector/scope. Eligible,
    // selected and used count the coordinate universe actually consumed.
    uint64_t source_observations_available = 0, source_observations_unavailable = 0;
    uint64_t source_observations_resource_exhausted = 0, source_observations_incomplete = 0;
    uint64_t source_observations_eligible = 0, source_observations_selected = 0, source_observations_used = 0;
    uint64_t native_observations_eligible = 0, native_observations_selected = 0, native_observations_used = 0;
    uint64_t column_master_calls = 0, column_pricing_calls = 0, column_added = 0;
    uint64_t column_seed_sets = 0, column_seed_duplicates = 0, column_obstructions = 0;
    uint64_t quotient_builds = 0, quotient_cache_hits = 0, quotient_build_microseconds = 0;
    uint64_t quotient_rows_max = 0, quotient_rank_max = 0, quotient_equalities_max = 0, quotient_cells_max = 0;
    uint64_t quotient_seed_covered = 0;
    uint64_t weighted_product_candidates_max = 0, product_discovery_scans_max = 0, product_discovery_limit_reached = 0;
    // Calls count actual helper projections (including targets); hits and
    // bypasses refer to the per-column saturating memo. Failure counters
    // describe the operation stage, never a negative source fact.
    uint64_t quotient_factor_builds = 0;
    uint64_t quotient_project_calls = 0, quotient_project_hits = 0, quotient_project_bypasses = 0, quotient_project_microseconds = 0;
    uint64_t quotient_cache_saturations = 0, quotient_frame_failures = 0, quotient_factor_failures = 0;
    uint64_t quotient_projection_failures = 0, quotient_recovery_failures = 0, quotient_lift_failures = 0;
    uint64_t quotient_bytes_max = 0, quotient_cached_columns_max = 0, quotient_projected_cells_max = 0, quotient_projected_bytes_max = 0;
    uint64_t blocked_moves = 0, violated_premises = 0, joint_violations = 0;
    uint64_t verifications = 0, verification_failures = 0;
    uint64_t cache_hits = 0;
    uint64_t quadratic_kernel_checks = 0, quadratic_kernel_hits = 0, quadratic_kernel_bypasses = 0;
    uint64_t quadratic_kernel_entries_max = 0, quadratic_kernel_cells_max = 0, quadratic_kernel_bytes_max = 0;
};
struct OmtBoundCertificateResult {
    bool verified = false;
    bool infeasible_region = false;
    // Advisory attempt status, never a source fact or serialized proof field.
    bool resource_exhausted = false;
    // Lower bound on f for minimization, and on -f for maximization.
    // integer_lower_bound is its exact ceiling. Neither field is an upper
    // bound on f; callers must account for the normalized objective direction.
    std::string normalized_lower_bound, integer_lower_bound;
    std::string certificate_json, reason;
    // Non-security fingerprints for paired candidate-language/selection audits.
    std::string candidate_pool_fingerprint, selected_templates_fingerprint;
    std::string pool_state = "not_built";
    // Diagnostic-only exact separator/pricing transcript. It is not a source
    // proof, is never accepted by restore(), and is not part of proof reuse.
    std::string pricing_trace_json;
    std::vector<std::string> support_variables;
    OmtBoundCertificateStats stats;
    double seconds = 0;
};
// Synthesizes a sufficient polynomial lower-bound identity from a finite pool
// of checked nonnegative generators and equality multiples. Failure/unknown
// never establishes a bound. Published identities are checked exactly without
// trusting a coefficient solver answer or search observation.
class OmtBoundCertificate {
    struct Impl;
    std::unique_ptr<Impl> impl_;
public:
    using Checkpoint = std::function<void()>;
    static bool source_gram_available() noexcept;
    OmtBoundCertificate(z3::context&, const z3::expr_vector& hard,
                        const z3::expr& objective, bool minimize,
                        const OmtBoundCertificateOptions& = {});
    ~OmtBoundCertificate();
    OmtBoundCertificate(const OmtBoundCertificate&) = delete;
    OmtBoundCertificate& operator=(const OmtBoundCertificate&) = delete;
    OmtBoundCertificateResult run(const std::string& best, double seconds,
        const OmtProofHandoffHints& hints = {},
        const z3::expr_vector* region = nullptr, const Checkpoint& = {});
    OmtBoundCertificateResult run_conflict(double seconds,
        const OmtProofHandoffHints& hints = {},
        const z3::expr_vector* region = nullptr, const Checkpoint& = {});
    bool verify(const std::string& certificate_json,
                const z3::expr_vector* region = nullptr, const Checkpoint& = {}) const;
    OmtBoundCertificateResult check_record(const std::string& certificate_json,
        const z3::expr_vector* region = nullptr, const Checkpoint& = {}) const;
    // Value-only, independently reverified certificate continuation. This does
    // not import a trusted solver/AST state or an unchecked closed-region flag.
    std::string snapshot() const;
    bool restore(const std::string& certificate_json,
                 const z3::expr_vector* region = nullptr, const Checkpoint& = {});
};
} // namespace nia
