#pragma once
#include <z3++.h>
#include <cstdint>
#include <functional>
#include <memory>
#include <string>
#include <vector>

namespace nia {
struct OmtProofHandoffHints;
struct OmtBoundNodeResult {
    z3::check_result answer = z3::unknown;
    std::unique_ptr<z3::model> model;
    // An undecided necessary relaxation can request another incremental
    // refinement when this region has no finite split cover, or its estimated
    // complete cover exceeds the remaining tree/closed-region capacity.
    bool refinement_pending = false;
    OmtBoundNodeResult() = default;
    // Existing necessary-relaxation callbacks returning bool remain valid.
    // true certifies UNSAT; false supplies no source-level conclusion.
    OmtBoundNodeResult(bool closed) : answer(closed ? z3::unsat : z3::unknown) {}
};
struct OmtBoundTreeStats {
    uint64_t nodes = 0, leaves = 0, closed = 0, splits = 0;
    uint64_t oracle_calls = 0, cache_hits = 0, restarts = 0;
    uint64_t leaf_solver_checks = 0, residual_propagation_closed = 0;
};
struct OmtBoundTreeResult {
    bool applicable = false;
    z3::check_result answer = z3::unknown;
    std::unique_ptr<z3::model> model;
    std::string reason;
    OmtBoundTreeStats stats;
    uint64_t open_regions = 0;
};
struct OmtBoundTreeInterval {
    std::string variable, lower, upper; // Empty endpoint means no bound.
};
struct OmtBoundTreeRegion {
    unsigned depth = 0;
    std::vector<OmtBoundTreeInterval> intervals;
};
struct OmtBoundTreeSnapshot {
    // Exact canonical text, never a weak hash used as a proof premise.
    std::string formula_signature, root_best, last_best;
    bool initialized = false;
    std::vector<OmtBoundTreeInterval> root_domains;
    std::vector<OmtBoundTreeRegion> pending, closed;
    OmtBoundTreeStats stats;
};

class OmtBoundTree {
    struct Impl;
    std::unique_ptr<Impl> impl_;
public:
    // full_scope is unchanged hard AND current strict objective bound AND
    // region. region is supplied separately for an incremental relaxation.
    // UNSAT may close a region. SAT requires a model in this context which
    // passes independent evaluation of every assertion in full_scope; a raw
    // relaxation SAT model is never promoted without that source validation.
    using NodeOracle = std::function<OmtBoundNodeResult(const z3::expr_vector& full_scope,
        const z3::expr_vector& region, double remaining_seconds, unsigned depth)>;
    using NodeUnsatProbe = NodeOracle;
    using ProgressCallback = std::function<void()>;
    OmtBoundTree(z3::context&, const z3::expr_vector& hard,
                 const z3::expr& objective, bool minimize);
    ~OmtBoundTree();
    OmtBoundTree(const OmtBoundTree&) = delete;
    OmtBoundTree& operator=(const OmtBoundTree&) = delete;
    OmtBoundTreeResult run(const std::string& best, double seconds,
        const OmtProofHandoffHints* hints = nullptr, const NodeUnsatProbe& = {});
    const OmtBoundTreeStats& stats() const;
    // Called only after an atomic frontier transition. The in-flight region
    // remains pending until closed or replaced by its complete partition.
    void set_progress_callback(ProgressCallback);
    void reset();
    OmtBoundTreeSnapshot snapshot() const;
    // Trusted internal continuation only, not an externally supplied proof.
    // Exact source signature and region syntax are checked; the caller must
    // preserve provenance of completed UNSAT regions from snapshot().
    // No Z3 AST or model is retained across contexts/processes.
    bool restore(const OmtBoundTreeSnapshot&);
};
} // namespace nia
