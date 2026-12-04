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

struct OmtBoundRelaxationOptions {
    unsigned seed_cuts = 64;
    unsigned batch_cuts = 256;
    unsigned max_rounds = 32;
    unsigned max_integer_forms = 128;
    bool integer_cuts = true;
    bool psd_cuts = true;
    bool integer_psd_cuts = false;
    bool aggregate_psd = true;
    // Exactly one linear arithmetic backend is selected for the whole session.
    // Integer lifted coordinates are a stronger necessary relaxation; SAT still
    // requires a separate complete original-formula check before publication.
    bool integer_coordinates = false;
    bool retain_query = true;
    // A soft limit on each LRA check, always capped by run()'s remaining time.
    // This is a solver step inside one refinement loop, not another portfolio.
    double check_seconds = 0.25;
};

struct OmtBoundRelaxationResult {
    bool applicable = false;
    z3::check_result answer = z3::unknown;
    uint64_t queries = 0, refinements = 0, cuts = 0, integer_cuts = 0, psd_cuts = 0;
    uint64_t candidates = 0, monomials = 0, distorted_products = 0;
    uint64_t source_preparations = 0, source_cache_hits = 0;
    uint64_t bound_preparations = 0, bound_cache_hits = 0;
    double seconds = 0;
    std::string reason, actual_query_smt2, certificate_json;
    // These are rational coordinates of a necessary relaxation, never an
    // original/native model and never an incumbent candidate.
    std::map<std::string, std::string> relaxation_values;
    bool source_candidate_available = false;
    // Owned same-context source model, published only after the complete hard
    // formula, node region and strict objective bound have been checked. Its
    // context must outlive this result; it is never serialized into a cache.
    std::unique_ptr<z3::model> source_model;
    // Another step can use retained valid consequences or the same unfinished
    // linear check. This is never a closed-region or SAT proof flag.
    bool refinement_pending = false;
    std::map<std::string, std::string> source_candidate_values;
    std::string source_candidate_value;
};

// Immutable original ASTs are parsed once in this context. For the same strict
// objective bound, global valid consequences survive node scope push/pop. A new
// bound rebuilds its bound-dependent closure but keeps source parsing and the
// unconditional integer rule instances. No Z3 object may cross context/fork.
class OmtBoundRelaxation {
    struct Impl;
    std::unique_ptr<Impl> impl_;
public:
    using Checkpoint = std::function<void()>;
    using SupportPoint = std::map<std::string, std::string>;
    OmtBoundRelaxation(z3::context&, const z3::expr_vector& base_hard,
                       const z3::expr& objective, bool minimize,
                       const OmtBoundRelaxationOptions& = {});
    ~OmtBoundRelaxation();
    OmtBoundRelaxation(const OmtBoundRelaxation&) = delete;
    OmtBoundRelaxation& operator=(const OmtBoundRelaxation&) = delete;
    OmtBoundRelaxationResult run(const std::string& best, double seconds,
                                 const OmtProofHandoffHints& hints = {},
                                 const z3::expr_vector* region = nullptr,
                                 const Checkpoint& checkpoint = {});
    std::vector<SupportPoint> support_points() const;
    void restore_support_points(const std::vector<SupportPoint>&);
    // Called outside node scopes, after a consistent batch has been installed.
    void set_progress_callback(const Checkpoint&);
};
using OmtBoundRelaxationSession = OmtBoundRelaxation;
} // namespace nia
