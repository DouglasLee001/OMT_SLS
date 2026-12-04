#pragma once
// Optional untrusted source-model proposal operation. Only the common native
// certificate reader may turn its output into a source lower-bound conclusion.
#include "nia_omt_certificate_terms.h"
#include "nia_omt_proof_handoff.h"
#include <functional>

namespace nia { namespace source_gram {
inline constexpr std::size_t max_source_variables = 33;

inline bool scalar_assertion(z3::expr assertion) {
    bool positive = true;
    while (assertion.is_not()) {
        assertion = assertion.arg(0);
        positive = !positive;
    }
    if (!assertion.is_app() || assertion.num_args() != 2 ||
        !assertion.arg(0).is_int() || !assertion.arg(1).is_int()) return false;
    const auto kind = assertion.decl().decl_kind();
    return guarded_product_detail::comparison(kind) && (positive || kind != Z3_OP_EQ);
}

struct Options {
    std::size_t max_columns = 12288, max_support = 256;
    std::size_t max_source_probes = 23;
    bool use_boundary = true, use_repair = true;
    bool reuse = true, trajectory = false;
    bool diagnose_separation = false;
    double coefficient_cpu_seconds = 8;
};
struct Statistics {
    std::size_t source_points = 0, source_rank = 0, forms = 0;
    std::size_t columns = 0, discovery_attempts = 0, forced_zero = 0;
    std::size_t projection_plans = 0, projection_cells = 0, projection_hits = 0;
    std::size_t LP_calls = 0, LP_reuses = 0, rounds = 0, support = 0;
    std::size_t adaptive_columns = 0;
    std::size_t checked_separators = 0;
};
struct Proposal {
    bool available = false;
    bool coefficient_unknown = false;
    std::vector<certificate_terms::Basis> terms;
    std::vector<mpq_class> weights;
    mpq_class normalized_lower = 0;
    Statistics statistics;
    std::string reason;
};
// The owner supplies all original scalar source assertions, the normalized
// integer objective, and the current normalized incumbent value. The
// operation re-evaluates them at the complete own model. Linear and quadratic
// objectives use their source coordinates. Cubics require a count simplex.
// Source probes only propose forms.
// Exceptions/cancellation publish no proposal. The caller owns hard wall time.
Proposal propose(const std::vector<certificate_terms::Premise>& premises,
                 const std::vector<std::string>& source_variables,
                 const certificate_terms::Polynomial& normalized_objective,
                 const mpz_class& normalized_best,
                 const OmtProofHandoffHints& hints, const Options& options,
                 const std::function<void()>& check);
} }
