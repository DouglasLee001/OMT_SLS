#pragma once
#include "nia_omt_bound_tree.h"
#include "nia_omt_bound_relaxation.h"
#include "nia_omt_bound_certificate.h"
#include <functional>
#include <memory>

namespace nia {
struct OmtUnifiedProofOptions {
    // Explicit research mode preserves a same-binary v6 control arm.
    bool certificates = false;
    OmtBoundCertificateOptions certificate;
    bool feedback = true;
    bool reuse = true;
};
struct OmtUnifiedProofStats {
    OmtBoundTreeStats tree;
    uint64_t propagation_updates = 0, propagation_lemmas = 0;
    uint64_t factor_lemmas = 0, factor_cancellations = 0;
    uint64_t relaxation_calls = 0, relaxation_checks = 0, refinements = 0;
    uint64_t relaxation_closed = 0, cuts = 0, integer_cuts = 0, psd_cuts = 0;
    uint64_t relaxation_source_candidates = 0;
    uint64_t snapshots = 0, restores = 0;
    OmtBoundCertificateStats certificate;
    uint64_t certificate_closed = 0;
};
struct OmtUnifiedProofResult {
    z3::check_result answer = z3::unknown;
    std::unique_ptr<z3::model> model;
    std::string reason;
    OmtUnifiedProofStats stats;
    double seconds = 0;
    std::map<std::string, uint64_t> search_feedback;
    std::vector<std::string> bound_certificates;
};
// One region proof process. Necessary relaxations close regions; otherwise
// exhaustive integer partitions expose linear leaves. All operations share
// one allowance, one frontier, and one source identity.
class OmtUnifiedProof {
    struct Impl;
    std::unique_ptr<Impl> impl_;
public:
    using Checkpoint = std::function<void()>;
    using Progress = std::function<void(const std::string&)>;
    using Certificate = std::function<void(const std::string&)>;
    using Feedback = std::function<void(const std::map<std::string,uint64_t>&)>;
    OmtUnifiedProof(z3::context&, const z3::expr_vector& hard,
                    const z3::expr& objective, bool minimize,
                    const OmtUnifiedProofOptions& = {});
    ~OmtUnifiedProof();
    OmtUnifiedProofResult run(const std::string& best, double seconds,
        const OmtProofHandoffHints& hints = {}, const Checkpoint& = {});
    void set_progress_callback(Progress);
    void set_certificate_callback(Certificate);
    void set_feedback_callback(Feedback);
    // Stage one untrusted global certificate proposal. It is checked against
    // this owner's complete original source, objective and direction now and
    // checked again at activation. With reuse=false it is consumed once;
    // with reuse=true a consumed positive record joins the existing cache.
    // Caller checkpoints/deadlines also cover submission verification.
    bool submit_certificate(const std::string&, const Checkpoint& = {});
    std::string snapshot() const;
    // Internal private-cache continuation only. Exact formula text and
    // objective/direction are checked in addition to the owner's source key.
    bool restore(const std::string&);
    std::map<std::string, uint64_t> search_feedback() const;
};
} // namespace nia
