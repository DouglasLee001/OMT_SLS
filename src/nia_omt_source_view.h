#pragma once

// Value-only boundary for the retained, opt-in importer view. No Z3 object
// crosses this interface; all context work stays with its original owner.
#include <cstddef>
#include <map>
#include <memory>
#include <string>
#include <utility>
#include <vector>

namespace nia { namespace omt {

struct SourceValue {
    enum class Kind { integer, boolean };
    Kind kind = Kind::integer;
    // Canonical decimal integer, or exactly "true" / "false". Integers are
    // arbitrary precision; the native importer's coefficient limit is separate.
    std::string value;
    static SourceValue integer(std::string value) { return {Kind::integer, std::move(value)}; }
    static SourceValue boolean(bool value) { return {Kind::boolean, value ? "true" : "false"}; }
};
using SourceValues = std::map<std::string, SourceValue>;

enum class SourceProjectionUse { feasible_candidate, failed_observation };
enum class SourceProjectionStatus { available, unavailable, resource_exhausted };
enum class SourceProjectionRole { unverified_values, verified_source_point, derived_counterfactual };

struct SourceProjectionRequest {
    SourceValues native_values; // Actual exporter names, not source-name guesses.
    SourceProjectionUse use = SourceProjectionUse::failed_observation;
    bool check_source_formula = false;
    // Best-effort wall budget: checked around public model-converter calls and
    // throughout exact arithmetic. No solver is called; a converter itself is
    // not preemptible. Late results are returned as resource_exhausted.
    double budget_seconds = 0.1;
    std::size_t max_operations = 1000000;
    std::size_t max_integer_bits = 1048576;
};

struct SourceValueProvenance {
    // native_observation, model_converter, or model_completion.
    std::string method;
    std::string native_name;
    bool native_binding_preserved = false;
};

struct SourceNativeVariable {
    std::string native_name;
    SourceValue::Kind kind = SourceValue::Kind::integer;
    // Empty for preprocessing auxiliaries and exporter-only polynomial aliases.
    // Only exporter_alias=true means that no Z3 declaration exists.
    std::string source_name;
    bool exporter_alias = false;
};

struct SourceProjection {
    SourceProjectionStatus status = SourceProjectionStatus::unavailable;
    SourceProjectionRole role = SourceProjectionRole::unverified_values;
    SourceValues source_values;
    std::map<std::string, SourceValueProvenance> provenance;
    // Both objective values use their original (unnormalized) min/max sign.
    bool source_objective_available = false;
    bool native_objective_available = false;
    std::string source_objective;
    std::string native_objective;
    std::string direction;
    bool native_formula_checked = false;
    bool native_formula_satisfied = false;
    bool source_formula_checked = false;
    bool source_formula_satisfied = false;
    std::vector<std::string> missing_native_variables;
    std::vector<std::string> unmatched_native_variables;
    std::string reason;
    double elapsed_seconds = 0;
};

struct SourceStrictQueryRequest {
    // Original raw objective sign; min means F and f < bound, max means f > bound.
    std::string bound;
    std::string direction;
    double budget_seconds = 0;
    std::size_t max_output_bytes = 64 * 1024 * 1024;
};

struct SourceStrictQuery {
    SourceProjectionStatus status = SourceProjectionStatus::unavailable;
    std::string text;
    std::string reason;
    double elapsed_seconds = 0;
};

class SourceView {
public:
    virtual ~SourceView() = default;
    // SourceView and its final owning handle must stay in their creating process
    // and thread. Requests from another owner are rejected before touching Z3.
    virtual SourceProjection project(SourceProjectionRequest const& request) = 0;
    virtual std::vector<SourceNativeVariable> native_variables() const = 0;
    // False only when this source cannot use the Gram observation bank.
    virtual bool may_use_source_gram() const { return true; }
    // Original bytes pinned at initial import. Export on the creating owner only;
    // the immutable value may subsequently cross the proof-worker boundary.
    // An unavailable provider cannot authorize source-view optimality.
    virtual std::shared_ptr<const std::string> original_problem_text() const { return {}; }
    // Render from the original retained assertions/objective with public
    // Solver.add/to_smt2 only. No check, new import, or model converter call.
    // Like project(), serialization itself is not preemptible: late text is
    // discarded and returned as resource_exhausted.
    virtual SourceStrictQuery render_strict_query(SourceStrictQueryRequest const&) {
        SourceStrictQuery out;
        out.reason = "strict_query_renderer_unavailable";
        return out;
    }
};

using SourceViewHandle = std::shared_ptr<SourceView>;

} }
