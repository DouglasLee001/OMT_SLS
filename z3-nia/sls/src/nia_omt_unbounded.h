#pragma once
#include <cstddef>
#include <cstdint>
#include <string>
#include <utility>
#include <vector>

namespace nia {
class ls_solver;
// Advisory search statistics only. They never become hard constraints or
// proof premises; missing entries mean no information about that coordinate.
struct OmtUnboundedSearchHints {
    std::vector<uint64_t> improvement_activity;
    std::vector<uint64_t> move_activity;
    std::vector<uint64_t> clause_pressure;
};
struct OmtUnboundedResult {
    bool proved = false;
    unsigned queries = 0;
    std::string status = "not_found";
    std::string certificate_json = "null";
    std::string direction_backend = "sls";
    uint64_t direction_steps = 0;
    unsigned guided_attempts = 0;
    unsigned fixed_set_adjustments = 0;
};
struct OmtAxisProjectionResult {
    OmtUnboundedResult proof;
    std::vector<__int128_t> base;
};
// Synthesize a stationary assignment for an improving objective axis, then
// rebase and check a ray of the complete original native formula.
OmtAxisProjectionResult prove_omt_axis_projection(const ls_solver&, double seconds);
OmtUnboundedResult prove_omt_unbounded(const ls_solver&,
                                    const std::vector<__int128_t>& base,
                                    double seconds);
OmtUnboundedResult prove_omt_unbounded(const ls_solver&,
                                    const std::vector<__int128_t>& base,
                                    double seconds,
                                    const OmtUnboundedSearchHints* hints);
// Check improving integer half lines through a single feasible base.
OmtUnboundedResult prove_omt_step_domain_ray(const ls_solver&,
                                           const std::vector<__int128_t>& base,
                                           double seconds);
// The caller supplies successive accepted feasible incumbents. The earlier
// point proposes a direction, and the later point is the checked ray base.
OmtUnboundedResult prove_omt_trajectory_ray(const ls_solver&,
                                           const std::vector<__int128_t>& previous,
                                           const std::vector<__int128_t>& base,
                                           double seconds);
// Synthesize a direction in the span of two successive integer improvements.
// The final ray starts at base and has Boolean coordinates fixed there.
OmtUnboundedResult prove_omt_mixed_trajectory_ray(const ls_solver&,
                                                 const std::vector<__int128_t>& older,
                                                 const std::vector<__int128_t>& previous,
                                                 const std::vector<__int128_t>& base,
                                                 double seconds);
// Lift native unit definitions over a primitive incumbent trajectory and
// certify the original formula on an integer polynomial tail.
OmtUnboundedResult prove_omt_polynomial_trajectory_ray(const ls_solver&,
                                                      const std::vector<__int128_t>& previous,
                                                      const std::vector<__int128_t>& base,
                                                      double seconds);
// Keep the displacement on objective coordinates. An unsuccessful tail clause
// can request restoration of other displaced coordinates in that clause.
OmtUnboundedResult prove_omt_projected_trajectory_ray(const ls_solver&,
                                                     const std::vector<__int128_t>& previous,
                                                     const std::vector<__int128_t>& base,
                                                     double seconds, unsigned max_restorations);
// Keep or drop each integer displacement independently. Failed tail
// clauses restrict the subsets searched. A miss is inconclusive.
OmtUnboundedResult prove_omt_mask_trajectory_ray(const ls_solver&,
                                                const std::vector<__int128_t>& previous,
                                                const std::vector<__int128_t>& base,
                                                double seconds);
// Construct improving integer steps on a quadratic arc through a feasible model.
// The caller still checks the candidate against the entire hard formula.
std::vector<std::vector<std::pair<std::size_t, __int128_t>>> omt_polynomial_arc_moves(
    const ls_solver&, const std::vector<__int128_t>& base,
    const std::vector<__int128_t>& lower, const std::vector<__int128_t>& upper, double seconds);
}
