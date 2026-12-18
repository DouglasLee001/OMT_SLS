#pragma once
#include <cstdint>
#include <memory>
#include <random>
#include <string>
#include <vector>

namespace nia {
class ls_solver;
// Retained native search for an own strict bound or an optional finite target.
// Recreate this object when its seed/target changes. The original solver must
// remain alive; its topology is only read for exact validation.
class OmtBoundRepair {
public:
    enum class Status { unsupported,paused,sat,exhausted };
    OmtBoundRepair(const std::string& original_native_path,const ls_solver& original,
                   const std::vector<__int128_t>& own_incumbent,
                   const std::string& own_incumbent_exact,unsigned random_seed);
    // Optional finite-objective probe. The signed threshold means f<=threshold
    // for min or f>=threshold for max, and must strictly improve the own seed.
    // Finding such a finite model establishes neither unboundedness nor UNSAT.
    OmtBoundRepair(const std::string& original_native_path,const ls_solver& original,
                   const std::vector<__int128_t>& own_incumbent,
                   const std::string& own_incumbent_exact,unsigned random_seed,
                   const std::string& finite_threshold);
    // Repair a tentative first model under its own non-strict objective level.
    // No incumbent or feasibility proof is attributed to the seed itself.
    OmtBoundRepair(const std::string& original_native_path,const ls_solver& original,
                   const std::vector<__int128_t>& goal_seed,unsigned random_seed);
    ~OmtBoundRepair();
    OmtBoundRepair(const OmtBoundRepair&)=delete;
    OmtBoundRepair& operator=(const OmtBoundRepair&)=delete;
    OmtBoundRepair(OmtBoundRepair&&) noexcept;
    OmtBoundRepair& operator=(OmtBoundRepair&&) noexcept;

    bool resume_for(double slice_seconds,double global_remaining_seconds,
                    std::vector<__int128_t>& result);
    bool resume_steps(uint64_t max_steps,double slice_seconds,
                      double global_remaining_seconds,std::vector<__int128_t>& result);
    bool supported() const;
    Status status() const;
    bool initialized() const;
    uint64_t steps_completed() const;
    // Actual initialize() calls, excluding the setup marker for restart_seed.
    uint64_t initialization_round() const;
    std::mt19937 random_state() const;

private:
    struct Impl;
    std::unique_ptr<Impl> impl_;
};
// Optional native local-search slice with a strict bound derived only from this
// solver's own incumbent. Unsupported legacy arithmetic returns false.
bool repair_omt_bound(const std::string& original_native_path,
                      const ls_solver& original,
                      const std::vector<__int128_t>& seed,
                      const std::string& incumbent_exact,
                      double budget, unsigned random_seed,
                      std::vector<__int128_t>& result);

// Search for a repair of an improving tentative move. The changed objective
// coordinates stay fixed while a bounded scope grows from the broken clauses.
// The caller still has to validate the proposal against the complete formula.
bool repair_omt_neighborhood(const ls_solver& original,
                             const std::vector<__int128_t>& proposed,
                             const std::vector<size_t>& held_coordinates,
                             const std::vector<size_t>& broken_clauses,
                             const std::string& objective_level,
                             double seconds, std::vector<__int128_t>& result);
}
