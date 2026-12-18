#pragma once

#include <functional>
#include <string>
#include <vector>

namespace nia {
class ls_solver;
enum class OmtIncumbentSearch { disabled, direct, affine, sparse };

struct OmtIncumbentSearchResult {
    std::vector<__int128_t> candidate;
    unsigned queries = 0;
    unsigned neighborhoods = 0;
    bool timed_out = false;
};

// Search only. Even an UNSAT native query is not a certificate about the
// original SMT2. The caller verifies every candidate independently.
OmtIncumbentSearchResult seek_omt_incumbent(
    const ls_solver&, const std::vector<__int128_t>& anchor, const std::string& incumbent,
    OmtIncumbentSearch method, double seconds);

// Internal worker entry. Each callback receives a complete, strictly improving
// assignment. The outer worker enforces the deadline even if Z3 overruns it.
void search_omt_native_incumbent(
    const ls_solver&, const std::vector<__int128_t>& anchor, const std::string& incumbent,
    OmtIncumbentSearch method, double seconds, unsigned& queries, unsigned& neighborhoods,
    const std::function<void(const std::vector<__int128_t>&)>& publish);
}
