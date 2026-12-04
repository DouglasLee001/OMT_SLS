#pragma once
// Optional coefficient LP, independent of Z3 and source ASTs. A session owns
// A*x=b, x>=0 with fixed b and append-only A. It proposes exact coefficients,
// not a source bound: the certificate reader must still check the whole proof.
#include <gmpxx.h>
#include <cstddef>
#include <functional>
#include <memory>
#include <string>
#include <utility>
#include <vector>

namespace nia { namespace coefficient {
using Check = std::function<void()>;
using Column = std::vector<std::pair<std::size_t, mpq_class>>;
constexpr std::size_t max_columns = 12288, max_rows = 4096, max_cells = 4000000;
constexpr std::size_t max_rational_bits = 65536;

struct Result {
    bool primal_verified = false, dual_verified = false, state_reused = false;
    int solver_status = 0;
    std::string reason;
    std::vector<mpq_class> values, dual;
    mpq_class proxy_objective = 0;
    double setup_seconds = 0, solver_seconds = 0, verification_seconds = 0;
    // A checked obstruction for this coefficient matrix and RHS only.
    // Appending a column can invalidate it.
    std::vector<mpq_class> separator;
};
struct Statistics {
    std::size_t solve_calls = 0, builds = 0, state_reuses = 0, appended_columns = 0;
    std::size_t primal_checks = 0, dual_checks = 0;
};

// Verify primal rows/nonnegativity and, if supplied, dual reduced costs and
// strong duality using GMP, independently of the LP backend. Invalid inputs
// throw. All supplied rationals must be canonical; the denominator is positive.
mpq_class verify_solution(const std::vector<mpq_class>& rhs,
                         const std::vector<Column>& columns,
                         const std::vector<mpq_class>& costs,
                         const std::vector<mpq_class>& values,
                         const std::vector<mpq_class>* dual = nullptr,
                         const Check& check = {});

// A separator satisfies A^T y >= 0 and b^T y < 0 for A*x=b, x>=0.
bool verify_separator(const std::vector<mpq_class>& rhs,
                      const std::vector<Column>& columns,
                      const std::vector<mpq_class>& separator,
                      const Check& check = {});

class Session {
    struct Impl;
    std::unique_ptr<Impl> impl_;
public:
    static bool available() noexcept;
    explicit Session(std::vector<mpq_class> rhs, bool reuse = true, const Check& check = {});
    ~Session();
    Session(const Session&) = delete;
    Session& operator=(const Session&) = delete;
    // Validation precedes mutation. Existing columns and RHS cannot be changed.
    void append(std::vector<Column> columns, const Check& check = {});
    // The soft backend limit counts CPU so a paused native worker does not
    // spend it while SIGSTOP'ed. The caller owns hard wallclock supervision,
    // including setup and exact verification. No answer is cached as a fact.
    Result solve(const std::vector<mpq_class>& costs, double cpu_seconds,
                 bool want_dual = false, const Check& check = {},
                 bool want_separator = false);
    std::size_t columns() const noexcept;
    std::size_t rows() const noexcept;
    std::size_t cells() const noexcept;
    const Statistics& statistics() const noexcept;
};
} }
