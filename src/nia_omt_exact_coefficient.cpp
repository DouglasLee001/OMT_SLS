#include "nia_omt_exact_coefficient.h"
#include <algorithm>
#include <chrono>
#include <cmath>
#include <iterator>
#include <sstream>
#include <stdexcept>
#ifdef NIA_LS_USE_SOPLEX
#include "soplex.h"
#endif

namespace nia { namespace coefficient {
namespace {
using Clock = std::chrono::steady_clock;
void tick(const Check& check) { if (check) check(); }
void require(bool ok, const char* why) { if (!ok) throw std::invalid_argument(why); }
double since(Clock::time_point start) {
    return std::chrono::duration<double>(Clock::now() - start).count();
}
void bounded(const mpq_class& q) {
    require(mpz_sgn(q.get_den_mpz_t()) > 0, "positive coefficient rational denominator");
    require(mpz_sizeinbase(q.get_num_mpz_t(), 2) <= max_rational_bits &&
            mpz_sizeinbase(q.get_den_mpz_t(), 2) <= max_rational_bits,
            "coefficient rational bit capacity");
}
void canonical(const mpq_class& q) {
    bounded(q);
    if (mpz_cmp_ui(q.get_den_mpz_t(), 1) != 0) {
        mpz_class divisor;
        mpz_gcd(divisor.get_mpz_t(), q.get_num_mpz_t(), q.get_den_mpz_t());
        require(divisor == 1, "canonical coefficient rational required");
    }
}
void rhs_check(const std::vector<mpq_class>& rhs, const Check& check) {
    tick(check); require(!rhs.empty() && rhs.size() <= max_rows, "coefficient RHS capacity");
    for (const auto& q : rhs) { tick(check); canonical(q); }
}
std::size_t columns_check(const std::vector<Column>& columns, std::size_t rows, const Check& check) {
    require(columns.size() <= max_columns, "coefficient column capacity");
    std::size_t cells = 0;
    for (const auto& column : columns) {
        std::size_t previous = 0; bool first = true;
        for (const auto& entry : column) {
            tick(check); canonical(entry.second);
            require(entry.first < rows && (first || previous < entry.first) && entry.second != 0,
                    "sorted nonzero coefficient column");
            require(++cells <= max_cells, "coefficient matrix cell capacity");
            previous = entry.first; first = false;
        }
    }
    return cells;
}
void costs_check(const std::vector<mpq_class>& costs, std::size_t columns, const Check& check) {
    require(columns && costs.size() == columns, "coefficient objective dimension");
    for (const auto& q : costs) {
        tick(check); canonical(q); require(q >= 0, "nonnegative coefficient proxy costs");
    }
}
mpq_class verified(const std::vector<mpq_class>& rhs, const std::vector<Column>& columns,
                   const std::vector<mpq_class>& costs, const std::vector<mpq_class>& values,
                   const std::vector<mpq_class>* dual, const Check& check) {
    tick(check); require(values.size() == columns.size(), "coefficient primal dimension");
    for (const auto& q : values) {
        tick(check); canonical(q); require(q >= 0, "coefficient primal nonnegativity");
    }
    std::vector<mpq_class> rows(rhs.size(), 0);
    mpq_class objective = 0;
    for (std::size_t c = 0; c < columns.size(); ++c) {
        tick(check);
        if (!values[c]) continue;
        mpq_class product = costs[c] * values[c]; bounded(product);
        objective += product; bounded(objective);
        for (const auto& entry : columns[c]) {
            tick(check); product = entry.second * values[c]; bounded(product);
            rows[entry.first] += product; bounded(rows[entry.first]);
        }
    }
    for (std::size_t r = 0; r < rows.size(); ++r) {
        tick(check); require(rows[r] == rhs[r], "exact coefficient primal row mismatch");
    }
    if (dual) {
        require(dual->size() == rhs.size(), "coefficient dual dimension");
        for (const auto& q : *dual) { tick(check); canonical(q); }
        for (std::size_t c = 0; c < columns.size(); ++c) {
            mpq_class reduced = costs[c];
            for (const auto& entry : columns[c]) {
                tick(check); mpq_class product = entry.second * (*dual)[entry.first]; bounded(product);
                reduced -= product; bounded(reduced);
            }
            require(reduced >= 0, "exact coefficient dual reduced cost mismatch");
        }
        mpq_class dual_objective = 0;
        for (std::size_t r = 0; r < rhs.size(); ++r) {
            tick(check); mpq_class product = rhs[r] * (*dual)[r]; bounded(product);
            dual_objective += product; bounded(dual_objective);
        }
        require(dual_objective == objective, "exact coefficient strong duality mismatch");
    }
    tick(check); return objective;
}
mpq_class rhs_value(const std::vector<mpq_class>& rhs, const std::vector<mpq_class>& y,
                    const Check& check) {
    require(y.size() == rhs.size(), "coefficient separator dimension");
    mpq_class result = 0;
    for (std::size_t row = 0; row < rhs.size(); ++row) {
        tick(check);
        canonical(y[row]);
        result += rhs[row] * y[row];
        bounded(result);
    }
    return result;
}
bool separates(const std::vector<mpq_class>& rhs, const std::vector<Column>& columns,
               const std::vector<mpq_class>& y, const Check& check) {
    if (rhs_value(rhs, y, check) >= 0) return false;
    for (const auto& column : columns) {
        mpq_class activity = 0;
        for (const auto& term : column) {
            tick(check);
            activity += term.second * y[term.first];
            bounded(activity);
        }
        if (activity < 0) return false;
    }
    tick(check);
    return true;
}
#ifdef NIA_LS_USE_SOPLEX
soplex::Rational backend_q(const mpq_class& value) {
#if defined(SOPLEX_WITH_BOOST) && defined(SOPLEX_WITH_GMP)
    soplex::Rational q;
    mpq_set(q.backend().data(), value.get_mpq_t());
    return q;
#else
    return soplex::ratFromString(value.get_str().c_str());
#endif
}
mpq_class returned_q(const soplex::Rational& value) {
#if defined(SOPLEX_WITH_BOOST) && defined(SOPLEX_WITH_GMP)
    require(mpz_sizeinbase(mpq_numref(value.backend().data()), 2) <= max_rational_bits &&
            mpz_sizeinbase(mpq_denref(value.backend().data()), 2) <= max_rational_bits,
            "returned coefficient rational bit capacity");
    mpq_class q(value.backend().data());
#else
    std::ostringstream text; text << value;
    require(text.str().size() <= 40000, "returned coefficient rational byte capacity");
    mpq_class q(text.str());
#endif
    canonical(q); return q;
}
#endif
}

mpq_class verify_solution(const std::vector<mpq_class>& rhs, const std::vector<Column>& columns,
                         const std::vector<mpq_class>& costs, const std::vector<mpq_class>& values,
                         const std::vector<mpq_class>* dual, const Check& check) {
    rhs_check(rhs, check); columns_check(columns, rhs.size(), check); costs_check(costs, columns.size(), check);
    return verified(rhs, columns, costs, values, dual, check);
}
bool verify_separator(const std::vector<mpq_class>& rhs, const std::vector<Column>& columns,
                      const std::vector<mpq_class>& separator, const Check& check) {
    rhs_check(rhs, check);
    columns_check(columns, rhs.size(), check);
    return separates(rhs, columns, separator, check);
}

struct Session::Impl {
    const std::vector<mpq_class> rhs;
    const bool reuse;
    std::vector<Column> matrix;
    std::size_t nonzeros = 0, built_columns = 0;
    Statistics stats;
#ifdef NIA_LS_USE_SOPLEX
    std::unique_ptr<soplex::SoPlex> solver;
#endif
    Impl(std::vector<mpq_class> values, bool cache) : rhs(std::move(values)), reuse(cache) {}
#ifdef NIA_LS_USE_SOPLEX
    void rebuild(const std::vector<mpq_class>& costs, const Check& check) {
        using namespace soplex;
        solver = std::make_unique<SoPlex>(); built_columns = 0;
        require(solver->setIntParam(SoPlex::READMODE, SoPlex::READMODE_RATIONAL), "coefficient read mode");
        require(solver->setIntParam(SoPlex::SOLVEMODE, SoPlex::SOLVEMODE_RATIONAL), "coefficient solve mode");
        require(solver->setIntParam(SoPlex::SYNCMODE, SoPlex::SYNCMODE_AUTO), "coefficient sync mode");
        require(solver->setIntParam(SoPlex::CHECKMODE, SoPlex::CHECKMODE_RATIONAL), "coefficient check mode");
        require(solver->setIntParam(SoPlex::OBJSENSE, SoPlex::OBJSENSE_MINIMIZE), "coefficient minimize");
        require(solver->setIntParam(SoPlex::VERBOSITY, SoPlex::VERBOSITY_ERROR), "coefficient quiet output");
        require(solver->setIntParam(SoPlex::TIMER, SoPlex::TIMER_CPU), "coefficient CPU timer");
        require(solver->setRealParam(SoPlex::FEASTOL, 0) && solver->setRealParam(SoPlex::OPTTOL, 0),
                "coefficient zero tolerance");
        solver->setRandomSeed(0);
        LPColSetRational columns(static_cast<int>(matrix.size())); DSVectorRational empty(0);
        for (const auto& q : costs) { tick(check); columns.add(LPColRational(backend_q(q), empty, infinity, 0)); }
        solver->addColsRational(columns);
        std::vector<int> row_sizes(rhs.size(), 0);
        for (const auto& column : matrix) for (const auto& entry : column) { tick(check); ++row_sizes[entry.first]; }
        std::vector<DSVectorRational> entries; entries.reserve(rhs.size());
        for (auto size : row_sizes) entries.emplace_back(size);
        for (std::size_t c = 0; c < matrix.size(); ++c) for (const auto& entry : matrix[c]) {
            tick(check); entries[entry.first].add(static_cast<int>(c), backend_q(entry.second));
        }
        LPRowSetRational rows(static_cast<int>(rhs.size()));
        for (std::size_t r = 0; r < rhs.size(); ++r) {
            tick(check); auto q = backend_q(rhs[r]); rows.add(LPRowRational(q, entries[r], q));
        }
        solver->addRowsRational(rows); tick(check);
        built_columns = matrix.size(); ++stats.builds;
    }
    void update(const std::vector<mpq_class>& costs, const Check& check) {
        using namespace soplex;
        if (built_columns < matrix.size()) {
            LPColSetRational columns(static_cast<int>(matrix.size() - built_columns));
            for (std::size_t c = built_columns; c < matrix.size(); ++c) {
                DSVectorRational entries(static_cast<int>(matrix[c].size()));
                for (const auto& entry : matrix[c]) { tick(check); entries.add(static_cast<int>(entry.first), backend_q(entry.second)); }
                columns.add(LPColRational(backend_q(costs[c]), entries, infinity, 0));
            }
            solver->addColsRational(columns); built_columns = matrix.size();
        }
        DVectorRational objective(static_cast<int>(costs.size()));
        for (std::size_t c = 0; c < costs.size(); ++c) { tick(check); objective[static_cast<int>(c)] = backend_q(costs[c]); }
        solver->changeObjRational(objective); tick(check); ++stats.state_reuses;
    }
#endif
};

bool Session::available() noexcept {
#ifdef NIA_LS_USE_SOPLEX
    return true;
#else
    return false;
#endif
}
Session::Session(std::vector<mpq_class> rhs, bool reuse, const Check& check) {
    rhs_check(rhs, check); impl_ = std::make_unique<Impl>(std::move(rhs), reuse);
}
Session::~Session() = default;
void Session::append(std::vector<Column> columns, const Check& check) {
    tick(check);
    require(columns.size() <= max_columns - impl_->matrix.size(), "coefficient append column capacity");
    const auto cells = columns_check(columns, impl_->rhs.size(), check);
    require(cells <= max_cells - impl_->nonzeros, "coefficient append cell capacity");
    tick(check);
    impl_->matrix.insert(impl_->matrix.end(), std::make_move_iterator(columns.begin()), std::make_move_iterator(columns.end()));
    impl_->nonzeros += cells; impl_->stats.appended_columns += columns.size();
}
Result Session::solve(const std::vector<mpq_class>& costs, double cpu_seconds,
                      bool want_dual, const Check& check, bool want_separator) {
    costs_check(costs, impl_->matrix.size(), check);
    require(std::isfinite(cpu_seconds) && cpu_seconds > 0 && cpu_seconds <= 120, "coefficient CPU allowance");
    tick(check); ++impl_->stats.solve_calls; Result result;
#ifdef NIA_LS_USE_SOPLEX
    try {
        auto began = Clock::now();
        result.state_reused = impl_->reuse && bool(impl_->solver);
        if (result.state_reused) impl_->update(costs, check); else impl_->rebuild(costs, check);
        require(impl_->solver->intParam(soplex::SoPlex::TIMER) == soplex::SoPlex::TIMER_CPU,
                "coefficient session must retain CPU timer");
        require(impl_->solver->setRealParam(soplex::SoPlex::TIMELIMIT, cpu_seconds), "coefficient time allowance");
        tick(check); result.setup_seconds = since(began); began = Clock::now();
        const auto status = impl_->solver->optimize(); result.solver_seconds = since(began);
        result.solver_status = static_cast<int>(status); tick(check);
        if (status != soplex::SPxSolver::OPTIMAL) {
            result.reason = "no optimal coefficient answer";
            if (want_separator && status == soplex::SPxSolver::INFEASIBLE) {
                began = Clock::now();
                soplex::DVectorRational ray(static_cast<int>(impl_->rhs.size()));
                if (impl_->solver->getDualFarkasRational(ray)) {
                    std::vector<mpq_class> y;
                    y.reserve(impl_->rhs.size());
                    for (int row = 0; row < ray.dim(); ++row) {
                        tick(check);
                        y.push_back(returned_q(ray[row]));
                    }
                    if (rhs_value(impl_->rhs, y, check) > 0)
                        for (auto& value : y) value = -value;
                    if (separates(impl_->rhs, impl_->matrix, y, check)) {
                        result.separator = std::move(y);
                        result.reason = "exact coefficient separator verified";
                    }
                }
                result.verification_seconds = since(began);
            }
            return result;
        }
        began = Clock::now();
        soplex::DVectorRational primal(static_cast<int>(impl_->matrix.size())), dual(static_cast<int>(impl_->rhs.size()));
        if (!impl_->solver->getPrimalRational(primal) || (want_dual && !impl_->solver->getDualRational(dual))) {
            result.reason = "exact coefficient answer unavailable"; return result;
        }
        std::vector<mpq_class> values, multipliers;
        values.reserve(impl_->matrix.size());
        for (int c = 0; c < primal.dim(); ++c) { tick(check); values.push_back(returned_q(primal[c])); }
        if (want_dual) for (int r = 0; r < dual.dim(); ++r) { tick(check); multipliers.push_back(returned_q(dual[r])); }
        auto objective = verified(impl_->rhs, impl_->matrix, costs, values, want_dual ? &multipliers : nullptr, check);
        tick(check);
        result.values = std::move(values); result.dual = std::move(multipliers); result.proxy_objective = std::move(objective);
        result.primal_verified = true; result.dual_verified = want_dual;
        ++impl_->stats.primal_checks; if (want_dual) ++impl_->stats.dual_checks;
        result.verification_seconds = since(began);
    } catch (...) { impl_->solver.reset(); impl_->built_columns = 0; throw; }
#else
    result.reason = "optional public SoPlex coefficient backend not compiled";
#endif
    return result;
}
std::size_t Session::columns() const noexcept { return impl_->matrix.size(); }
std::size_t Session::rows() const noexcept { return impl_->rhs.size(); }
std::size_t Session::cells() const noexcept { return impl_->nonzeros; }
const Statistics& Session::statistics() const noexcept { return impl_->stats; }
} }
