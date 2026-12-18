#include "nia_omt_optimality.h"
#include "nia_omt_incumbent_search.h"
#include "nia_ls.h"
#include "nia_omt_input.h"
#include "nia_omt_model_bridge.h"
#include "nia_omt_cutset.h"
#include "nia_omt_integer_budget.h"
#include "nia_omt_quadratic_ellipsoid.h"
#include "nia_omt_residue_bound.h"
#include "nia_omt_objective_slice.h"
#include "nia_omt_guarded_product.h"
#include "nia_omt_objective_projection.h"
#ifdef NIA_LS_EMBEDDED
#include "smt/smt_source_activity.h"
#endif
#include <gmpxx.h>
#include <z3++.h>
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cctype>
#include <filesystem>
#include <fstream>
#include <limits>
#include <memory>
#include <optional>
#include <set>
#include <sstream>
#include <stdexcept>
#include <utility>
#include <vector>
#include <iomanip>
#include <iostream>
#include <cerrno>
#include <cstdint>
#include <cstring>
#include <csignal>
#include <new>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/wait.h>
#include <unistd.h>

namespace nia {
namespace {
using Clock = std::chrono::steady_clock;
enum class QueryMode { strict_improvement, feasibility, independent_optimization, guarded_improvement,
                       projected_improvement, integer_budget_improvement, quadratic_improvement,
                       symbolic_cover_improvement, product_threshold_improvement, product_threshold_witness };
constexpr size_t max_guard_literals = 6;
struct Expired {};
struct Budget {
    Clock::time_point start = Clock::now();
    double allowance;
    explicit Budget(double seconds) : allowance(seconds) {}
    double elapsed() const { return std::chrono::duration<double>(Clock::now() - start).count(); }
    double remaining() const { return allowance - elapsed(); }
    void check() const { if (!(remaining() > 0)) throw Expired{}; }
};
bool valid_advisory_share(double value) {
    return value == 0 || (std::isfinite(value) && value > 0 && value < 1);
}
bool valid_bv_seconds(double value) {
    return value == 0 || (std::isfinite(value) && value >= .001 && value <= 1200);
}

std::string read_source(const std::string& path, const Budget& budget) {
    std::ifstream input(path, std::ios::binary);
    if (!input) throw std::runtime_error("cannot open original SMT source: " + path);
    std::string source;
    char buffer[65536];
    while (input) {
        budget.check();
        input.read(buffer, sizeof(buffer));
        source.append(buffer, size_t(input.gcount()));
    }
    if (!input.eof()) throw std::runtime_error("cannot read original SMT source");
    return source;
}

// Mirror the converter's SMT-LIB lexical rules, including comments, quoted
// symbols and doubled quotes in strings. No source command is executed here.
std::vector<std::string> tokens(const std::string& source, const Budget& budget) {
    std::vector<std::string> result;
    for (size_t at = 0; at < source.size();) {
        budget.check();
        const unsigned char ch = static_cast<unsigned char>(source[at]);
        if (std::isspace(ch)) { ++at; continue; }
        if (ch == ';') {
            do { ++at; if ((at & 4095) == 0) budget.check(); }
            while (at < source.size() && source[at] != '\n');
            continue;
        }
        const size_t begin = at++;
        if (ch == '(' || ch == ')') {
            result.emplace_back(1, char(ch));
            continue;
        }
        if (ch == '|' || ch == '"') {
            bool closed = false;
            while (at < source.size()) {
                if ((at & 4095) == 0) budget.check();
                if (source[at++] != char(ch)) continue;
                if (ch == '"' && at < source.size() && source[at] == '"') { ++at; continue; }
                closed = true;
                break;
            }
            if (!closed) throw std::runtime_error("unterminated SMT-LIB quoted symbol/string");
        } else {
            while (at < source.size() && !std::isspace(static_cast<unsigned char>(source[at]))
                   && source[at] != '(' && source[at] != ')' && source[at] != ';') {
                ++at;
                if ((at & 4095) == 0) budget.check();
            }
        }
        result.push_back(source.substr(begin, at - begin));
    }
    return result;
}

struct Form {
    bool list = false;
    std::string atom;
    std::vector<Form> children;
};
Form expression(const std::vector<std::string>& input, size_t& at,
                const Budget& budget, unsigned depth = 0) {
    budget.check();
    if (at >= input.size() || input[at] == ")") throw std::runtime_error("malformed SMT-LIB expression");
    if (depth > 1024) throw std::runtime_error("SMT-LIB expression nesting is too deep");
    Form result;
    if (input[at] != "(") { result.atom = input[at++]; return result; }
    result.list = true;
    ++at;
    while (at < input.size() && input[at] != ")")
        result.children.push_back(expression(input, at, budget, depth + 1));
    if (at == input.size()) throw std::runtime_error("unclosed SMT-LIB parenthesis");
    ++at;
    return result;
}
std::vector<Form> forms(const std::string& source, const Budget& budget) {
    auto input = tokens(source, budget);
    std::vector<Form> result;
    size_t at = 0;
    while (at < input.size()) result.push_back(expression(input, at, budget));
    return result;
}
void render(const Form& form, std::ostream& out, const Budget& budget) {
    budget.check();
    if (!form.list) { out << form.atom; return; }
    out << '(';
    for (size_t i = 0; i < form.children.size(); ++i) {
        if (i) out << ' ';
        render(form.children[i], out, budget);
    }
    out << ')';
}
std::string rendered(const Form& form, const Budget& budget) {
    std::ostringstream text;
    render(form, text, budget);
    return text.str();
}

std::string safe_query_source(const ls_solver& solver, const std::string& source, const Budget& budget) {
    const std::set<std::string> accepted = {"declare-const", "declare-fun", "define-fun", "define-fun-rec",
        "define-funs-rec", "declare-sort", "define-sort", "assert", "set-logic"};
    auto expected = forms(solver.omt_original_objective, budget);
    if (expected.size() != 1) throw std::runtime_error("missing or malformed original objective metadata");
    const auto expected_objective = rendered(expected[0], budget);
    std::ostringstream query;
    unsigned objectives = 0, checks = 0;
    for (const auto& form : forms(source, budget)) {
        budget.check();
        if (!form.list || form.children.empty() || form.children[0].list)
            throw std::runtime_error("expected top-level SMT-LIB commands");
        const auto& command = form.children[0].atom;
        const bool output_command = command.compare(0, 4, "get-") == 0;
        if (command == "exit") {
            if (form.children.size() != 1) throw std::runtime_error("malformed exit command");
            break;
        }
        if (checks && command != "echo" && command != "set-info" && !output_command)
            throw std::runtime_error("command changes query state after check-sat: " + command);
        if (command == "minimize" || command == "maximize") {
            if (++objectives != 1 || form.children.size() != 2)
                throw std::runtime_error("expected exactly one scalar objective");
            const std::string direction = command == "minimize" ? "min" : "max";
            if (direction != solver.omt_direction)
                throw std::runtime_error("original objective direction differs from native metadata");
            const auto objective = rendered(form.children[1], budget);
            if (objective != expected_objective)
                throw std::runtime_error("original objective differs from native metadata");
            // Normalize only the parser command. The extracted objective stays
            // in its original sign for both min and max, just as in the converter.
            query << "(minimize " << objective << ")\n";
        } else if (command == "check-sat") {
            if (++checks > 1 || form.children.size() != 1)
                throw std::runtime_error("only one nonincremental check-sat is supported");
        } else if (command == "set-option" || command == "set-info" || command == "echo" || output_command) {
            // In particular never let source :timeout/:rlimit/:opt.* options
            // override this probe, or execute source queries and output commands.
        } else if (accepted.count(command)) {
            render(form, query, budget);
            query << '\n';
        } else {
            throw std::runtime_error("unsupported SMT-LIB command: " + command);
        }
    }
    if (objectives != 1) throw std::runtime_error("expected exactly one original objective");
    return query.str();
}

void exact_integer(const std::string& value) {
    size_t at = !value.empty() && value[0] == '-' ? 1 : 0;
    if (at == value.size()) throw std::runtime_error("incumbent must be an exact decimal integer");
    for (; at < value.size(); ++at)
        if (value[at] < '0' || value[at] > '9')
            throw std::runtime_error("incumbent must be an exact decimal integer");
}
void check_query_output(const std::string& output, const std::string& source) {
    if (output.empty()) throw std::runtime_error("proof query output path is required");
    std::error_code error;
    if (std::filesystem::equivalent(output, source, error) && !error)
        throw std::runtime_error("proof query output would overwrite original source");
}
void save_query(const std::string& output, const std::string& source, const std::string& text) {
    check_query_output(output, source);
    std::ofstream file(output, std::ios::binary | std::ios::trunc);
    if (!file) throw std::runtime_error("cannot write proof query: " + output);
    file << text;
    file.close();
    if (!file) throw std::runtime_error("cannot finish writing proof query: " + output);
}
}

namespace {
// The first eight bytes are progress information even when a killed worker
// cannot serialize a final answer. Remaining bytes hold a versioned result.
void report_queries(int fd, unsigned queries) {
    const uint64_t value = queries;
    if (pwrite(fd, &value, sizeof(value), 0) != sizeof(value))
        throw std::runtime_error("cannot record optimality worker progress");
}
bool recover_source_candidate(OmtOptimalityResult& result, const ls_solver& solver, const z3::model& model,
                              const z3::expr_vector& assertions, const z3::expr& objective,
                              const Budget& budget, const std::string& strict_bound = {}) {
    const auto value = model.eval(objective, true);
    if (!value.is_int() || !value.is_numeral()) {
        result.reason = "SAT original objective did not evaluate to an exact integer";
        return false;
    }
    result.candidate_value = Z3_get_numeral_string(value.ctx(), value);
    exact_integer(result.candidate_value);
    if (!strict_bound.empty()) {
        const mpz_class candidate(result.candidate_value, 10), incumbent(strict_bound, 10);
        const bool improves = solver.omt_direction == "min" ? candidate < incumbent : candidate > incumbent;
        if (!improves) {
            result.reason = "SAT original objective is not a strict improvement";
            return false;
        }
    }
    // The parent pauses the entire worker, including exact model restoration.
    const double remaining = budget.remaining();
    const double bridge_budget = std::isfinite(remaining) ? remaining : std::numeric_limits<double>::max();
    const auto bridge = restore_omt_native_model(solver, model, assertions, objective, bridge_budget);
    if (!bridge.imported || bridge.assignment.size() != solver._num_vars
        || bridge.objective != result.candidate_value) {
        result.reason = "SAT native candidate recovery " + bridge.status + ": "
            + (bridge.reason.empty() ? "no complete objective-consistent assignment" : bridge.reason);
        return bridge.source_validated;
    }
    result.candidate_available = true;
    result.candidate = bridge.assignment;
    result.candidate_value = bridge.objective;
    return true;
}
void save_atomic_query(const std::string& output, const std::string& source,
                       const std::string& contents, const Budget& budget) {
    check_query_output(output, source);
    const auto pattern = output + ".pending-XXXXXX";
    std::vector<char> temporary(pattern.begin(), pattern.end());
    temporary.push_back('\0');
    int file = mkstemp(temporary.data());
    if (file < 0) throw std::runtime_error("cannot stage proof query: " + output);
    try {
        size_t offset = 0;
        while (offset < contents.size()) {
            budget.check();
            const auto count = write(file, contents.data() + offset, std::min<size_t>(65536, contents.size() - offset));
            if (count < 0 && errno == EINTR) continue;
            if (count <= 0) throw std::runtime_error("cannot write proof query: " + output);
            offset += size_t(count);
        }
        const int status = close(file);
        file = -1;
        if (status != 0) throw std::runtime_error("cannot finish proof query: " + output);
        budget.check();
        std::filesystem::rename(temporary.data(), output);
    } catch (...) {
        if (file >= 0) close(file);
        unlink(temporary.data());
        throw;
    }
}
void check_quadratic_ellipsoid(OmtOptimalityResult& result, const ls_solver& solver,
                              const z3::expr_vector& hard, const z3::expr& objective,
                              const std::string& best, const std::vector<__int128_t>& native_anchor,
                              const Budget& budget, const std::string& output) {
    if (native_anchor.size() != solver._num_vars)
        throw std::invalid_argument("quadratic enumeration needs the complete native incumbent");
    std::map<std::string, std::string> anchor;
    for (size_t v = 0; v < native_anchor.size(); ++v) {
        budget.check();
        const auto& variable = solver._vars[v];
        if (variable.is_nia) anchor.emplace(variable.var_name, format_omt_integer(native_anchor[v]));
    }
    const double remaining = budget.remaining();
    const bool minimize = solver.omt_direction == "min";
    const auto closure = solve_omt_quadratic_ellipsoid(hard, objective, minimize, best,
        remaining - std::min(.10, remaining*.20), anchor);
    budget.check();
    result.reason = closure.reason;
    if (!closure.applicable) {
        result.status = closure.budget_exhausted ? "budget" : "unsupported";
        return;
    }
    result.status = closure.budget_exhausted ? "budget" : "unknown";
    if (closure.model) {
        if (!recover_source_candidate(result, solver, *closure.model, hard, objective, budget, best)
            || !result.candidate_available || result.candidate_value != closure.value) {
            result.status = "unknown";
            result.candidate_available = false;
            result.candidate.clear();
            if (result.reason.empty()) result.reason = "quadratic source candidate could not be restored";
            return;
        }
        result.status = "sat";
    }
    if (!closure.exhausted) return;
    if (!closure.model && closure.value != best)
        throw std::logic_error("quadratic closure changed the bound without a source model");
    if (!closure.model && !closure.incumbent_validated) {
        result.reason = "quadratic closure lacks a source witness for the incumbent";
        return;
    }
    if (!output.empty()) {
        using guarded_product_detail::quoted;
        z3::solver query(objective.ctx());
        query.add(hard);
        const auto bound = objective.ctx().int_val(closure.value.c_str());
        query.add(minimize ? objective < bound : objective > bound);
        // Publish the certificate and its matching strict source query together.
        const auto certificate = "; omt-quadratic-ellipsoid {\"schema\":\"omt-quadratic-ellipsoid-certificate-v1\""
            ",\"direction\":" + quoted(solver.omt_direction) + ",\"starting_value\":" + quoted(best)
            + ",\"incumbent\":" + quoted(closure.value) + ",\"mapping\":" + closure.certificate + "}\n";
        try {
            save_atomic_query(output, solver.omt_source, certificate + query.to_smt2(), budget);
        } catch (const std::exception& error) {
            result.reason = std::string("quadratic proof output: ") + error.what();
            if (!result.candidate_available) result.status = "error";
            return;
        }
    }
    budget.check();
    result.proved = true;
    result.status = "proved";
    result.reason = "quadratic_ellipsoid nodes=" + std::to_string(closure.nodes)
        + " affine_prunes=" + std::to_string(closure.affine_prunes);
}
void check_independent_optimization(OmtOptimalityResult& result, const ls_solver& solver,
                                    const z3::expr_vector& assertions, const z3::expr& objective,
                                    const std::string& incumbent, const Budget& budget,
                                    const std::string& output, int progress_fd) {
    auto& context = objective.ctx();
    z3::optimize optimizer(context);
    optimizer.add(assertions);
    if (!incumbent.empty()) {
        exact_integer(incumbent);
        const auto bound = context.int_val(incumbent.c_str());
        optimizer.add(solver.omt_direction == "min" ? objective <= bound : objective >= bound);
    }
    const auto handle = solver.omt_direction == "min" ? optimizer.minimize(objective) : optimizer.maximize(objective);
    std::ostringstream input;
    input << optimizer;
    save_query(output, solver.omt_source, input.str());
    budget.check();
    result.queries = 1;
    report_queries(progress_fd, result.queries);
    const auto answer = optimizer.check();
    budget.check();
    if (answer == z3::unsat) {
        result.status = "unsat";
        return;
    }
    result.status = answer == z3::sat ? "sat" : "unknown";
    if (answer == z3::unknown)
        result.reason = Z3_optimize_get_reason_unknown(context, optimizer);
    try {
        const bool source_validated = recover_source_candidate(
            result, solver, optimizer.get_model(), assertions, objective, budget);
        if (result.candidate_available)
            result.status = "sat"; // A validated model remains useful after an undecided check.
        if (answer != z3::sat || !source_validated) return;
        const auto lower = optimizer.lower(handle), upper = optimizer.upper(handle);
        if (lower.is_int() && upper.is_int() && lower.is_numeral() && upper.is_numeral()
            && result.candidate_value == Z3_get_numeral_string(context, lower)
            && result.candidate_value == Z3_get_numeral_string(context, upper)) {
            result.proved = true;
            result.status = "proved";
            result.reason = "independent Optimize returned matching finite bounds";
        }
    } catch (const std::exception& error) {
        result.reason = std::string("independent Optimize model or bound recovery: ") + error.what();
    }
}
void check_guarded_improvement(OmtOptimalityResult& result, z3::solver& query, const ls_solver& solver,
                               const z3::expr_vector& hard, const z3::expr& objective,
                               const std::vector<int>& literals, const std::string& output,
                               const Budget& budget, int progress_fd) {
    const auto guards = translate_omt_source_guards(solver, hard, objective, literals, budget.remaining());
    budget.check();
    if (guards.empty()) {
        result.status = "unsupported";
        result.reason = "no original arithmetic conditions are available";
        return;
    }

    auto& context = query.ctx();
    z3::expr_vector assumptions(context);
    query.push();
    for (const auto& [id, guard] : guards) {
        budget.check();
        z3::expr label(context, Z3_mk_fresh_const(context, "omt-guard", context.bool_sort()));
        assumptions.push_back(label);
        query.add(z3::implies(label, guard));
    }
    const double milliseconds = std::floor(budget.remaining() * 1000);
    if (milliseconds < 1) throw Expired{};
    query.set("timeout", unsigned(std::min(milliseconds, double(std::numeric_limits<unsigned>::max()))));
    ++result.queries;
    report_queries(progress_fd, result.queries);
    const auto answer = query.check(assumptions);
    budget.check();
    if (answer != z3::unsat) {
        result.status = answer == z3::sat ? "sat" : "unknown";
        if (answer == z3::unknown) result.reason = query.reason_unknown();
        return;
    }

    const auto core = query.unsat_core();
    query.pop();
    std::vector<int> condition;
    for (unsigned i = 0; i < assumptions.size(); ++i) {
        for (const auto& label : core) {
            if (!z3::eq(label, assumptions[i])) continue;
            condition.push_back(guards[i].first);
            query.add(guards[i].second);
            break;
        }
    }
    if (condition.empty() || condition.size() != core.size()) {
        result.reason = "no nonempty mapped condition was returned";
        return;
    }
    if (!output.empty()) save_query(output, solver.omt_source, query.to_smt2());
    budget.check();
    result.status = "guard_bound";
    result.guard_literals = std::move(condition);
}

OmtOptimalityResult run_probe(const ls_solver& solver, const std::string& best,
                             const Budget& budget, const std::string& query_output, int progress_fd,
                             QueryMode mode, bool finite_cutset = false,
                             unsigned smt_exchange = 0,
                             bool isolate_context = false,
                             bool objective_slice = false, double objective_slice_budget_seconds = 2.0,
                             double advisory_share = 0, double initial_window = 0,
                             double bv_seconds = 0, bool guarded_product = false,
                             bool plain_z3_proof = false, bool residue_bound_proof = false,
                             const OmtSlicePressure& slice_pressure = {},
                             const OmtCertifiedBound& certified_bound = {},
                             const std::vector<int>& guard_literals = {},
                             const OmtBranchActivity& branch_activity = {},
                             const std::vector<__int128_t>* quadratic_anchor = nullptr) {
    OmtOptimalityResult result;
    // Created only for an enabled new worker, before common source setup. The
    // main budget remains independent; prefix expiry must fall through to the
    // original default solver rather than terminate this proof attempt.
    std::optional<Budget> prefix;
    if (advisory_share > 0) prefix.emplace(advisory_share * std::max(0., initial_window));
    auto prefix_open = [&]() { return !prefix || prefix->remaining() > 0; };
    auto auxiliary_remaining = [&]() {
        const double remaining = budget.remaining();
        return prefix ? std::min(remaining, prefix->remaining()) : remaining;
    };
    auto received_in_time = [&](Clock::time_point began, double allowance) {
        if (!prefix) return true;
        const auto now = Clock::now();
        return std::chrono::duration<double>(now - began).count() < allowance
            && std::chrono::duration<double>(now - prefix->start).count() < prefix->allowance;
    };
    auto log_prefix = [&](const char* phase, const char* stage, double allowance = -1) {
        if (!prefix) return;
        const double elapsed = prefix->elapsed();
        std::cerr << "omt_advisory_prefix phase=" << phase << " stage=" << stage
                  << " initial_window=" << initial_window << " fraction=" << advisory_share
                  << " allowance=" << prefix->allowance << " elapsed=" << elapsed
                  << " remaining=" << std::max(0., prefix->allowance - elapsed)
                  << " main_remaining=" << budget.remaining() << " soft_wall=1";
        if (allowance >= 0) std::cerr << " stage_allowance=" << allowance;
        std::cerr << '\n';
    };
    log_prefix("start", "common_setup");
    try {
        budget.check();
        if (plain_z3_proof && (finite_cutset || smt_exchange
            || isolate_context || objective_slice || objective_slice_budget_seconds != 2.0 || advisory_share != 0
            || bv_seconds != 0 || guarded_product || residue_bound_proof))
            throw std::invalid_argument("plain Z3 proof conflicts with auxiliary proof options");
        if (!solver.omt_loaded || (solver.omt_direction != "min" && solver.omt_direction != "max"))
            throw std::runtime_error("missing native optimization metadata");
        const bool strict_query = mode == QueryMode::strict_improvement || mode == QueryMode::guarded_improvement
                               || mode == QueryMode::projected_improvement || mode == QueryMode::integer_budget_improvement
                               || mode == QueryMode::quadratic_improvement || mode == QueryMode::symbolic_cover_improvement
                               || mode == QueryMode::product_threshold_improvement || mode == QueryMode::product_threshold_witness;
        if (strict_query) exact_integer(best);
        auto original = read_source(solver.omt_source, budget);
        auto filtered = safe_query_source(solver, original, budget);
        budget.check();
        {
            z3::context context;
            z3::optimize parser(context);
            parser.from_string(filtered.c_str()); // Parsing only; never Optimize.check().
            budget.check();
            const auto objectives = parser.objectives();
            if (objectives.size() != 1 || !objectives[0].is_int())
                throw std::runtime_error("original source must have one integer objective");
            if (mode == QueryMode::independent_optimization) {
                check_independent_optimization(result, solver, parser.assertions(), objectives[0], best, budget,
                                               query_output, progress_fd);
                result.seconds = budget.elapsed();
                return result;
            }
            if (mode == QueryMode::quadratic_improvement) {
                if (!quadratic_anchor) throw std::invalid_argument("missing quadratic incumbent");
                check_quadratic_ellipsoid(result, solver, parser.assertions(), objectives[0], best,
                                          *quadratic_anchor, budget, query_output);
                result.seconds = budget.elapsed();
                return result;
            }
            unsigned bv_milliseconds = 0;
            if (!plain_z3_proof && mode == QueryMode::strict_improvement && bv_seconds > 0) {
                // Zero disables Z3's timer. Accepted positive values must never
                // round to it; the validated upper bound also prevents overflow.
                bv_milliseconds = unsigned(std::max(1., std::ceil(bv_seconds * 1000)));
            }
            // Keep the complete source query for serialization and auxiliary
            // methods. The fallback solver is built lazily, only if needed.
            z3::solver query(context);
            std::unique_ptr<z3::model> cutset_model;
            std::string source_unknown_reason;
            auto check_source = [&]() {
                auto solve = [&](z3::solver& backend) {
#ifdef NIA_LS_EMBEDDED
                    if (!branch_activity.weights.empty()) {
                        smt::source_activity_statistics stats;
                        smt::scoped_source_activity scope(branch_activity.weights, stats,
                                                          branch_activity.guide_new_atoms);
                        const auto answer = backend.check();
                        std::cerr << "omt_source_activity variables=" << branch_activity.weights.size()
                                  << " searches=" << stats.searches << " initial=" << stats.promoted
                                  << " new=" << stats.newly_promoted << '\n';
                        return answer;
                    }
#endif
                    return backend.check();
                };
                log_prefix("enter", "tactic_chain");
                // One public check owns the whole sequential portfolio. Each
                // undecided branch must fail so or_else restores the original
                // goal and proceeds to the next branch.
                std::optional<Budget> smt_budget;
                if (smt_exchange && prefix_open())
                    smt_budget.emplace(std::min(5.0, auxiliary_remaining()));
                const bool isolated = isolate_context && (smt_exchange || bv_milliseconds);
                std::unique_ptr<z3::context> auxiliary;
                if (isolated) auxiliary = std::make_unique<z3::context>();
                z3::context& target = auxiliary ? *auxiliary : context;
                z3::expr_vector hard = auxiliary
                    ? z3::expr_vector(target, query.assertions()) : query.assertions();
                z3::tactic chain(target, smt_budget || bv_milliseconds || isolated
                    ? "default" : "skip");
                z3::tactic decided(target, "fail-if-undecided");
                if (bv_milliseconds)
                    chain = z3::try_for(z3::tactic(target, "qfnia-omt-bv") & decided,
                                        bv_milliseconds) | chain;
                unsigned smt_milliseconds = 0;
                if (smt_budget) {
                    z3::params arithmetic(target);
                    arithmetic.set("arith.solver", 2u);
                    auto first = z3::with(z3::tactic(target, "smt"), arithmetic) & decided;
                    // Snapshot the remaining soft prefix allowance after AST
                    // preparation. try_for owns execution timing; subsequent
                    // solver construction is still bounded by the main window.
                    const double milliseconds = std::floor(1000 *
                        std::min(smt_budget->remaining(), auxiliary_remaining()));
                    if (milliseconds >= 1) {
                        smt_milliseconds = unsigned(std::min(5000.0, milliseconds));
                        chain = z3::try_for(first, smt_milliseconds) | chain;
                    }
                }
                result.reason = "tactic_chain smt_ms=" + std::to_string(smt_milliseconds)
                    + " bv_ms=" + std::to_string(bv_milliseconds);
                const auto log_chain = [&](const char* phase) {
                    std::cerr << "omt_tactic_chain phase=" << phase
                              << " smt_ms=" << smt_milliseconds << " bv_ms=" << bv_milliseconds
                              << " fallback=default isolate=" << isolated;
                };
                log_chain("configured"); std::cerr << '\n';
                budget.check();
                z3::check_result answer = z3::unknown;
                if (smt_milliseconds || bv_milliseconds || isolated) {
                    auto selected = chain.mk_solver();
                    selected.add(hard);
                    if (std::isfinite(budget.remaining())) {
                        const double milliseconds = std::floor(budget.remaining() * 1000);
                        if (milliseconds < 1) throw Expired{};
                        selected.set("timeout", unsigned(std::min(milliseconds,
                            double(std::numeric_limits<unsigned>::max()))));
                    }
                    budget.check();
                    log_chain("check"); std::cerr << '\n';
                    answer = solve(selected);
                    if (answer == z3::sat) {
                        auto model = selected.get_model();
                        cutset_model = auxiliary
                            ? std::make_unique<z3::model>(model, context, z3::model::translate{})
                            : std::make_unique<z3::model>(model);
                    } else if (answer == z3::unknown)
                        source_unknown_reason = selected.reason_unknown();
                } else {
                    // Preserve the original ordinary solver when both optional
                    // branches are disabled or the SMT prefix has expired.
                    if (std::isfinite(budget.remaining())) {
                        const double milliseconds = std::floor(budget.remaining() * 1000);
                        if (milliseconds < 1) throw Expired{};
                        query.set("timeout", unsigned(std::min(milliseconds,
                            double(std::numeric_limits<unsigned>::max()))));
                    }
                    log_chain("check"); std::cerr << '\n';
                    answer = solve(query);
                    if (answer == z3::unknown) source_unknown_reason = query.reason_unknown();
                }
                log_chain("result"); std::cerr << " answer=" << answer << '\n';
                return answer;
            };
            query.add(parser.assertions()); // Full original Boolean/arithmetic hard formula.
            if (strict_query) {
                const auto bound = context.int_val(best.c_str());
                query.add(solver.omt_direction == "min" ? objectives[0] < bound : objectives[0] > bound);
            }
            if (mode == QueryMode::guarded_improvement) {
                check_guarded_improvement(result, query, solver, parser.assertions(), objectives[0],
                                          guard_literals, query_output, budget, progress_fd);
                result.seconds = budget.elapsed();
                return result;
            }
            if (mode == QueryMode::integer_budget_improvement) {
                const auto closure = refute_omt_integer_budget(parser.assertions(), objectives[0],
                    solver.omt_direction == "min", best, budget.remaining());
                budget.check();
                result.reason = closure.reason;
                if (closure.proved) {
                    if (!query_output.empty()) {
                        using guarded_product_detail::quoted;
                        const auto strict = query.to_smt2();
                        const auto certificate_path = query_output + ".integer-budget.json";
                        const auto pending_path = certificate_path + ".pending-" + std::to_string(getpid());
                        check_query_output(certificate_path, solver.omt_source);
                        const auto certificate = "{\"schema\":\"omt-integer-budget-certificate-v1\",\"direction\":"
                            + quoted(solver.omt_direction) + ",\"incumbent\":" + quoted(best)
                            + ",\"strict_source_smt2\":" + quoted(strict) + ",\"mapping\":" + closure.certificate + "}\n";
                        save_query(query_output, solver.omt_source, strict);
                        save_query(pending_path, solver.omt_source, certificate);
                        budget.check();
                        std::filesystem::rename(pending_path, certificate_path);
                    }
                    budget.check();
                    result.proved = true;
                    result.status = "proved";
                }
                result.seconds = budget.elapsed();
                return result;
            }
            if (mode == QueryMode::product_threshold_improvement || mode == QueryMode::product_threshold_witness) {
                const auto closure=solve_omt_product_threshold(query.assertions(),budget.remaining()-.02,
                                                              mode == QueryMode::product_threshold_witness);
                budget.check();
                result.queries=closure.queries;
                report_queries(progress_fd,result.queries);
                result.reason=closure.reason;
                if (closure.proved) {
                    using guarded_product_detail::quoted;
                    if (!query_output.empty()) {
                        const auto certificate="; omt-product-threshold {\"schema\":\"omt-product-threshold-v1\""
                            ",\"direction\":"+quoted(solver.omt_direction)+",\"incumbent\":"+quoted(best)
                            +",\"products\":"+std::to_string(closure.products)+",\"boxes\":"+std::to_string(closure.boxes)
                            +",\"shifted_products\":"+std::to_string(closure.shifted_products)
                            +",\"difference_smt2\":"+quoted(closure.script)+"}\n";
                        save_atomic_query(query_output,solver.omt_source,certificate+query.to_smt2(),budget);
                    }
                    budget.check();
                    result.status="proved";
                    result.proved=true;
                    result.reason="product_threshold boxes="+std::to_string(closure.boxes)
                        +" shifted_products="+std::to_string(closure.shifted_products);
                } else if (closure.model) {
                    recover_source_candidate(result,solver,*closure.model,parser.assertions(),
                                             objectives[0],budget,best);
                    budget.check();
                    if (result.candidate_available) {
                        result.status="sat";
                        result.reason="product_threshold model restored";
                    }
                }
                result.seconds=budget.elapsed();
                return result;
            }
            if (mode == QueryMode::symbolic_cover_improvement) {
                const auto closure = refute_omt_symbolic_cover(query.assertions(), budget.remaining()-.02);
                budget.check();
                result.queries = closure.queries;
                report_queries(progress_fd, result.queries);
                result.reason = closure.reason;
                if (closure.proved) {
                    using guarded_product_detail::quoted;
                    if (!query_output.empty()) {
                        const auto certificate = "; omt-symbolic-cover {\"schema\":\"omt-symbolic-cover-v1\""
                            ",\"direction\":" + quoted(solver.omt_direction) + ",\"incumbent\":" + quoted(best)
                            + ",\"projection_smt2\":" + quoted(closure.script)
                            + ",\"mapping\":" + closure.certificate + "}\n";
                        save_atomic_query(query_output, solver.omt_source, certificate + query.to_smt2(), budget);
                    }
                    budget.check();
                    result.status = "proved";
                    result.proved = true;
                    result.reason = "symbolic_cover exact_products=" + std::to_string(closure.exact_products)
                        + " relaxed_products=" + std::to_string(closure.relaxed_products);
                }
                result.seconds = budget.elapsed();
                return result;
            }
            if (mode == QueryMode::projected_improvement) {
                const auto projected = refute_omt_source_projection(query.assertions(), budget.remaining());
                budget.check();
                result.reason = projected.reason;
                result.queries = projected.queries;
                report_queries(progress_fd, result.queries);
                if (projected.proved) {
                    using guarded_product_detail::quoted;
                    const auto strict_smt2 = query.to_smt2();
                    const auto certificate_path = query_output + ".projection.json";
                    const auto staging_path = certificate_path + ".pending-" + std::to_string(getpid());
                    check_query_output(certificate_path, solver.omt_source);
                    std::ostringstream certificate;
                    certificate << "{\"schema\":\"omt-source-projection-certificate-v1\""
                                << ",\"direction\":" << quoted(solver.omt_direction)
                                << ",\"incumbent\":" << quoted(best)
                                << ",\"strict_source_smt2\":" << quoted(strict_smt2)
                                << ",\"relaxation_smt2\":" << quoted(projected.script)
                                << ",\"mapping\":" << projected.certificate << "}\n";
                    budget.check();
                    save_query(query_output, solver.omt_source, strict_smt2);
                    save_query(query_output + ".projection.smt2", solver.omt_source, projected.script);
                    save_query(staging_path, solver.omt_source, certificate.str());
                    budget.check();
                    // A killed proof worker cannot leave a partial published certificate.
                    // An ensuing Optimize attempt may replace query_output independently.
                    std::filesystem::rename(staging_path, certificate_path);
                    budget.check();
                    result.proved = true;
                    result.status = "proved";
                }
                result.seconds = budget.elapsed();
                return result;
            }
            budget.check();
            const auto smt = query.to_smt2();
            save_query(query_output, solver.omt_source, smt);
            if (!certified_bound.value.empty()) {
                if (mode != QueryMode::strict_improvement || certified_bound.proof_query.empty()
                    || certified_bound.proof_query == query_output
                    || certified_bound.proof_query == query_output + ".gap.smt2")
                    throw std::invalid_argument("the objective gap requires a separate source-bound proof");
                exact_integer(certified_bound.value);
                const bool minimize = solver.omt_direction == "min";
                const mpz_class best_integer(best, 10), proved_integer(certified_bound.value, 10);
                const mpz_class width = minimize ? best_integer - proved_integer : proved_integer - best_integer;
                if (width < 0)
                    throw std::logic_error("the incumbent contradicts the certified bound");
                const auto proved = context.int_val(certified_bound.value.c_str());
                if (width == 1) query.add(objectives[0] == proved);
                else query.add(minimize ? objectives[0] >= proved : objectives[0] <= proved);
                save_query(query_output + ".gap.smt2", solver.omt_source, query.to_smt2());
            }
            budget.check();
            if (std::isfinite(budget.remaining())) {
                const double milliseconds = std::floor(budget.remaining() * 1000);
                if (milliseconds < 1) throw Expired{};
                query.set("timeout", unsigned(std::min(milliseconds, double(std::numeric_limits<unsigned>::max()))));
            }
            ++result.queries;
            report_queries(progress_fd, result.queries);
            z3::check_result answer = z3::unknown;
            bool cutset_answer = false;
            if (plain_z3_proof) {
                // The complete original hard formula and strict objective bound
                // above are the only assertions. No cuts, variable fixing,
                // initial-value hints, arithmetic override or custom tactic.
                std::cerr << "omt_plain_z3_proof backend=default query=full_source\n";
                answer = query.check();
            } else {
            if (residue_bound_proof && mode == QueryMode::strict_improvement && prefix_open()) {
                log_prefix("enter", "residue_bound");
                const auto began = Clock::now();
                const double allowance = std::min(auxiliary_remaining(), 1.0);
                if (allowance > 0) {
                    auto reduced = solve_omt_residue_bound(context, parser.assertions(), objectives[0],
                                                           solver.omt_direction == "min", best, allowance);
                    const double elapsed = std::chrono::duration<double>(Clock::now() - began).count();
                    const bool timely = elapsed < allowance && received_in_time(began, allowance);
                    log_prefix(timely ? "return" : "late", "residue_bound", allowance);
                    std::cerr << "omt_residue_bound applicable=" << reduced.applicable
                              << " answer=" << reduced.answer << " modulus=" << reduced.modulus
                              << " queries=" << reduced.queries << " seconds=" << elapsed
                              << " reason=" << reduced.reason << '\n';
                    budget.check();
                    if (timely && reduced.applicable && reduced.answer == z3::unsat) {
                        const std::string certificate = query_output.empty() ? std::string() :
                            query_output + ".residue." + std::to_string(getpid()) + ".smt2";
                        save_query(certificate, solver.omt_source, reduced.smt2);
                        answer = z3::unsat;
                        cutset_answer = true;
                        result.reason = "residue_bound modulus=" + std::to_string(reduced.modulus)
                            + " certificate=" + certificate;
                    }
                }
            }
            if (!cutset_answer && guarded_product && mode == QueryMode::strict_improvement && prefix_open()) {
                log_prefix("enter", "guarded_product");
                const auto began = Clock::now();
                // Auxiliary Real symbols and tactics never enter the source
                // solver, so inconclusive lifting preserves its search state.
                z3::context auxiliary;
                z3::expr_vector hard(auxiliary, parser.assertions());
                z3::expr objective(auxiliary, Z3_translate(context, objectives[0], auxiliary));
                budget.check();
                const double setup = std::chrono::duration<double>(Clock::now() - began).count();
                const double allowance = std::min(auxiliary_remaining(), 3.0 - setup);
                if (allowance > 0) {
                    const auto call_began = Clock::now();
                    const std::string stem = query_output + ".guarded." + std::to_string(getpid());
                    auto lifted = solve_omt_guarded_product(auxiliary, hard, objective,
                        solver.omt_direction == "min", best, allowance, stem,
                        true, OmtGuardedArtifacts::certificate_only);
                    const double elapsed = std::chrono::duration<double>(Clock::now() - call_began).count();
                    const bool timely = elapsed < allowance && received_in_time(call_began, allowance);
                    log_prefix(timely ? "return" : "late", "guarded_product", allowance);
                    std::cerr << "omt_guarded_product applicable=" << lifted.applicable
                              << " answer=" << lifted.answer << " queries=" << lifted.queries
                              << " cuts=" << lifted.cuts << " monomials=" << lifted.monomials
                              << " generation_seconds=" << lifted.generation_seconds
                              << " check_seconds=" << lifted.check_seconds
                              << " seconds=" << std::chrono::duration<double>(Clock::now() - began).count()
                              << " timely=" << timely << " reason=" << lifted.reason << '\n';
                    budget.check();
                    // SAT is only a Real monomial relaxation model. It must
                    // never become source SAT, a native candidate, or a flag
                    // preventing another proof attempt at this same bound.
                    if (timely && lifted.applicable && lifted.answer == z3::unsat) {
                        answer = z3::unsat;
                        cutset_answer = true;
                        result.reason = "guarded_product cuts=" + std::to_string(lifted.cuts)
                            + " certificate=" + lifted.certificate_path;
                    }
                }
            }
            if (!cutset_answer && objective_slice && mode == QueryMode::strict_improvement && prefix_open()) {
                log_prefix("enter", "source_slice");
                if (!std::isfinite(objective_slice_budget_seconds) || objective_slice_budget_seconds <= 0)
                    throw std::runtime_error("objective slice budget must be finite positive seconds");
                const auto began = Clock::now();
                const std::string certificate = query_output.empty() ? std::string() :
                    query_output + ".slice." + std::to_string(getpid()) + ".json";
                std::error_code certificate_error;
                if (!certificate.empty() &&
                    std::filesystem::equivalent(certificate, solver.omt_source, certificate_error)
                    && !certificate_error)
                    throw std::runtime_error("objective slice certificate would overwrite original source");
                // This strategy always owns an advisory context. Inconclusive
                // subset checks must not alter the default source solver.
                z3::context auxiliary;
                z3::expr_vector hard(auxiliary, parser.assertions());
                z3::expr objective(auxiliary, Z3_translate(context, objectives[0], auxiliary));
                budget.check();
                const double setup = std::chrono::duration<double>(Clock::now() - began).count();
                const double allowance = std::min(auxiliary_remaining(), objective_slice_budget_seconds - setup);
                if (allowance > 0) {
                    const auto call_began = prefix ? Clock::now() : Clock::time_point{};
                    auto sliced = solve_omt_objective_slice(auxiliary, hard, objective,
                        solver.omt_direction == "min", best, allowance, certificate, slice_pressure);
                    const bool timely = received_in_time(call_began, allowance);
                    log_prefix(timely ? "return" : "late", "source_slice", allowance);
                    std::cerr << "omt_objective_slice applicable=" << sliced.applicable
                              << " answer=" << sliced.answer << " queries=" << sliced.queries
                              << " refinements=" << sliced.refinements
                              << " initial=" << sliced.initial_assertions
                              << " pressure_symbols=" << slice_pressure.size()
                              << " priority_seed=" << sliced.priority_seed_assertions
                              << " selected=" << sliced.selected_assertions
                              << " total=" << sliced.total_assertions
                              << " initial_ast=" << sliced.initial_ast_nodes
                              << " total_ast=" << sliced.total_ast_nodes
                              << " seconds=" << std::chrono::duration<double>(Clock::now() - began).count()
                              << " budget=" << objective_slice_budget_seconds
                              << " reason=" << sliced.reason << '\n';
                    budget.check();
                    if (timely && sliced.applicable && (sliced.answer == "unsat" ||
                        (sliced.answer == "sat" && sliced.source_model))) {
                        answer = sliced.answer == "unsat" ? z3::unsat : z3::sat;
                        if (sliced.source_model)
                            cutset_model = std::make_unique<z3::model>(
                                *sliced.source_model, context, z3::model::translate{});
                        cutset_answer = true;
                        result.reason = "objective_slice queries=" + std::to_string(sliced.queries)
                            + " selected=" + std::to_string(sliced.selected_assertions)
                            + " certificate=" + certificate;
                    }
                }
            }
            if (!cutset_answer && finite_cutset && mode == QueryMode::strict_improvement && prefix_open()) {
                log_prefix("enter", "cutset");
                const double allowance=auxiliary_remaining();
                const auto call_began=prefix?Clock::now():Clock::time_point{};
                auto covered = solve_omt_finite_cutset(context, query.assertions(), allowance);
                const bool timely=received_in_time(call_began,allowance);
                log_prefix(timely?"return":"late","cutset",std::max(0.,allowance));
                std::cerr << "omt_optimality_cutset applicable=" << covered.applicable
                          << " branches=" << covered.branches << " answer=" << covered.answer
                          << " reason=" << covered.reason << '\n';
                if (covered.guard_splits)
                    std::cerr << "omt_optimality_guard_splits count=" << covered.guard_splits << '\n';
                budget.check();
                if (timely && covered.applicable && (covered.answer == z3::unsat
                    || (covered.answer == z3::sat && covered.model))) {
                    answer = covered.answer;
                    cutset_model = std::move(covered.model);
                    cutset_answer = true;
                }
            }
            // Unsupported or inconclusive covers retain the complete original
            // query and its ordinary QF_NIA path. No sampled cover proves UNSAT.
            if (!cutset_answer) {
                log_prefix("default", "original_source");
                answer = check_source();
            }
            } // End optional enhanced proof route; plain mode never enters it.
            budget.check();
            if (answer == z3::unsat) {
                result.proved = mode == QueryMode::strict_improvement;
                result.status = result.proved ? "proved" : "unsat";
                if (result.proved && !certified_bound.value.empty()) {
                    if (!result.reason.empty()) result.reason += ' ';
                    result.reason += "certified_gap bound=" + certified_bound.value
                        + " lower_proof=" + certified_bound.proof_query + " remainder=" + query_output + ".gap.smt2";
                }
            }
            else if (answer == z3::sat) {
                // SAT disproves optimality, but only a recovered and validated
                // complete native assignment can update the SLS incumbent.
                result.status = "sat";
                try {
                    const auto model = cutset_model ? *cutset_model : query.get_model();
                    recover_source_candidate(result, solver, model, parser.assertions(), objectives[0], budget, best);
                } catch (const z3::exception& error) {
                    result.reason = std::string("SAT native candidate recovery error: ") + error.msg();
                } catch (const std::exception& error) {
                    result.reason = std::string("SAT native candidate recovery error: ") + error.what();
                }
            }
            else {
                result.status="unknown";
                const auto reason = source_unknown_reason.empty()
                    ? query.reason_unknown() : source_unknown_reason;
                if (!result.reason.empty()) result.reason += "; unknown: " + reason;
                else result.reason = reason;
            }
        } // Include model/context construction and destruction in the allowance.
        budget.check();
    } catch (const Expired&) {
        result.proved = false;
        result.status = "budget";
        result.reason = "finite optimality probe exhausted its time allowance";
    } catch (const z3::exception& error) {
        result.proved = false;
        result.status = "error";
        result.reason = error.msg();
    } catch (const std::exception& error) {
        result.proved = false;
        result.status = "error";
        result.reason = error.what();
    }
    result.seconds = budget.elapsed();
    if (result.proved && budget.remaining() <= 0) {
        result.proved = false;
        result.status = "budget";
        result.reason = "finite optimality proof completed after its allowance";
    }
    return result;
}

class ResultFile {
public:
    int fd = -1;
    ResultFile() {
        char path[] = "/tmp/nia-omt-probe-XXXXXX";
        fd = mkstemp(path);
        if (fd < 0) throw std::runtime_error("cannot create optimality worker result");
        unlink(path); // No persistent model files or cleanup race between probes.
        try { report_queries(fd, 0); }
        catch (...) { close(fd); fd = -1; throw; }
    }
    ~ResultFile() { if (fd >= 0) close(fd); }
};
void write_result(int fd, const OmtOptimalityResult& result) {
    std::ostringstream output;
    output << "NIA_OMT_PROBE 2\n" << result.proved << ' ' << result.queries << ' '
           << std::quoted(result.status) << ' ' << std::quoted(result.reason) << ' '
           << result.candidate_available << ' ' << std::quoted(result.candidate_value) << ' '
           << result.candidate.size() << '\n';
    for (const auto value : result.candidate) output << format_omt_integer(value) << '\n';
    output << result.guard_literals.size() << '\n';
    for (const int id : result.guard_literals) output << id << '\n';
    const auto text = output.str();
    size_t written = 0;
    while (written < text.size()) {
        const auto count = pwrite(fd, text.data() + written, text.size() - written,
                                  sizeof(uint64_t) + written);
        if (count < 0 && errno == EINTR) continue;
        if (count <= 0) throw std::runtime_error("cannot write optimality worker result");
        written += size_t(count);
    }
}
OmtOptimalityResult read_result(int fd, size_t variables, const Budget& budget) {
    std::string text;
    char buffer[65536];
    off_t offset = sizeof(uint64_t);
    while (true) {
        budget.check();
        const auto count = pread(fd, buffer, sizeof(buffer), offset);
        if (count < 0 && errno == EINTR) continue;
        if (count < 0) throw std::runtime_error("cannot read optimality worker result");
        if (!count) break;
        text.append(buffer, size_t(count)); offset += count;
    }
    std::istringstream input(text);
    OmtOptimalityResult result;
    std::string magic;
    unsigned version;
    size_t size;
    if (!(input >> magic >> version) || magic != "NIA_OMT_PROBE" || version != 2 ||
        !(input >> result.proved >> result.queries >> std::quoted(result.status)
                >> std::quoted(result.reason) >> result.candidate_available
                >> std::quoted(result.candidate_value) >> size) || size > variables)
        throw std::runtime_error("invalid optimality worker result");
    result.candidate.resize(size);
    for (auto& value : result.candidate) {
        budget.check();
        std::string decimal;
        if (!(input >> decimal) || !parse_omt_integer(decimal, value))
            throw std::runtime_error("invalid native assignment in optimality worker result");
    }
    size_t guard_count = 0;
    if (!(input >> guard_count) || guard_count > max_guard_literals ||
        (guard_count > 0) != (result.status == "guard_bound") || (guard_count > 0 && result.proved))
        throw std::runtime_error("invalid conditional bound in optimality worker result");
    result.guard_literals.resize(guard_count);
    for (auto& id : result.guard_literals) {
        if (!(input >> id) || !id) throw std::runtime_error("invalid guard literal in optimality worker result");
    }
    input >> std::ws;
    if (!input.eof() || (result.candidate_available && size != variables) ||
        (!result.candidate_available && size != 0))
        throw std::runtime_error("incomplete native assignment in optimality worker result");
    budget.check();
    return result;
}
void kill_and_reap(pid_t worker) {
    // The worker has no subprocesses. SIGKILL also interrupts Z3 phases whose
    // advisory :timeout does not return promptly (and blocking source reads).
    kill(worker, SIGKILL);
    int status;
    while (waitpid(worker, &status, 0) < 0 && errno == EINTR) {}
}
}

OmtIncumbentSearchResult seek_omt_incumbent(
    const ls_solver& solver, const std::vector<__int128_t>& anchor, const std::string& incumbent,
    OmtIncumbentSearch method, double seconds) {
    OmtIncumbentSearchResult result;
    if (method == OmtIncumbentSearch::disabled || !std::isfinite(seconds) || seconds <= 0 ||
        !solver.omt_loaded || anchor.size() != solver._num_vars || anchor.empty()) return result;

    struct alignas(__int128_t) Checkpoint {
        std::atomic<unsigned> slot{0};
        unsigned queries = 0, neighborhoods = 0;
    };
    static_assert(std::atomic<unsigned>::is_always_lock_free, "worker index must be lock-free");
    if (anchor.size() > (SIZE_MAX - sizeof(Checkpoint)) / (2 * sizeof(__int128_t)))
        throw std::runtime_error("native incumbent checkpoint is too large");
    const size_t bytes = anchor.size() * sizeof(__int128_t);
    const size_t length = sizeof(Checkpoint) + 2 * bytes;
    Budget budget(seconds);
    void* address = mmap(nullptr, length, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    if (address == MAP_FAILED) throw std::runtime_error("cannot allocate native incumbent checkpoint");
    auto release = [length](void* ptr) { munmap(ptr, length); };
    const std::unique_ptr<void, decltype(release)> mapping(address, release);
    auto* checkpoint = new (address) Checkpoint;
    auto* values = reinterpret_cast<char*>(checkpoint + 1);
    const pid_t owner = getpid();
    const pid_t worker = fork();
    if (worker < 0) throw std::runtime_error("cannot fork native incumbent search");
    if (worker == 0) {
        if (prctl(PR_SET_PDEATHSIG, SIGKILL, 0L, 0L, 0L) != 0 || getppid() != owner) _exit(122);
        try {
            auto publish = [&](const std::vector<__int128_t>& candidate) {
                if (candidate.size() != anchor.size() || budget.remaining() <= 0) return;
                const auto next = checkpoint->slot.load(std::memory_order_relaxed) == 1 ? 2u : 1u;
                std::memcpy(values + (next - 1) * bytes, candidate.data(), bytes);
                if (budget.remaining() > 0) checkpoint->slot.store(next, std::memory_order_release);
            };
            search_omt_native_incumbent(solver, anchor, incumbent, method, budget.remaining(),
                                        checkpoint->queries, checkpoint->neighborhoods, publish);
            _exit(0);
        } catch (...) { _exit(121); }
    }

    int status = 0;
    while (true) {
        const double remaining = budget.remaining();
        if (remaining <= 0) {
            kill_and_reap(worker);
            result.timed_out = true;
            break;
        }
        const auto waited = waitpid(worker, &status, WNOHANG);
        if (waited == worker) {
            if (!WIFEXITED(status) || WEXITSTATUS(status) != 0)
                throw std::runtime_error("native incumbent search worker failed");
            break;
        }
        if (waited < 0 && errno == EINTR) continue;
        if (waited < 0) {
            kill_and_reap(worker);
            throw std::runtime_error("cannot wait for native incumbent search");
        }
        const timespec pause{0, long(std::min(.001, remaining) * 1e9)};
        nanosleep(&pause, nullptr);
    }
    result.queries = checkpoint->queries;
    result.neighborhoods = checkpoint->neighborhoods;
    const auto last = checkpoint->slot.load(std::memory_order_acquire);
    if (last != 0) {
        // A killed worker cannot corrupt the previous published candidate.
        result.candidate.resize(anchor.size());
        std::memcpy(result.candidate.data(), values + (last - 1) * bytes, bytes);
    }
    return result;
}

static OmtOptimalityResult run_isolated_source_query(const ls_solver& solver, const std::string& best,
                                       double seconds, const std::string& query_output, QueryMode mode,
                                       bool finite_cutset = false,
                                       unsigned smt_exchange = 0,
                                       bool isolate_context = false,
                                       bool objective_slice = false, double objective_slice_budget_seconds = 2.0,
                                       double advisory_share = 0, double bv_seconds = 0, bool guarded_product = false,
                                       bool plain_z3_proof = false, bool residue_bound_proof = false,
                                       const OmtSlicePressure& slice_pressure = {},
                                       const OmtCertifiedBound& certified_bound = {},
                                       const std::vector<int>& guard_literals = {},
                                       const OmtBranchActivity& branch_activity = {},
                                       const std::vector<__int128_t>* quadratic_anchor = nullptr) {
    OmtOptimalityResult result;
    Budget budget(seconds);
    if (!std::isfinite(seconds) || seconds <= 0) {
        result.status = "budget";
        result.seconds = budget.elapsed();
        return result;
    }
    if (smt_exchange > 1) {
        result.status = "error";
        result.reason = "invalid SMT exchange mode: expected 0 or 1";
        return result;
    }
    if (!valid_advisory_share(advisory_share)) {
        result.status = "error";
        result.reason = "advisory share must be zero or a finite fraction strictly between zero and one";
        return result;
    }
    if (!valid_bv_seconds(bv_seconds)) {
        result.status = "error";
        result.reason = "BV seconds must be zero or finite in [0.001,1200]";
        return result;
    }
    pid_t worker = -1;
    bool reaped = false;
    std::unique_ptr<ResultFile> file;
    try {
        budget.check();
        file = std::make_unique<ResultFile>();
        budget.check();
        worker = fork();
        if (worker < 0) throw std::runtime_error("cannot fork optimality worker");
        if (worker == 0) {
            // A fresh context is constructed inside run_probe; no inherited Z3
            // object is reused. _exit avoids parent/global cleanup in the child.
            try {
                const double initial_window = advisory_share > 0 ? std::max(0., budget.remaining()) : 0;
                write_result(file->fd, run_probe(solver, best, budget, query_output, file->fd, mode,
                                                finite_cutset,smt_exchange,isolate_context,objective_slice,objective_slice_budget_seconds,advisory_share,initial_window,bv_seconds,guarded_product,plain_z3_proof,residue_bound_proof,slice_pressure,certified_bound,guard_literals,branch_activity,quadratic_anchor));
                _exit(0);
            } catch (...) { _exit(121); }
        }
        int status = 0;
        while (true) {
            budget.check();
            const auto answer = waitpid(worker, &status, WNOHANG);
            if (answer == worker) { reaped = true; break; }
            if (answer < 0 && errno == EINTR) continue;
            if (answer < 0) throw std::runtime_error("cannot wait for optimality worker");
            const double pause = std::min(0.002, std::max(0., budget.remaining()));
            const timespec delay{0, long(pause * 1e9)};
            nanosleep(&delay, nullptr);
        }
        budget.check();
        if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
            result.status = "error";
            result.reason = WIFSIGNALED(status)
                ? "optimality worker terminated by signal " + std::to_string(WTERMSIG(status))
                : "optimality worker exited with code " + std::to_string(WEXITSTATUS(status));
        } else result = read_result(file->fd, solver._num_vars, budget);
    } catch (const Expired&) {
        if (worker > 0 && !reaped) { kill_and_reap(worker); reaped = true; }
        result = OmtOptimalityResult{};
        result.status = "budget";
        result.reason = "finite optimality probe exhausted its hard wallclock allowance";
    } catch (const std::exception& error) {
        if (worker > 0 && !reaped) { kill_and_reap(worker); reaped = true; }
        result = OmtOptimalityResult{};
        result.status = "error";
        result.reason = error.what();
    }
    if (file) {
        uint64_t queries = 0;
        if (pread(file->fd, &queries, sizeof(queries), 0) == sizeof(queries))
            result.queries = std::max(result.queries, unsigned(std::min<uint64_t>(queries, 1)));
    }
    result.seconds = budget.elapsed();
    if (result.seconds >= seconds && (result.proved || result.candidate_available || !result.guard_literals.empty())) {
        result.proved = false;
        result.candidate_available = false;
        result.candidate.clear();
        result.candidate_value.clear();
        result.guard_literals.clear();
        result.status = "budget";
        result.reason = "finite optimality result arrived after its hard wallclock allowance";
    }
    return result;
}
OmtOptimalityResult prove_omt_optimality(const ls_solver& solver, const std::string& best,
                                       double seconds, const std::string& query_output, bool finite_cutset,
                                       unsigned smt_exchange, bool isolate_context,
                                       bool objective_slice, double objective_slice_budget_seconds,
                                       double advisory_share, double bv_seconds, bool guarded_product,
                                       bool plain_z3_proof, bool residue_bound_proof,
                                       const OmtSlicePressure& slice_pressure,
                                       const OmtCertifiedBound& certified_bound,
                                       const OmtBranchActivity& branch_activity) {
    return run_isolated_source_query(solver, best, seconds, query_output, QueryMode::strict_improvement,
                                    finite_cutset,smt_exchange,isolate_context,objective_slice,objective_slice_budget_seconds,advisory_share,bv_seconds,guarded_product,plain_z3_proof,residue_bound_proof,slice_pressure,certified_bound,{},branch_activity);
}
OmtOptimalityResult find_omt_feasible(const ls_solver& solver, double seconds,
                                     const std::string& query_output) {
    auto result = run_isolated_source_query(solver, {}, seconds, query_output, QueryMode::feasibility);
    result.proved = false;
    return result;
}
OmtOptimalityResult prove_omt_guard_bound(const ls_solver& solver, const std::string& best,
                                        const std::vector<int>& literals, double seconds,
                                        const std::string& query_output) {
    if (literals.empty() || literals.size() > max_guard_literals) {
        OmtOptimalityResult result;
        result.status = "unsupported";
        result.reason = "condition list must contain one to six signed literals";
        return result;
    }
    return run_isolated_source_query(solver, best, seconds, query_output, QueryMode::guarded_improvement,
                                    false, 0, false, false, 2, 0, 0, false, false, false, {}, {}, literals);
}
OmtOptimalityResult prove_omt_projected_bound(const ls_solver& solver, const std::string& best,
                                            double seconds, const std::string& query_output) {
    return run_isolated_source_query(solver, best, seconds, query_output, QueryMode::projected_improvement);
}
OmtOptimalityResult prove_omt_integer_budget_bound(const ls_solver& solver, const std::string& best,
                                                 double seconds, const std::string& query_output) {
    return run_isolated_source_query(solver, best, seconds, query_output, QueryMode::integer_budget_improvement);
}
OmtOptimalityResult prove_omt_symbolic_cover(const ls_solver& solver, const std::string& best,
                                           double seconds, const std::string& query_output) {
    return run_isolated_source_query(solver, best, seconds, query_output, QueryMode::symbolic_cover_improvement);
}
OmtOptimalityResult check_omt_product_threshold(const ls_solver& solver, const std::string& best,
                                               double seconds, const std::string& query_output,
                                               bool recover_model) {
    const auto mode=recover_model?QueryMode::product_threshold_witness:QueryMode::product_threshold_improvement;
    return run_isolated_source_query(solver,best,seconds,query_output,mode);
}
OmtOptimalityResult prove_omt_quadratic_ellipsoid(const ls_solver& solver, const std::string& best,
                                               const std::vector<__int128_t>& anchor, double seconds,
                                               const std::string& query_output) {
    return run_isolated_source_query(solver, best, seconds, query_output, QueryMode::quadratic_improvement,
                                     false, 0, false, false, 2, 0, 0, false, false, false, {}, {}, {}, {}, &anchor);
}
struct OmtOptimalitySession::Impl {
    const ls_solver& solver;
    bool finite_cutset;
    unsigned smt_exchange;
    bool isolate_context, objective_slice, guarded_product, plain_z3_proof, residue_bound_proof;
    bool independent_optimize, seed_optimize_bound;
    double objective_slice_budget_seconds, advisory_share, bv_seconds;
    std::string best, query_output;
    OmtCertifiedBound certified_bound;
    std::unique_ptr<ResultFile> file;
    pid_t worker = -1;
    bool stopped = false, ready = false;
    int completion_status = 0;
    unsigned starts = 0, resumes = 0;
    explicit Impl(const ls_solver& value, bool cutset, unsigned smt,
                           bool isolate, bool slice, double slice_budget, double share, double bv, bool product,
                           bool plain, bool residue, bool independent, bool seed_bound)
        : solver(value), finite_cutset(cutset), smt_exchange(smt),
          isolate_context(isolate), objective_slice(slice), guarded_product(product), plain_z3_proof(plain),
          residue_bound_proof(residue), independent_optimize(independent), seed_optimize_bound(seed_bound),
          objective_slice_budget_seconds(slice_budget), advisory_share(share), bv_seconds(bv) {
        if (smt > 1)
            throw std::invalid_argument("invalid SMT exchange mode: expected 0 or 1");
        if (seed_bound && !independent)
            throw std::invalid_argument("Optimize bound requires standard Optimize");
        if (plain && (cutset || smt || isolate || slice || slice_budget != 2.0 || share != 0 || bv != 0 || product || residue))
            throw std::invalid_argument("plain Z3 proof conflicts with auxiliary proof options");
        if (!valid_advisory_share(share))
            throw std::invalid_argument("advisory share must be zero or a finite fraction strictly between zero and one");
        if (!valid_bv_seconds(bv))
            throw std::invalid_argument("BV seconds must be zero or finite in [0.001,1200]");
    }
    ~Impl() { reset(); }
    void reset() {
        if (worker > 0) kill_and_reap(worker);
        worker = -1; stopped = ready = false;
        file.reset(); best.clear(); query_output.clear(); certified_bound = {};
    }
    void completed(int status) {
        worker = -1; stopped = false; ready = true;
        completion_status = status;
    }
    void pause() {
        if (worker <= 0 || stopped) return;
        // Confirmation is required: merely sending SIGSTOP still permits the
        // worker to consume CPU after this API returns to local search.
        if (kill(worker, SIGSTOP) < 0 && errno != ESRCH)
            throw std::runtime_error("cannot pause optimality session worker");
        int status;
        for (;;) {
            const auto answer = waitpid(worker, &status, WUNTRACED);
            if (answer < 0 && errno == EINTR) continue;
            if (answer < 0) throw std::runtime_error("cannot confirm paused optimality session worker");
            if (WIFSTOPPED(status)) { stopped = true; return; }
            if (WIFEXITED(status) || WIFSIGNALED(status)) { completed(status); return; }
        }
    }
    OmtOptimalityResult run(const std::string& incumbent, double seconds, const std::string& output,
                            const OmtSlicePressure& slice_pressure, const OmtCertifiedBound& proved,
                            const OmtBranchActivity& branch_activity) {
        OmtOptimalityResult result;
        Budget slice(seconds);
        if (!std::isfinite(seconds) || seconds <= 0) {
            result.status = "budget"; result.seconds = slice.elapsed(); return result;
        }
        try {
            if (!independent_optimize || seed_optimize_bound) exact_integer(incumbent);
            if (independent_optimize && !proved.value.empty())
                throw std::invalid_argument("a certified gap requires strict-bound proof search");
            slice.check();
            if ((!independent_optimize && incumbent != best) || output != query_output || proved != certified_bound)
                reset();
            if (!file) {
                if (!independent_optimize || seed_optimize_bound) best = incumbent;
                query_output = output;
                certified_bound = proved;
                file = std::make_unique<ResultFile>();
                slice.check();
                const pid_t owner = getpid();
                worker = fork();
                if (worker < 0) throw std::runtime_error("cannot fork optimality session worker");
                if (worker == 0) {
                    // The caller may be killed without running its session
                    // destructor. SIGKILL also terminates a SIGSTOP'ed worker.
                    // Check the captured parent after arming the signal to
                    // cover a parent exit between fork() and prctl().
                    if (prctl(PR_SET_PDEATHSIG, SIGKILL, 0L, 0L, 0L) != 0) _exit(122);
                    if (getppid() != owner) _exit(123);
                    try {
                        // Paused wall time must never expire an internal Z3 or
                        // parsing budget. Only the parent's run() allowances
                        // and outer per-instance deadline govern this worker.
                        Budget unlimited(std::numeric_limits<double>::infinity());
                        if (independent_optimize) {
                            write_result(file->fd, run_probe(solver, best, unlimited, output, file->fd,
                                                            QueryMode::independent_optimization));
                        } else {
                            const double initial_window = advisory_share > 0 ? std::max(0., slice.remaining()) : 0;
                            write_result(file->fd, run_probe(solver, best, unlimited, output,
                                                            file->fd, QueryMode::strict_improvement,
                                                            finite_cutset,smt_exchange,isolate_context,objective_slice,objective_slice_budget_seconds,advisory_share,initial_window,bv_seconds,guarded_product,plain_z3_proof,residue_bound_proof,slice_pressure,certified_bound,{},branch_activity));
                        }
                        _exit(0);
                    } catch (...) { _exit(121); }
                }
                ++starts;
            } else if (stopped) {
                slice.check();
                if (kill(worker, SIGCONT) < 0 && errno != ESRCH)
                    throw std::runtime_error("cannot resume optimality session worker");
                stopped = false; ++resumes;
            }
            while (!ready) {
                slice.check();
                int status;
                const auto answer = waitpid(worker, &status, WNOHANG);
                if (answer == worker) { completed(status); break; }
                if (answer < 0 && errno == EINTR) continue;
                if (answer < 0) throw std::runtime_error("cannot wait for optimality session worker");
                const double pause = std::min(.002, std::max(0., slice.remaining()));
                const timespec delay{0, long(pause * 1e9)};
                nanosleep(&delay, nullptr);
            }
            slice.check();
            if (!WIFEXITED(completion_status) || WEXITSTATUS(completion_status) != 0) {
                result.status = "error";
                result.reason = WIFSIGNALED(completion_status)
                    ? "optimality session worker terminated by signal " + std::to_string(WTERMSIG(completion_status))
                    : "optimality session worker exited with code " + std::to_string(WEXITSTATUS(completion_status));
            } else result = read_result(file->fd, solver._num_vars, slice);
            slice.check();
        } catch (const Expired&) {
            result = OmtOptimalityResult{};
            result.status = "budget";
            result.reason = "optimality session paused at its wallclock slice boundary";
            try { pause(); }
            catch (const std::exception& error) { reset(); result.status = "error"; result.reason = error.what(); }
        } catch (const std::exception& error) {
            reset(); result = OmtOptimalityResult{};
            result.status = "error"; result.reason = error.what();
        }
        if (file) {
            uint64_t queries = 0;
            if (pread(file->fd, &queries, sizeof(queries), 0) == sizeof(queries))
                result.queries = std::max(result.queries, unsigned(std::min<uint64_t>(queries, 1)));
        }
        result.seconds = slice.elapsed();
        if (result.seconds >= seconds && (result.proved || result.candidate_available)) {
            // The result file remains ready for the next slice. Do not accept
            // an answer outside this allowance or silently discard its state.
            result = OmtOptimalityResult{};
            result.status = "budget";
            result.reason = "optimality session result arrived after its wallclock slice";
            result.seconds = slice.elapsed();
        }
        return result;
    }
};
OmtOptimalitySession::OmtOptimalitySession(const ls_solver& solver, bool cutset, unsigned smt,
                                             bool isolate, bool slice, double slice_budget,
                                             double advisory_share, double bv_seconds, bool guarded_product,
                                             bool plain_z3_proof, bool residue_bound_proof, bool independent_optimize,
                                             bool seed_optimize_bound)
    : impl_(std::make_unique<Impl>(solver, cutset, smt,isolate,slice,slice_budget,advisory_share,bv_seconds,
                                  guarded_product,plain_z3_proof,residue_bound_proof,
                                  independent_optimize,seed_optimize_bound)) {}
OmtOptimalitySession::~OmtOptimalitySession() = default;
OmtOptimalityResult OmtOptimalitySession::run(const std::string& best, double seconds,
                                             const std::string& output,
                                             const OmtSlicePressure& slice_pressure,
                                             const OmtCertifiedBound& certified_bound,
                                             const OmtBranchActivity& branch_activity) {
    return impl_->run(best, seconds, output, slice_pressure, certified_bound, branch_activity);
}
void OmtOptimalitySession::reset() { impl_->reset(); }
unsigned OmtOptimalitySession::starts() const { return impl_->starts; }
unsigned OmtOptimalitySession::resumes() const { return impl_->resumes; }
bool OmtOptimalitySession::paused() const { return impl_->stopped; }
}
