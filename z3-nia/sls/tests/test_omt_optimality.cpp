#include "../src/nia_ls.h"
#include "../src/nia_omt_optimality.h"
#include "../src/nia_omt_input.h"
#include <z3++.h>
#include <cmath>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <limits>
#include <sstream>
#include <string>
#include <unistd.h>
#include <fcntl.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <sys/prctl.h>
#include <signal.h>
#include <cerrno>
#include <chrono>

namespace {
int failures = 0;
void check(bool condition, const std::string& message) {
    if (!condition) { ++failures; std::cerr << "FAIL: " << message << '\n'; }
}
std::string read(const std::string& path) {
    std::ifstream input(path);
    return std::string(std::istreambuf_iterator<char>(input), std::istreambuf_iterator<char>());
}
struct Fixture {
    nia::ls_solver s{3, 0, true};
    std::string directory, source, query;
    Fixture(const std::string& text, const std::string& objective = "x", const std::string& direction = "min") {
        char path[] = "/tmp/omt-optimality-test-XXXXXX";
        char* created = mkdtemp(path);
        if (!created) throw std::runtime_error("mkdtemp failed");
        directory = created; source = directory + "/original.smt2"; query = directory + "/proof.smt2";
        std::ofstream(source) << text;
        s.omt_loaded = true; s.omt_source = source;
        s.omt_original_objective = objective; s.omt_direction = direction;
        // Intentionally no usable preprocessed formula/model. A proof must
        // obtain the complete hard problem and objective from the source.
        s._num_vars = 0; s.omt_objective_constant = 777;
    }
    void native(const std::string& body) {
        auto hex = [](const std::string& value) {
            const char* digits = "0123456789abcdef";
            std::string out;
            for (const unsigned char ch : value) { out += digits[ch >> 4]; out += digits[ch & 15]; }
            return out;
        };
        std::istringstream stream("NIA_LS_OMT 1\nSTATUS ready\nSOURCE " + hex(source)
            + "\nORIGINAL_OBJECTIVE " + hex(s.omt_original_objective)
            + "\nDIRECTION " + s.omt_direction + "\n" + body + "\nEND\n");
        std::string error;
        s.omt_loaded = false;
        if (!s.load_omt_instance(stream, error)) throw std::runtime_error("native fixture: " + error);
    }
    ~Fixture() { std::filesystem::remove_all(directory); }
    nia::OmtOptimalityResult run(const std::string& best, const std::string& expected) {
        const auto before = read(source);
        auto result = nia::prove_omt_optimality(s, best, 2, query);
        check(result.status == expected, "expected " + expected + ", got " + result.status + ": " + result.reason);
        check(result.proved == (expected == "proved"), "UNSAT alone sets proved");
        check(std::isfinite(result.seconds) && result.seconds >= 0, "probe reports finite elapsed time");
        check(!result.proved || result.seconds < 2, "proof finishes within the complete probe allowance");
        check(read(source) == before, "original source is immutable");
        if (expected == "proved" || expected == "sat") {
            check(result.queries == 1, "exactly one ordinary SMT query is counted");
            check(std::filesystem::is_regular_file(query), "actual query retained for independent audit");
            if (std::filesystem::is_regular_file(query)) {
                z3::context context; z3::solver audit(context);
                audit.from_file(query.c_str());
                const auto answer = audit.check();
                check(answer == (expected == "proved" ? z3::unsat : z3::sat), "retained complete query reproduces the result");
                const auto text = read(query);
                check(text.find("minimize") == std::string::npos && text.find("maximize") == std::string::npos,
                      "saved query is plain SMT, never an optimization check");
            }
        }
        return result;
    }
};
void finite_minimum_and_maximum() {
    Fixture minimum("(declare-const x Int) (assert (>= x 0)) (minimize x) (check-sat) (get-model) (get-objectives)");
    minimum.run("0", "proved");
    minimum.run("1", "sat");
    Fixture maximum("(declare-const x Int) (assert (<= x 10)) (maximize x) (check-sat) (get-objectives)", "x", "max");
    maximum.run("10", "proved");
    maximum.run("9", "sat");
    Fixture unbounded("(declare-const x Int) (minimize x) (check-sat)");
    unbounded.run("0", "sat");
    Fixture negative("(declare-const x Int) (assert (<= x (- 10))) (maximize x) (check-sat)", "x", "max");
    negative.run("-10", "proved");
    negative.run("-11", "sat");
}
void complete_formula_and_eliminated_objectives() {
    Fixture disjunction("(declare-const x Int) (declare-const b Bool) "
        "(assert (or (and b (= x 0)) (and (not b) (= x (- 1))))) (minimize x) (check-sat)");
    disjunction.s._solution = {0, 1};
    disjunction.run("0", "sat");
    disjunction.run("-1", "proved");
    Fixture eliminated("(declare-const x Int) (assert (= x 7)) (minimize x) (check-sat)");
    eliminated.run("7", "proved");
    Fixture constant("(assert true) (minimize 7) (check-sat)", "7");
    constant.run("7", "proved");
    Fixture max_constant("(assert true) (maximize (- 7)) (check-sat)", "(- 7)", "max");
    max_constant.run("-7", "proved");
    Fixture defined("(define-fun cost () Int 12) (assert true) (minimize cost) (check-sat)", "cost");
    defined.run("12", "proved");
    Fixture nonlinear("(declare-const x Int) (assert (>= (* x x) 4)) (minimize (* x x)) (check-sat)", "(* x x)");
    nonlinear.run("4", "proved");
}
void safe_parser_and_exact_incumbents() {
    Fixture quoted("; (maximize bogus)\n(set-option :timeout 0) (set-option :opt.priority pareto) "
        "(set-info :notes \"a ; (quoted \"\"string\"\")\") "
        "(declare-const |x ; ()| Int) (assert (>= |x ; ()| 2)) "
        "(minimize ; comment\n |x ; ()|) (check-sat) (get-objectives) (echo \"do not execute\")",
        "|x ; ()|");
    quoted.run("2", "proved");
    if (std::filesystem::exists(quoted.query)) {
        const auto text = read(quoted.query);
        check(text.find("pareto") == std::string::npos && text.find("do not execute") == std::string::npos,
              "source solver options/output commands cannot alter or execute proof queries");
    }
    const std::string huge = "10000000000000000000000000000000000000000000000000000000000000000000000000000000000";
    Fixture exact("(declare-const x Int) (assert (>= x " + huge + ")) (minimize x) (check-sat)");
    exact.run(huge, "proved");
    exact.run(huge + "0", "sat");
    for (const auto& malformed : {"", "1.5", "1e3", "(- 1)", "--2", "nan", "0) (assert false)"}) {
        auto result = nia::prove_omt_optimality(exact.s, malformed, 1, exact.query);
        check(!result.proved && result.status == "error" && result.queries == 0,
              "incumbent must be a safe exact decimal integer");
    }
}
void reject_unsafe_or_changed_sources() {
    const std::string prefix = "(declare-const x Int) (assert (>= x 0)) ";
    for (const char* tail : {"(minimize x) (maximize x) (check-sat)",
                                  "(minimize x) (check-sat) (check-sat)",
                                  "(push 1) (minimize x) (check-sat)",
                                  "(minimize x) (check-sat) (assert false)",
                                  "(assert-soft (> x 0)) (minimize x) (check-sat)",
                                  "(minimize x) (reset) (check-sat)",
                                  "(minimize x) (check-sat-assuming ())"}) {
        Fixture bad(prefix + tail);
        auto result = bad.run("0", "error");
        check(result.queries == 0, "unsupported source never starts a proof query");
    }
    Fixture direction(prefix + "(maximize x) (check-sat)");
    direction.run("0", "error");
    Fixture objective(prefix + "(minimize (+ x 1)) (check-sat)");
    objective.run("0", "error");
    Fixture malformed("(declare-const x Int) (assert (>= x 0) (minimize x)");
    malformed.run("0", "error");
    Fixture semantic("(declare-const x Int) (assert (= x missing)) (minimize x) (check-sat)");
    semantic.run("0", "error");
    Fixture absent(prefix + "(minimize x) (check-sat)");
    absent.s.omt_source += ".missing";
    absent.run("0", "error");
}
void sat_native_candidates() {
    Fixture minimum("(declare-const x Int) (assert (>= x 0)) (minimize x) (check-sat)");
    minimum.native("VARIABLES 1\n0 I 78\nLITERALS 1\n1 L 0 1\n-1 1 0 1\n"
                   "CLAUSES 1\n1 1\nOBJECTIVE 0 1\n1 1 0 1");
    const auto lower = minimum.run("10", "sat");
    check(lower.candidate_available && lower.candidate.size() == 1 && lower.candidate[0] >= 0
          && lower.candidate[0] < 10, "SAT min probe recovers a complete strictly better native assignment");
    check(lower.candidate_available && lower.candidate_value == nia::format_omt_integer(lower.candidate[0]),
          "SAT min probe returns the exact original/native objective");
    Fixture maximum("(declare-const x Int) (assert (<= x 10)) (maximize x) (check-sat)", "x", "max");
    maximum.native("VARIABLES 1\n0 I 78\nLITERALS 1\n1 L -10 1\n1 1 0 1\n"
                   "CLAUSES 1\n1 1\nOBJECTIVE 0 1\n1 1 0 1");
    const auto upper = maximum.run("9", "sat");
    check(upper.candidate_available && upper.candidate.size() == 1 && upper.candidate[0] == 10
          && upper.candidate_value == "10", "SAT max probe keeps the original objective sign");

    Fixture auxiliary("(declare-const x Int) (assert (>= x 0)) (minimize x) (check-sat)");
    auxiliary.native("VARIABLES 3\n0 I 78\n1 I 6b2130\n2 B 6175782d626f6f6c\n"
        "LITERALS 3\n1 L 0 1\n-1 1 0 1\n2 E -1 2\n1 1 1 1\n-1 1 0 1\n3 B 2\n"
        "CLAUSES 3\n1 1\n1 2\n1 3\nOBJECTIVE 0 1\n1 1 0 1");
    const auto completed = auxiliary.run("10", "sat");
    check(completed.candidate_available && completed.candidate.size() == 3
          && completed.candidate[1] == completed.candidate[0] + 1 && completed.candidate[2] == 1,
          "SAT original model completes arithmetic and Boolean native auxiliaries");

    Fixture eliminated("(declare-const x Int) (declare-const cost Int) (assert (= cost (* x x))) "
        "(minimize cost) (check-sat)", "cost");
    eliminated.native("VARIABLES 1\n0 I 78\nLITERALS 0\nCLAUSES 0\nOBJECTIVE 0 1\n1 1 0 2");
    const auto rewritten = eliminated.run("10", "sat");
    check(rewritten.candidate_available && rewritten.candidate.size() == 1
          && rewritten.candidate_value == nia::format_omt_integer(rewritten.candidate[0] * rewritten.candidate[0]),
          "SAT original cost recovers a native objective whose cost symbol was eliminated");

    Fixture negative("(declare-const x Int) (assert (<= x (- 10))) (maximize x) (check-sat)", "x", "max");
    negative.native("VARIABLES 1\n0 I 78\nLITERALS 1\n1 L 10 1\n1 1 0 1\n"
                    "CLAUSES 1\n1 1\nOBJECTIVE 0 1\n1 1 0 1");
    const auto signed_maximum = negative.run("-11", "sat");
    check(signed_maximum.candidate_available && signed_maximum.candidate_value == "-10",
          "SAT maximize negative objectives preserve their original sign");

    const std::string value = "1000000000000000000000000000000"; // within signed 128
    const std::string square = "1" + std::string(60, '0'); // exact objective exceeds signed 128
    Fixture wide("(declare-const x Int) (assert (= x " + value + ")) (minimize (* x x)) (check-sat)", "(* x x)");
    wide.native("VARIABLES 1\n0 I 78\nLITERALS 1\n1 E -" + value + " 1\n1 1 0 1\n"
                "CLAUSES 1\n1 1\nOBJECTIVE 0 1\n1 1 0 2");
    const auto large = wide.run("1" + std::string(59, '0') + "1", "sat");
    check(large.candidate_available && large.candidate_value == square,
          "SAT bridge supports arbitrary precision objective values with signed128 variables");

    const std::string outside = "170141183460469231731687303715884105728";
    Fixture overflow("(declare-const x Int) (assert (>= x " + outside + ")) (minimize x) (check-sat)");
    overflow.native("VARIABLES 1\n0 I 78\nLITERALS 0\nCLAUSES 0\nOBJECTIVE 0 1\n1 1 0 1");
    const auto rejected = overflow.run("170141183460469231731687303715884105729", "sat");
    check(!rejected.candidate_available && rejected.candidate.empty() && !rejected.reason.empty(),
          "SAT outside native signed128 range remains unproved SAT with an explicit rejected candidate");
}
void source_feasibility_without_an_incumbent() {
    for (const std::string direction : {"min", "max"}) {
        const bool minimize = direction == "min";
        const std::string value = minimize ? "7" : "-7";
        Fixture fixture("(declare-const x Int) (assert (= x " + (minimize ? std::string("7") : "(- 7)")
            + ")) (" + (minimize ? "minimize" : "maximize") + " x) (check-sat)", "x", direction);
        fixture.native("VARIABLES 1\n0 I 78\nLITERALS 1\n1 E " + (minimize ? std::string("-7") : "7")
            + " 1\n1 1 0 1\nCLAUSES 1\n1 1\nOBJECTIVE 0 1\n1 1 0 1");
        const auto before = read(fixture.source);
        const auto result = nia::find_omt_feasible(fixture.s, 2, fixture.query);
        check(result.status == "sat" && !result.proved && result.queries == 1,
              "source feasibility SAT never claims optimality for " + direction);
        check(result.candidate_available && result.candidate.size() == 1
              && result.candidate_value == value
              && nia::format_omt_integer(result.candidate[0]) == value,
              "source feasibility returns a complete exact native model for " + direction);
        check(read(fixture.source) == before, "source feasibility leaves original source unchanged");
        z3::context context; z3::solver query(context); query.from_file(fixture.query.c_str());
        check(query.check() == z3::sat, "feasibility query has no accidental strict objective bound");
        const auto text = read(fixture.query);
        check(text.find("minimize") == std::string::npos && text.find("maximize") == std::string::npos,
              "source feasibility exports ordinary hard-constraint SMT");
    }
    Fixture unsat("(declare-const x Int) (assert (>= x 0)) (assert (< x 0)) (minimize x) (check-sat)");
    const auto no_model = nia::find_omt_feasible(unsat.s, 2, unsat.query);
    check(no_model.status == "unsat" && !no_model.proved && !no_model.candidate_available
          && no_model.candidate.empty() && no_model.queries == 1,
          "original hard UNSAT is never an A2 optimality proof without an incumbent");
    Fixture mismatched("(declare-const x Int) (assert (= x 7)) (minimize x) (check-sat)");
    mismatched.native("VARIABLES 1\n0 I 78\nLITERALS 1\n1 E -8 1\n1 1 0 1\n"
                      "CLAUSES 1\n1 1\nOBJECTIVE 0 1\n1 1 0 1");
    const auto rejected = nia::find_omt_feasible(mismatched.s, 2, mismatched.query);
    check(rejected.status == "sat" && !rejected.proved && !rejected.candidate_available
          && rejected.candidate.empty() && !rejected.reason.empty(),
          "source feasibility cannot publish an incompatible native model");
}
void source_feasibility_budget_and_missing_input() {
    Fixture fixture("(declare-const x Int) (minimize x) (check-sat)");
    for (double budget : {0., -1., 1e-300, std::numeric_limits<double>::quiet_NaN(), std::numeric_limits<double>::infinity()}) {
        const auto result = nia::find_omt_feasible(fixture.s, budget, fixture.query);
        check(!result.proved && !result.candidate_available && result.queries == 0 && result.status == "budget",
              "invalid feasibility allowance performs no source query");
    }
    fixture.s.omt_source += ".missing";
    const auto result = nia::find_omt_feasible(fixture.s, 1, fixture.query);
    check(result.status == "error" && !result.proved && !result.candidate_available && result.queries == 0,
          "missing source cannot produce a feasibility model or optimality claim");
}
void hard_wallclock_and_worker_reaping() {
    for (const bool feasibility : {false, true}) {
    Fixture fixture("(declare-const x Int) (assert (>= x 0)) (minimize x) (check-sat)");
    const std::string input = read(fixture.source);
    std::filesystem::remove(fixture.source);
    if (mkfifo(fixture.source.c_str(), 0600) != 0) throw std::runtime_error("mkfifo failed");
    const pid_t writer = fork();
    if (writer < 0) throw std::runtime_error("fixture fork failed");
    if (writer == 0) {
        const int fd = open(fixture.source.c_str(), O_RDWR);
        usleep(800000); // A source read ignores Z3's advisory solver timeout.
        if (fd >= 0) { (void)write(fd, input.data(), input.size()); close(fd); }
        _exit(0);
    }
    const auto began = std::chrono::steady_clock::now();
    auto result = feasibility ? nia::find_omt_feasible(fixture.s, 0.05, fixture.query)
                              : nia::prove_omt_optimality(fixture.s, "0", 0.05, fixture.query);
    const double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - began).count();
    check(result.status == "budget" && !result.proved, "blocked parsing exhausts finite proof allowance");
    check(elapsed < 0.30, "wallclock deadline interrupts a blocked worker rather than waiting for source/Z3");
    int status = 0;
    while (waitpid(writer, &status, 0) < 0 && errno == EINTR) {}
    errno = 0;
    check(waitpid(-1, &status, WNOHANG) == -1 && errno == ECHILD,
          "timed out proof worker is reaped before returning");
    }
}
void budget_and_output_failures() {
    Fixture fixture("(declare-const x Int) (assert (>= x 0)) (minimize x) (check-sat)");
    for (double budget : {0., -1., 1e-300, std::numeric_limits<double>::quiet_NaN(), std::numeric_limits<double>::infinity()}) {
        auto result = nia::prove_omt_optimality(fixture.s, "0", budget, fixture.query);
        check(!result.proved && result.queries == 0 && result.status == "budget", "invalid or expired budget performs no query");
    }
    auto missing = nia::prove_omt_optimality(fixture.s, "0", 1, fixture.directory + "/absent/query.smt2");
    check(!missing.proved && missing.status == "error" && missing.queries == 0, "unwritable audit query cannot claim a proof");
    const auto original = read(fixture.source);
    auto overwrite = nia::prove_omt_optimality(fixture.s, "0", 1, fixture.source);
    check(!overwrite.proved && overwrite.status == "error" && read(fixture.source) == original,
          "query export cannot overwrite original input");
}
struct ChildState {
    pid_t pid = -1;
    char state = '?';
    unsigned long long cpu_ticks = 0;
};
ChildState only_child() {
    ChildState result;
    std::istringstream children(read("/proc/self/task/" + std::to_string(getpid()) + "/children"));
    children >> result.pid;
    const auto text = read("/proc/" + std::to_string(result.pid) + "/stat");
    const auto close = text.rfind(')');
    if (close == std::string::npos) return result;
    std::istringstream fields(text.substr(close + 1));
    std::string item;
    for (unsigned index = 0; fields >> item; ++index) {
        if (index == 0) result.state = item[0];
        if (index == 11 || index == 12) result.cpu_ticks += std::stoull(item);
    }
    return result;
}
void persistent_session_pauses_resumes_and_rebuilds() {
    Fixture fixture("(declare-const x Int) (assert (>= x 0)) (minimize x) (check-sat)");
    std::filesystem::remove(fixture.source);
    if (mkfifo(fixture.source.c_str(), 0600) != 0) throw std::runtime_error("mkfifo failed");
    nia::OmtOptimalitySession session(fixture.s);
    const auto began = std::chrono::steady_clock::now();
    auto first = session.run("0", .025, fixture.query);
    check(first.status == "budget" && !first.proved && !first.candidate_available,
          "session slice exhaustion pauses without publishing a result");
    check(session.starts() == 1 && session.resumes() == 0 && session.paused(),
          "first incomplete session slice starts exactly one paused worker");
    check(std::chrono::duration<double>(std::chrono::steady_clock::now()-began).count() < .3,
          "persistent session enforces its wallclock slice for blocked source input");
    const auto stopped = only_child();
    check(stopped.pid > 0 && stopped.state == 'T', "slice return confirms kernel-stopped worker");
    usleep(50000);
    const auto later = only_child();
    check(later.pid == stopped.pid && later.state == 'T' && later.cpu_ticks == stopped.cpu_ticks,
          "paused worker consumes no CPU between proof slices");
    const auto again = session.run("0", .025, fixture.query);
    check(again.status == "budget" && session.starts() == 1 && session.resumes() == 1 && session.paused(),
          "same incumbent resumes the same solver context instead of restarting");
    const auto rebuilt = session.run("1", .025, fixture.query);
    check(rebuilt.status == "budget" && session.starts() == 2 && session.resumes() == 1 && session.paused(),
          "changed incumbent creates a fresh query rather than resuming a stale bound");
    check(!std::filesystem::exists("/proc/" + std::to_string(stopped.pid)),
          "replacing incumbent kills and reaps its previous paused worker");
    session.reset();
    check(!session.paused() && session.starts() == 2, "reset stops the session without erasing accounting");
    int status = 0; errno = 0;
    check(waitpid(-1, &status, WNOHANG) == -1 && errno == ECHILD,
          "reset reaps all paused session children");
    {
        nia::OmtOptimalitySession cleanup(fixture.s);
        cleanup.run("0", .025, fixture.query);
        check(cleanup.paused(), "destructor fixture has a genuinely stopped live worker");
    }
    errno = 0;
    check(waitpid(-1, &status, WNOHANG) == -1 && errno == ECHILD,
          "session destructor kills and reaps a stopped worker");
}
void persistent_session_worker_dies_with_abrupt_caller() {
    // Become the test worker's temporary subreaper so even a RED implementation
    // can be cleaned up here without leaving an actual orphan after the test.
    int previous_subreaper = 0;
    if (prctl(PR_GET_CHILD_SUBREAPER, &previous_subreaper) || prctl(PR_SET_CHILD_SUBREAPER, 1)) {
        check(false, "can supervise an abrupt caller and its worker for lifecycle test");
        return;
    }
    for (const bool killed : {false, true}) {
        Fixture fixture("(declare-const x Int) (assert (>= x 0)) (minimize x) (check-sat)");
        std::filesystem::remove(fixture.source);
        if (mkfifo(fixture.source.c_str(), 0600)) throw std::runtime_error("mkfifo failed");
        const std::string pidfile = fixture.directory + "/worker.pid";
        const pid_t caller = fork();
        if (caller < 0) throw std::runtime_error("caller fork failed");
        if (caller == 0) {
            nia::OmtOptimalitySession session(fixture.s);
            session.run("0", .025, fixture.query);
            const auto worker = only_child();
            { std::ofstream output(pidfile); output << worker.pid << ' ' << session.paused(); }
            // Both paths intentionally bypass every session destructor.
            if (killed) kill(getpid(), SIGKILL);
            _exit(0);
        }
        int caller_status = 0;
        while (waitpid(caller, &caller_status, 0) < 0 && errno == EINTR) {}
        check(killed ? WIFSIGNALED(caller_status) && WTERMSIG(caller_status) == SIGKILL
                     : WIFEXITED(caller_status) && WEXITSTATUS(caller_status) == 0,
              "lifecycle fixture caller exited without running destructors");
        pid_t worker = -1;
        bool was_paused = false;
        { std::ifstream input(pidfile); input >> worker >> was_paused; }
        check(worker > 0 && was_paused, "abrupt caller fixture leaves a genuinely paused worker");
        int worker_status = 0;
        bool reaped = false;
        const auto deadline = std::chrono::steady_clock::now() + std::chrono::milliseconds(300);
        while (worker > 0 && std::chrono::steady_clock::now() < deadline) {
            const auto answer = waitpid(worker, &worker_status, WNOHANG);
            if (answer == worker) { reaped = true; break; }
            if (answer < 0 && errno != EINTR) break;
            usleep(2000);
        }
        check(reaped && WIFSIGNALED(worker_status) && WTERMSIG(worker_status) == SIGKILL,
              killed ? "paused worker dies automatically when its caller is SIGKILLed"
                     : "paused worker dies automatically when its caller exits abruptly");
        if (worker > 0 && !reaped) {
            kill(worker, SIGKILL);
            while (waitpid(worker, &worker_status, 0) < 0 && errno == EINTR) {}
        }
        int status = 0;
        errno = 0;
        check(waitpid(-1, &status, WNOHANG) == -1 && errno == ECHILD,
              "abrupt caller lifecycle test retains no live children or zombies");
    }
    check(prctl(PR_SET_CHILD_SUBREAPER, previous_subreaper) == 0,
          "lifecycle test restores its original subreaper setting");
}
void persistent_session_returns_exact_results_after_resume() {
    Fixture fixture("(declare-const x Int) (assert (>= x 0)) (minimize x) (check-sat)");
    const auto input = read(fixture.source);
    std::filesystem::remove(fixture.source);
    if (mkfifo(fixture.source.c_str(), 0600) != 0) throw std::runtime_error("mkfifo failed");
    nia::OmtOptimalitySession session(fixture.s);
    const auto pending = session.run("0", .025, fixture.query);
    check(pending.status == "budget" && session.paused(), "FIFO keeps original query pending across slices");
    const auto writer = fork();
    if (writer < 0) throw std::runtime_error("writer fork failed");
    if (writer == 0) {
        const int fd = open(fixture.source.c_str(), O_RDWR);
        if (fd >= 0) {
            const auto written = write(fd, input.data(), input.size());
            (void)written;
            usleep(100000);
            close(fd);
        }
        _exit(0);
    }
    const auto proof = session.run("0", 2, fixture.query);
    check(proof.status == "proved" && proof.proved && proof.queries == 1
          && session.starts() == 1 && session.resumes() == 1 && !session.paused(),
          "resumed original query returns its genuine strict-bound UNSAT proof");
    int status;
    while (waitpid(writer, &status, 0) < 0 && errno == EINTR) {}

    Fixture models("(declare-const x Int) (assert (>= x 0)) (minimize x) (check-sat)");
    models.native("VARIABLES 1\n0 I 78\nLITERALS 1\n1 L 0 1\n-1 1 0 1\n"
                  "CLAUSES 1\n1 1\nOBJECTIVE 0 1\n1 1 0 1");
    nia::OmtOptimalitySession candidates(models.s);
    const auto sat = candidates.run("10", 2, models.query);
    check(sat.status == "sat" && !sat.proved && sat.candidate_available
          && sat.candidate.size() == 1 && sat.candidate[0] >= 0 && sat.candidate[0] < 10
          && sat.candidate_value == nia::format_omt_integer(sat.candidate[0]),
          "persistent SAT model retains complete source/native exact validation");
    const auto optimum = candidates.run("0", 2, models.query);
    check(optimum.proved && optimum.status == "proved" && candidates.starts() == 2,
          "fresh incumbent invalidates the SAT session and obtains its own proof");
}
void independent_optimize_checks_original_direction_and_keeps_one_worker() {
    for (const std::string direction : {"min", "max"}) {
        const bool min = direction == "min";
        Fixture fixture(min
            ? "(declare-const x Int) (assert (>= x 3)) (minimize x) (check-sat)"
            : "(declare-const x Int) (assert (<= x (- 3))) (maximize x) (check-sat)", "x", direction);
        fixture.native("VARIABLES 1\n0 I 78\nLITERALS 1\n" + (min
            ? std::string("1 L 3 1\n-1 1 0 1\n") : std::string("1 L 3 1\n1 1 0 1\n"))
            + "CLAUSES 1\n1 1\nOBJECTIVE 0 1\n1 1 0 1");
        nia::OmtOptimalitySession session(fixture.s, false, 0, false, false, 2., 0., 0.,
                                         false, false, false, true);
        const auto result = session.run(min ? "-120" : "120", 2., fixture.query);
        check(result.proved && result.status == "proved" && result.queries == 1
              && result.candidate_available && result.candidate_value == (min ? "3" : "-3"),
              "independent Optimize verifies the finite result in " + direction + " without a supplied bound");
        const auto next = session.run(min ? "7" : "-7", 2., fixture.query);
        check(next.proved && next.candidate_value == result.candidate_value && session.starts() == 1,
              "changing an SLS incumbent does not restart standard Optimize");
        const auto query = read(fixture.query);
        check(query.find(min ? "(minimize x)" : "(maximize x)") != std::string::npos
              && query.find("120") == std::string::npos,
              "independent query artifact contains the original objective and no incumbent cutoff");

        nia::OmtOptimalitySession seeded(fixture.s, false, 0, false, false, 2., 0., 0.,
                                        false, false, false, true, true);
        const auto improved = seeded.run(min ? "7" : "-7", 2., fixture.query);
        const auto seeded_query = read(fixture.query);
        check(improved.proved && improved.candidate_available && improved.candidate_value == result.candidate_value
              && seeded_query.find(min ? "(<= x 7)" : "(>= x (- 7))") != std::string::npos,
              "seeded Optimize uses the verified cutoff with the right direction and retains the optimum");
        const auto reused = seeded.run(improved.candidate_value, 2., fixture.query);
        check(reused.proved && seeded.starts() == 1 && read(fixture.query) == seeded_query,
              "Optimize's original cutoff and worker persist after accepting a better incumbent");
    }
    Fixture fixture("(declare-const x Int) (minimize x) (check-sat)");
    fixture.native("VARIABLES 1\n0 I 78\nLITERALS 0\nCLAUSES 0\nOBJECTIVE 0 1\n1 1 0 1");
    nia::OmtOptimalitySession session(fixture.s, false, 0, false, false, 2., 0., 0.,
                                     false, false, false, true);
    const auto result = session.run("0", 2., fixture.query);
    check(!result.proved && result.status == "sat" && result.candidate_available,
          "an infinite Optimize bound can yield a feasible candidate without a finite proof");
}

void certified_gap_proves_and_preserves_the_two_query_artifacts() {
    for (const bool minimize : {true, false}) {
        Fixture fixture(minimize
            ? "(declare-const x Int) (assert (>= x 3)) (minimize x) (check-sat)"
            : "(declare-const x Int) (assert (<= x 3)) (maximize x) (check-sat)",
            "x", minimize ? "min" : "max");
        nia::OmtOptimalitySession session(fixture.s);
        const std::string first_query = fixture.directory + "/first.smt2";
        const std::string bound = minimize ? "2" : "4";
        const auto first = session.run(bound, 2, first_query);
        check(first.proved, "the first query certifies an objective bound");
        const nia::OmtCertifiedBound learned{bound, first_query};
        const auto gap = session.run("3", 2, fixture.query, {}, learned);
        check(gap.proved && gap.reason.find(first_query) != std::string::npos, "both parts of the proof are recorded");
        const auto reduced = fixture.query + ".gap.smt2";
        const auto equality = "(= x " + bound + ")";
        check(read(fixture.query).find(equality) == std::string::npos
              && read(reduced).find(equality) != std::string::npos, "a unit interval is emitted as an integer equality");
        for (const auto& path : {first_query, reduced, fixture.query}) {
            z3::context context;
            z3::solver replay(context);
            replay.from_file(path.c_str());
            check(replay.check() == z3::unsat, "original bound, leftover interval and complete query can be replayed");
        }
        const auto again = session.run("3", 2, fixture.query, {}, learned);
        check(again.proved && session.starts() == 2, "the same gap keeps the same proof worker");
        const auto conflict = session.run("3", 2, fixture.query, {}, {minimize ? "4" : "2", first_query});
        check(!conflict.proved && conflict.status == "error", "a contradictory bound cannot certify optimality");
    }
}

void conditional_bound_keeps_the_better_region_open() {
    for (const bool minimize : {true, false}) {
        const std::string objective = minimize ? "(minimize g)" : "(maximize g)";
        const std::string local = minimize ? "5" : "(- 5)";
        const std::string better = minimize ? "2" : "(- 2)";
        Fixture fixture("(declare-const x Int) (declare-const g Int) "
            "(assert (ite (>= x 0) (= g " + local + ") (= g " + better + "))) "
            + objective + " (check-sat)", "g", minimize ? "min" : "max");
        fixture.native("VARIABLES 3\n0 I 78\n1 I 67\n2 I 6b2130\n"
            "LITERALS 3\n1 L 1 1\n1 1 0 1\n2 L -10 1\n1 1 2 1\n"
            "3 L 0 1\n-1 1 0 1\nCLAUSES 1\n1 2\nOBJECTIVE 0 1\n1 1 1 1");
        const auto scoped = nia::prove_omt_guard_bound(fixture.s, minimize ? "5" : "-5",
                                                       {-1, 2, 3}, 2, fixture.query);
        check(scoped.status == "guard_bound" && !scoped.proved && scoped.queries == 1,
              "a condition on the original formula proves only a local bound");
        check(scoped.guard_literals.size() == 1 && (scoped.guard_literals[0] == -1 || scoped.guard_literals[0] == 3),
              "the guard certificate names only the original arithmetic assumptions in its core");
        if (std::filesystem::exists(fixture.query)) {
            z3::context context;
            z3::solver replay(context);
            replay.from_file(fixture.query.c_str());
            check(replay.check() == z3::unsat, "the certificate replays on the exact source query with its condition");
            check(read(fixture.query).find("k!0") == std::string::npos, "an unmapped integer cannot enter the source proof");
        } else check(false, "the conditional query was retained");
        check(nia::prove_omt_guard_bound(fixture.s, minimize ? "5" : "-5", {1}, 2, "").status == "sat",
              "the other region still admits a strict improvement");
        check(nia::prove_omt_guard_bound(fixture.s, minimize ? "5" : "-5", {2}, 2, "").queries == 0,
              "a guard without a source interpretation cannot certify anything");
        fixture.run(minimize ? "5" : "-5", "sat");
    }
}

void product_refinement_checks_the_complete_strict_query() {
    Fixture minimum("(declare-const x Int) (declare-const y Int) (assert (>= x 0)) "
                    "(assert (>= (* x y) 1)) (minimize x) (check-sat)");
    const auto proved = nia::prove_omt_projected_bound(minimum.s, "1", 2, minimum.query);
    check(proved.proved && proved.status == "proved" && proved.queries >= 2,
          "a projected counterexample with a zero factor must trigger a sound product refinement");
    for (const auto& path : {minimum.query, minimum.query + ".projection.smt2"}) {
        if (!std::filesystem::exists(path)) { check(false, "projection proof artifact is missing"); continue; }
        z3::context context;
        z3::solver replay(context);
        replay.from_file(path.c_str());
        check(replay.check() == z3::unsat, "both strict queries reproduce the refutation");
    }
    const auto certificate_path = minimum.query + ".projection.json";
    const auto certificate = read(certificate_path);
    check(certificate.find("(* x y)") != std::string::npos,
          "projection artifact identifies the source product assigned to a lifted symbol");
    check(certificate.find("\"strict_source_smt2\":\"") != std::string::npos
          && certificate.find("\"relaxation_smt2\":\"") != std::string::npos,
          "projection certificate contains both replay queries");
    {
        nia::OmtOptimalitySession fallback(minimum.s, false, 0, false, false, 2., 0., 0.,
                                           false, false, false, true);
        fallback.run("", 2., minimum.query);
    }
    check(read(minimum.query).find("(minimize x)") != std::string::npos
          && read(certificate_path) == certificate,
          "an independent Optimize query can replace the current query without changing the projection certificate");
    const auto survives = nia::prove_omt_projected_bound(minimum.s, "2", 2, minimum.query + ".sat");
    check(!survives.proved && !survives.candidate_available && !std::filesystem::exists(minimum.query + ".sat"),
          "projection SAT neither proves optimality nor supplies an original model");
    const auto source_text = read(minimum.source);
    const auto conflicting_query = minimum.query + ".collision";
    minimum.s.omt_source = conflicting_query + ".projection.json";
    std::ofstream(minimum.s.omt_source) << source_text;
    const auto collision = nia::prove_omt_projected_bound(minimum.s, "1", 2, conflicting_query);
    check(collision.status == "error" && read(minimum.s.omt_source) == source_text,
          "the atomic projection certificate cannot overwrite its original SMT input");

    Fixture maximum("(declare-const x Int) (declare-const y Int) (assert (>= x 1)) "
                    "(assert (>= y 1)) (maximize (* (- 2) x y)) (check-sat)", "(* (- 2) x y)", "max");
    const auto maximum_proof = nia::prove_omt_projected_bound(maximum.s, "-2", 2, maximum.query);
    check(maximum_proof.proved, "signed product magnitude must prove the negative integer maximum");
}

void independent_bounds_survive_unrepresentable_model_coordinates() {
    Fixture fixture("(declare-const x Int) (declare-const y Int) (assert (>= x 3)) "
                    "(assert (= y 170141183460469231731687303715884105728)) (minimize x) (check-sat)");
    fixture.native("VARIABLES 2\n0 I 78\n1 I 79\nLITERALS 1\n1 L 3 1\n-1 1 0 1\n"
                   "CLAUSES 1\n1 1\nOBJECTIVE 0 1\n1 1 0 1");
    nia::OmtOptimalitySession session(fixture.s, false, 0, false, false, 2., 0., 0.,
                                     false, false, false, true);
    const auto result = session.run("", 2., fixture.query);
    check(result.proved && result.status == "proved" && result.candidate_value == "3",
          "matching Optimize bounds retain their exact source value");
    check(!result.candidate_available && result.candidate.empty(),
          "an out-of-range source coordinate cannot become a native candidate");
}
}
int main() {
    finite_minimum_and_maximum(); complete_formula_and_eliminated_objectives();
    safe_parser_and_exact_incumbents(); reject_unsafe_or_changed_sources(); budget_and_output_failures();
    hard_wallclock_and_worker_reaping(); sat_native_candidates();
    source_feasibility_without_an_incumbent(); source_feasibility_budget_and_missing_input();
    persistent_session_pauses_resumes_and_rebuilds(); persistent_session_returns_exact_results_after_resume();
    independent_optimize_checks_original_direction_and_keeps_one_worker();
    certified_gap_proves_and_preserves_the_two_query_artifacts();
    conditional_bound_keeps_the_better_region_open();
    product_refinement_checks_the_complete_strict_query();
    independent_bounds_survive_unrepresentable_model_coordinates();
    persistent_session_worker_dies_with_abrupt_caller();
    if (failures) { std::cerr << failures << " optimality checks failed\n"; return 1; }
    std::cout << "native finite optimality checks passed\n";
}
