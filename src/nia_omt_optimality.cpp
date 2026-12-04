#include "nia_omt_optimality.h"
#include "nia_ls.h"
#include "nia_omt_input.h"
#include "nia_omt_model_bridge.h"
#include "nia_omt_cutset.h"
#include "nia_omt_objective_slice.h"
#include "nia_omt_guarded_product.h"
#include "nia_omt_proof_handoff.h"
#include "nia_omt_unified_proof.h"
#include "nia_omt_proof_cache.h"
#include "nia_omt_proof_trace.h"
#include <gmpxx.h>
#include <z3++.h>
#include <algorithm>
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
#include <csignal>
#include <sys/prctl.h>
#include <sys/wait.h>
#include <unistd.h>

namespace nia {
namespace {
using Clock = std::chrono::steady_clock;
enum class QueryMode { strict_improvement, feasibility };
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
void save_query(const std::string& output, const std::string& source, const std::string& text) {
    if (output.empty()) throw std::runtime_error("proof query output path is required");
    std::error_code error;
    if (std::filesystem::equivalent(output, source, error) && !error)
        throw std::runtime_error("proof query output would overwrite original source");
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
constexpr off_t worker_result_offset=64*1024;
void report_feedback(int fd,const std::map<std::string,uint64_t>& values) {
    std::vector<std::pair<std::string,uint64_t>> ranked(values.begin(),values.end());
    std::stable_sort(ranked.begin(),ranked.end(),[](const auto& a,const auto& b){return a.second>b.second;});
    std::string body;size_t count=0;
    for(const auto& item:ranked){
        std::ostringstream line;line<<std::quoted(item.first)<<' '<<item.second<<'\n';
        auto text=line.str();if(count>=256||body.size()+text.size()>size_t(worker_result_offset)-64)break;
        body+=text;++count;
    }
    const auto text=std::to_string(count)+'\n'+body;
    const uint64_t invalid=0,length=text.size();
    if(pwrite(fd,&invalid,sizeof(invalid),sizeof(uint64_t))!=sizeof(invalid))return;
    if(pwrite(fd,text.data(),text.size(),2*sizeof(uint64_t))!=ssize_t(text.size()))return;
    // The parent reads only after confirming SIGSTOP or process completion.
    // An interrupted write remains a miss; these values only rank proposals.
    pwrite(fd,&length,sizeof(length),sizeof(uint64_t));
}
void read_feedback(int fd,std::map<std::string,uint64_t>& values) {
    uint64_t length=0;
    if(pread(fd,&length,sizeof(length),sizeof(uint64_t))!=sizeof(length)||!length||
        length>uint64_t(worker_result_offset)-2*sizeof(uint64_t))return;
    std::string text(size_t(length),'\0');
    if(pread(fd,text.data(),text.size(),2*sizeof(uint64_t))!=ssize_t(text.size()))return;
    std::map<std::string,uint64_t> parsed;
    if(parse_omt_proof_feedback(text,parsed))values=std::move(parsed);
}
void report_queries(int fd, unsigned queries) {
    const uint64_t value = queries;
    if (pwrite(fd, &value, sizeof(value), 0) != sizeof(value))
        throw std::runtime_error("cannot record optimality worker progress");
}
OmtOptimalityResult run_probe(const ls_solver& solver, const std::string& best,
                             const Budget& budget, const std::string& query_output, int progress_fd,
                             QueryMode mode, bool finite_cutset = false,
                             unsigned smt_exchange = 0,
                             bool isolate_context = false,
                             bool objective_slice = false, double objective_slice_budget_seconds = 2.0,
                             double advisory_share = 0, double initial_window = 0,
                             double bv_seconds = 0, bool guarded_product = false,
                             bool plain_z3_proof = false,
                             bool search_guided_proof = false,
                             const OmtProofHandoffHints* hints = nullptr,
                             OmtProofDiskCache* proof_cache = nullptr,
                             const OmtUnifiedProofOptions* unified_options = nullptr) {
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
            || bv_seconds != 0 || guarded_product))
            throw std::invalid_argument("plain Z3 proof conflicts with auxiliary proof options");
        if (search_guided_proof && (plain_z3_proof || finite_cutset || smt_exchange
            || isolate_context || objective_slice || objective_slice_budget_seconds != 2.0
            || advisory_share != 0 || bv_seconds != 0 || guarded_product))
            throw std::invalid_argument("search-guided proof conflicts with other proof auxiliaries");
        if (!solver.omt_loaded || (solver.omt_direction != "min" && solver.omt_direction != "max"))
            throw std::runtime_error("missing native optimization metadata");
        if (mode == QueryMode::strict_improvement) exact_integer(best);
        const auto source_began = Clock::now();
        const auto retained_source = hints ? hints->immutable_source : nullptr;
        std::string loaded_source;
        if (!retained_source) loaded_source = read_source(solver.omt_source, budget);
        const auto& original = retained_source ? *retained_source : loaded_source;
        budget.check();
        OmtProofCacheRecord cached;
        bool source_cache_hit = false;
        if (search_guided_proof && proof_cache) {
            try {
                source_cache_hit = proof_cache->read(cached, [&](){budget.check();})
                    && cached.source == original && cached.original_objective == solver.omt_original_objective
                    && cached.direction == solver.omt_direction;
            } catch (const std::exception& error) {
                std::cerr << "omt_proof_cache read_miss=" << error.what() << '\n';
            }
        }
        auto filtered = source_cache_hit ? cached.filtered_source : safe_query_source(solver, original, budget);
        const double source_seconds = std::chrono::duration<double>(Clock::now() - source_began).count();
        budget.check();
        {
            z3::context context;
            z3::optimize parser(context);
            parser.from_string(filtered.c_str()); // Parsing only; never Optimize.check().
            budget.check();
            const auto objectives = parser.objectives();
            if (objectives.size() != 1 || !objectives[0].is_int())
                throw std::runtime_error("original source must have one integer objective");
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
                    answer = selected.check();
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
                    answer = query.check();
                    if (answer == z3::unknown) source_unknown_reason = query.reason_unknown();
                }
                log_chain("result"); std::cerr << " answer=" << answer << '\n';
                return answer;
            };
            query.add(parser.assertions()); // Full original Boolean/arithmetic hard formula.
            std::unique_ptr<OmtUnifiedProof> unified;
            bool unified_cache_hit = false;
            const auto handoff_began = Clock::now();
            auto persist_unified = [&](const std::string& payload) {
                if (!proof_cache || payload.empty()) return;
                try {
                    OmtProofCacheRecord next;
                    next.source=original;next.original_objective=solver.omt_original_objective;
                    next.direction=solver.omt_direction;next.filtered_source=filtered;next.proof_state=payload;
                    proof_cache->write(next,[&](){budget.check();});
                } catch (const std::exception& error) {
                    std::cerr << "omt_proof_cache write_skipped=" << error.what() << '\n';
                }
            };
            if (search_guided_proof) {
                unified=std::make_unique<OmtUnifiedProof>(context,parser.assertions(),objectives[0],solver.omt_direction=="min",
                    unified_options?*unified_options:OmtUnifiedProofOptions{});
                if(source_cache_hit)unified_cache_hit=unified->restore(cached.proof_state);
                // A consistent frontier is periodically committed before a
                // parent may kill this worker on a new incumbent. Unknown
                // regions remain open, and no AST crosses worker lifetimes.
                if(proof_cache)unified->set_progress_callback(persist_unified);
                if(unified_options&&unified_options->certificates&&unified_options->feedback)
                    unified->set_feedback_callback([&](const std::map<std::string,uint64_t>& values){report_feedback(progress_fd,values);});
                if(unified_options&&unified_options->certificates){
                    const auto artifact=query_output+".bounds.jsonl";
                    std::error_code error;
                    for(const auto& protected_path:{solver.omt_source,query_output})
                        if(std::filesystem::weakly_canonical(artifact)==std::filesystem::weakly_canonical(protected_path)||
                            (std::filesystem::equivalent(artifact,protected_path,error)&&!error))
                            throw std::runtime_error("bound certificate output conflicts with input/query");
                    unified->set_certificate_callback([&,artifact](const std::string& record){
                        budget.check();std::ofstream out(artifact,std::ios::app);
                        if(!out||!(out<<record<<'\n'))throw std::runtime_error("cannot persist checked bound certificate");
                        out.close();if(!out)throw std::runtime_error("cannot finish bound certificate artifact");budget.check();
                    });
                }
            }
            if (mode == QueryMode::strict_improvement) {
                const auto bound = context.int_val(best.c_str());
                query.add(solver.omt_direction == "min" ? objectives[0] < bound : objectives[0] > bound);
            }
            budget.check();
            const auto smt = query.to_smt2();
            save_query(query_output, solver.omt_source, smt);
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
            if (search_guided_proof) {
                const OmtProofHandoffHints empty;
                auto unified_result=unified->run(best,budget.remaining(),hints?*hints:empty,[&](){budget.check();});
                result.proof_feedback=unified_result.search_feedback;
                budget.check();answer=unified_result.answer;cutset_model=std::move(unified_result.model);
                result.reason="unified_bound "+unified_result.reason;
                if(answer==z3::unknown)source_unknown_reason=unified_result.reason;
                // A complete certificate ends this instance. Publishing it
                // takes priority over serializing a frontier that cannot be
                // reused; SAT and unknown still preserve their useful state.
                if(proof_cache&&answer!=z3::unsat)persist_unified(unified->snapshot());
                const auto& stats=unified_result.stats;
                std::cerr<<"omt_unified_bound nodes="<<stats.tree.nodes<<" leaves="<<stats.tree.leaves
                    <<" leaf_solver_checks="<<stats.tree.leaf_solver_checks
                    <<" residual_propagation_closed="<<stats.tree.residual_propagation_closed
                    <<" closed="<<stats.tree.closed<<" splits="<<stats.tree.splits
                    <<" closed_cache_hits="<<stats.tree.cache_hits
                    <<" relaxation_checks="<<stats.relaxation_checks<<" relaxation_closed="<<stats.relaxation_closed
                    <<" refinements="<<stats.refinements<<" cuts="<<stats.cuts
                    <<" integer_cuts="<<stats.integer_cuts<<" psd_cuts="<<stats.psd_cuts
                    <<" source_candidates="<<stats.relaxation_source_candidates<<" answer="<<answer<<'\n';
                std::cerr<<"omt_bound_certificate checks="<<stats.certificate.coefficient_checks
                    <<" unknown="<<stats.certificate.coefficient_unknown
                    <<" candidates="<<stats.certificate.candidates<<" selected="<<stats.certificate.selected_templates
                    <<" unique_premises="<<stats.certificate.unique_premises<<" anchors="<<stats.certificate.objective_anchors
                    <<" psd_forms="<<stats.certificate.psd_forms
                    <<" planned_regions="<<stats.certificate.planned_regions<<" conflict_goals="<<stats.certificate.conflict_goals
                    <<" verified_conflicts="<<stats.certificate.verified_conflicts<<" cover_attempts="<<stats.certificate.cover_attempts
                    <<" master_variables_max="<<stats.certificate.restricted_master_variables_max
                    <<" dual_checks="<<stats.certificate.dual_checks<<" dual_unknown="<<stats.certificate.dual_unknown
                    <<" dual_verifications="<<stats.certificate.dual_verifications<<" dual_verification_failures="<<stats.certificate.dual_verification_failures
                    <<" evaluation_separators="<<stats.certificate.evaluation_separators
                    <<" partial_lift_separators="<<stats.certificate.partial_lift_separators
                    <<" observations_complete="<<stats.certificate.observations_complete<<" observations_incomplete="<<stats.certificate.observations_incomplete
                    <<" observations_partial="<<stats.certificate.observations_partial
                    <<" observations_stale="<<stats.certificate.observations_stale<<" observations_derived="<<stats.certificate.observations_derived
                    <<" priced_columns="<<stats.certificate.priced_columns<<" no_eligible_columns="<<stats.certificate.no_eligible_columns
                    <<" active_capacity_stops="<<stats.certificate.active_capacity_stops
                    <<" support_checks="<<stats.certificate.support_checks<<" support_unknown="<<stats.certificate.support_unknown
                    <<" support_unsat="<<stats.certificate.support_unsat<<" support_replacements="<<stats.certificate.support_replacements
                    <<" support_removed_columns="<<stats.certificate.support_removed_columns
                    <<" support_capacity_increases="<<stats.certificate.support_capacity_increases
                    <<" support_cuts="<<stats.certificate.support_cuts<<" seed_cuts="<<stats.certificate.seed_cuts
                    <<" learned_cuts="<<stats.certificate.learned_cuts<<" duplicate_cuts="<<stats.certificate.duplicate_cuts
                    <<" seed_zero_completed="<<stats.certificate.seed_zero_completed<<" cut_size_max="<<stats.certificate.cut_size_max
                    <<" boundary_available="<<stats.certificate.boundary_available<<" repair_available="<<stats.certificate.repair_available
                    <<" boundary_eligible="<<stats.certificate.boundary_eligible<<" repair_eligible="<<stats.certificate.repair_eligible
                    <<" boundary_selected="<<stats.certificate.boundary_selected<<" repair_selected="<<stats.certificate.repair_selected
                    <<" boundary_used="<<stats.certificate.boundary_used<<" repair_used="<<stats.certificate.repair_used
                    <<" observation_scope_filtered="<<stats.certificate.observation_scope_filtered
                    <<" observation_capacity_dropped="<<stats.certificate.observation_capacity_dropped
                    <<" used="<<stats.certificate.used_templates<<" verifications="<<stats.certificate.verifications
                    <<" verification_failures="<<stats.certificate.verification_failures
                    <<" expansions="<<stats.certificate.column_expansions<<" core_columns="<<stats.certificate.core_columns
                    <<" blocked_moves="<<stats.certificate.blocked_moves<<" joint_violations="<<stats.certificate.joint_violations
                    <<" cache_hits="<<stats.certificate.cache_hits<<" closed="<<stats.certificate_closed<<'\n';
                std::cerr<<"omt_search_guided_proof lemmas="<<(stats.propagation_lemmas+stats.factor_lemmas)
                    <<" source_cache_hit="<<source_cache_hit<<" lemma_cache_hit="<<unified_cache_hit
                    <<" preparations="<<(!unified_cache_hit)<<" cache_hits="<<unified_cache_hit
                    <<" candidates="<<(stats.propagation_lemmas+stats.factor_lemmas)
                    <<" factor_lemmas="<<stats.factor_lemmas<<" factor_cancellations="<<stats.factor_cancellations
                    <<" pressure_variables="<<(hints?hints->variable_pressure.size():0)
                    <<" source_seconds="<<source_seconds
                    <<" handoff_seconds="<<std::chrono::duration<double>(Clock::now()-handoff_began).count()<<'\n';
            } else if (plain_z3_proof) {
                // The complete original hard formula and strict objective bound
                // above are the only assertions. No cuts, variable fixing,
                // initial-value hints, arithmetic override or custom tactic.
                std::cerr << "omt_plain_z3_proof backend=default query=full_source\n";
                answer = query.check();
            } else {
            if (guarded_product && mode == QueryMode::strict_improvement && prefix_open()) {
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
                        solver.omt_direction == "min", best, allowance, stem);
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
                        solver.omt_direction == "min", best, allowance, certificate);
                    const bool timely = received_in_time(call_began, allowance);
                    log_prefix(timely ? "return" : "late", "source_slice", allowance);
                    std::cerr << "omt_objective_slice applicable=" << sliced.applicable
                              << " answer=" << sliced.answer << " queries=" << sliced.queries
                              << " refinements=" << sliced.refinements
                              << " initial=" << sliced.initial_assertions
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
            }
            else if (answer == z3::sat) {
                // SAT disproves optimality, but only a recovered and validated
                // complete native assignment can update the SLS incumbent.
                result.status = "sat";
                try {
                    const auto model = cutset_model ? *cutset_model : query.get_model();
                    const auto value = model.eval(objectives[0], true);
                    if (!value.is_int() || !value.is_numeral()) {
                        result.reason = "SAT original objective did not evaluate to an exact integer";
                    } else {
                        result.candidate_value = Z3_get_numeral_string(context, value);
                        exact_integer(result.candidate_value);
                        bool improves = true;
                        if (mode == QueryMode::strict_improvement) {
                            const mpz_class objective(result.candidate_value, 10), incumbent(best, 10);
                            improves = solver.omt_direction == "min"
                                ? objective < incumbent : objective > incumbent;
                        }
                        if (!improves) {
                            result.reason = "SAT original objective is not a strict improvement";
                        } else {
                            // Persistent workers have no internal slice clock:
                            // the parent pauses/kills them across this entire
                            // operation, including exact model restoration.
                            const auto bridge_budget = std::isfinite(budget.remaining())
                                ? budget.remaining() : std::numeric_limits<double>::max();
                            const auto bridge = restore_omt_native_model(solver, model, parser.assertions(),
                                                                        objectives[0], bridge_budget);
                            if (bridge.imported && bridge.assignment.size() == solver._num_vars
                                && bridge.objective == result.candidate_value) {
                                result.candidate_available = true;
                                result.candidate = bridge.assignment;
                                result.candidate_value = bridge.objective;
                            } else {
                                result.reason = "SAT native candidate recovery " + bridge.status + ": "
                                    + (bridge.reason.empty() ? "no complete objective-consistent assignment" : bridge.reason);
                            }
                        }
                    }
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
    output<<serialize_omt_proof_feedback(result.proof_feedback);
    const auto text = output.str();
    size_t written = 0;
    while (written < text.size()) {
        const auto count = pwrite(fd, text.data() + written, text.size() - written,
                                  worker_result_offset + written);
        if (count < 0 && errno == EINTR) continue;
        if (count <= 0) throw std::runtime_error("cannot write optimality worker result");
        written += size_t(count);
    }
}
OmtOptimalityResult read_result(int fd, size_t variables, const Budget& budget) {
    std::string text;
    char buffer[65536];
    off_t offset = worker_result_offset;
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
    if (!(input >> magic >> version) || magic != "NIA_OMT_PROBE" || (version != 1&&version!=2) ||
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
    if(version==2){
        size_t count;if(!(input>>count)||count>8192)throw std::runtime_error("invalid proof feedback size");
        for(size_t i=0;i<count;++i){
            budget.check();std::string name,decimal;
            if(!(input>>std::quoted(name)>>decimal)||name.empty()||name.size()>4096||decimal.empty()||
                decimal.size()>20||decimal.find_first_not_of("0123456789")!=std::string::npos)
                throw std::runtime_error("invalid proof feedback");
            uint64_t value=std::stoull(decimal);
            if(!result.proof_feedback.emplace(std::move(name),value).second)throw std::runtime_error("duplicate proof feedback");
        }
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

static OmtOptimalityResult run_isolated_source_query(const ls_solver& solver, const std::string& best,
                                       double seconds, const std::string& query_output, QueryMode mode,
                                       bool finite_cutset = false,
                                       unsigned smt_exchange = 0,
                                       bool isolate_context = false,
                                       bool objective_slice = false, double objective_slice_budget_seconds = 2.0,
                                       double advisory_share = 0, double bv_seconds = 0, bool guarded_product = false,
                                       bool plain_z3_proof = false,
                                       bool search_guided_proof = false,
                                       const OmtProofHandoffHints* hints = nullptr,
                                       bool cache_enabled = true,
                                       const OmtUnifiedProofOptions* unified_options = nullptr) {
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
    std::unique_ptr<OmtProofDiskCache> cache;
    try {
        budget.check();
        file = std::make_unique<ResultFile>();
        if (search_guided_proof && cache_enabled) {
            try { cache = std::make_unique<OmtProofDiskCache>(); }
            catch (const std::exception& error) {
                std::cerr << "omt_proof_cache disabled=" << error.what() << '\n';
            }
        }
        budget.check();
        worker = fork();
        if (worker < 0) throw std::runtime_error("cannot fork optimality worker");
        if (worker == 0) {
            // A fresh context is constructed inside run_probe; no inherited Z3
            // object is reused. _exit avoids parent/global cleanup in the child.
            try {
                const double initial_window = advisory_share > 0 ? std::max(0., budget.remaining()) : 0;
                write_result(file->fd, run_probe(solver, best, budget, query_output, file->fd, mode,
                                                finite_cutset,smt_exchange,isolate_context,objective_slice,objective_slice_budget_seconds,advisory_share,initial_window,bv_seconds,guarded_product,plain_z3_proof,search_guided_proof,hints,cache.get(),unified_options));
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
    if (result.seconds >= seconds && (result.proved || result.candidate_available)) {
        result.proved = false;
        result.candidate_available = false;
        result.candidate.clear();
        result.candidate_value.clear();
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
                                       bool plain_z3_proof, bool search_guided_proof,
                                       const OmtProofHandoffHints* hints, bool cache_enabled,
                                       const OmtUnifiedProofOptions* unified_options) {
    return run_isolated_source_query(solver, best, seconds, query_output, QueryMode::strict_improvement,
                                    finite_cutset,smt_exchange,isolate_context,objective_slice,objective_slice_budget_seconds,advisory_share,bv_seconds,guarded_product,plain_z3_proof,search_guided_proof,hints,cache_enabled,unified_options);
}
OmtOptimalityResult find_omt_feasible(const ls_solver& solver, double seconds,
                                     const std::string& query_output) {
    auto result = run_isolated_source_query(solver, {}, seconds, query_output, QueryMode::feasibility);
    result.proved = false;
    return result;
}
struct OmtOptimalitySession::Impl {
    const ls_solver& solver;
    bool finite_cutset;
    unsigned smt_exchange;
    bool isolate_context, objective_slice, guarded_product, plain_z3_proof;
    bool search_guided_proof, cache_enabled;
    OmtUnifiedProofOptions unified_options;
    double objective_slice_budget_seconds, advisory_share, bv_seconds;
    std::string best, query_output;
    std::unique_ptr<ResultFile> file;
    // Pure values in a private unlinked file survive bound-worker reset().
    // Each previous child is stopped/reaped before another child accesses it.
    std::unique_ptr<OmtProofDiskCache> proof_cache;
    pid_t worker = -1;
    bool stopped = false, ready = false;
    int completion_status = 0;
    unsigned starts = 0, resumes = 0;
    explicit Impl(const ls_solver& value, bool cutset, unsigned smt,
                           bool isolate, bool slice, double slice_budget, double share, double bv, bool product,
                           bool plain, bool guided, bool cached, const OmtUnifiedProofOptions* options)
        : solver(value), finite_cutset(cutset), smt_exchange(smt),
          isolate_context(isolate), objective_slice(slice), guarded_product(product), plain_z3_proof(plain), search_guided_proof(guided), cache_enabled(cached),
          unified_options(options?*options:OmtUnifiedProofOptions{}), objective_slice_budget_seconds(slice_budget), advisory_share(share), bv_seconds(bv) {
        if (smt > 1)
            throw std::invalid_argument("invalid SMT exchange mode: expected 0 or 1");
        if (plain && (cutset || smt || isolate || slice || slice_budget != 2.0 || share != 0 || bv != 0 || product))
            throw std::invalid_argument("plain Z3 proof conflicts with auxiliary proof options");
        if (guided && (plain || cutset || smt || isolate || slice || slice_budget != 2.0 || share != 0 || bv != 0 || product))
            throw std::invalid_argument("search-guided proof conflicts with other proof auxiliaries");
        if (!valid_advisory_share(share))
            throw std::invalid_argument("advisory share must be zero or a finite fraction strictly between zero and one");
        if (!valid_bv_seconds(bv))
            throw std::invalid_argument("BV seconds must be zero or finite in [0.001,1200]");
    }
    ~Impl() { reset(); }
    void reset() {
        if (worker > 0) kill_and_reap(worker);
        worker = -1; stopped = ready = false;
        file.reset(); best.clear(); query_output.clear();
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
                           const OmtProofHandoffHints* hints) {
        OmtOptimalityResult result;
        Budget slice(seconds);
        if (!std::isfinite(seconds) || seconds <= 0) {
            result.status = "budget"; result.seconds = slice.elapsed(); return result;
        }
        try {
            exact_integer(incumbent);
            slice.check();
            if (incumbent != best || output != query_output) reset();
            if (!file) {
                best = incumbent; query_output = output;
                file = std::make_unique<ResultFile>();
                if (search_guided_proof && cache_enabled && !proof_cache) {
                    try { proof_cache = std::make_unique<OmtProofDiskCache>(); }
                    catch (const std::exception& error) {
                        std::cerr << "omt_proof_cache disabled=" << error.what() << '\n';
                    }
                }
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
                        const double initial_window = advisory_share > 0 ? std::max(0., slice.remaining()) : 0;
                        write_result(file->fd, run_probe(solver, incumbent, unlimited, output,
                                                        file->fd, QueryMode::strict_improvement,
                                                        finite_cutset,smt_exchange,isolate_context,objective_slice,objective_slice_budget_seconds,advisory_share,initial_window,bv_seconds,guarded_product,plain_z3_proof,search_guided_proof,hints,proof_cache.get(),&unified_options));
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
            if(search_guided_proof&&(result.status=="unknown"
                ||(result.status=="sat"&&!result.candidate_available))){
                // A completed unknown is not a resumable solver. Keep its
                // certified frontier/support-point cache, but allow a new
                // attempt to consume later search feedback and allowance.
                reset();
            }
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
            if(unified_options.certificates&&unified_options.feedback)read_feedback(file->fd,result.proof_feedback);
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
                                             bool plain_z3_proof, bool search_guided_proof,
                                             bool cache_enabled, const OmtUnifiedProofOptions* options)
    : impl_(std::make_unique<Impl>(solver, cutset, smt,isolate,slice,slice_budget,advisory_share,bv_seconds,guarded_product,plain_z3_proof,search_guided_proof,cache_enabled,options)) {}
OmtOptimalitySession::~OmtOptimalitySession() = default;
OmtOptimalityResult OmtOptimalitySession::run(const std::string& best, double seconds,
                                             const std::string& output, const OmtProofHandoffHints* hints) {
    return impl_->run(best, seconds, output, hints);
}
void OmtOptimalitySession::reset() { impl_->reset(); }
unsigned OmtOptimalitySession::starts() const { return impl_->starts; }
unsigned OmtOptimalitySession::resumes() const { return impl_->resumes; }
bool OmtOptimalitySession::paused() const { return impl_->stopped; }
}
