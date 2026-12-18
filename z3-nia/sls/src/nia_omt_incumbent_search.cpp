#include "nia_omt_incumbent_search.h"
#include "nia_ls.h"
#include "nia_omt_input.h"
#include <gmpxx.h>
#include <z3++.h>
#include <algorithm>
#include <chrono>
#include <cmath>
#include <limits>
#include <map>
#include <optional>
#include <set>
#include <stdexcept>
#include <unordered_map>

namespace nia {
namespace {
using Clock = std::chrono::steady_clock;
using Assignment = std::vector<__int128_t>;
using Pins = std::vector<size_t>;
struct Expired {};

mpz_class integer(__int128_t value) {
    return mpz_class(format_omt_integer(value));
}

mpz_class power(const mpz_class& base, unsigned exponent) {
    mpz_class result;
    mpz_pow_ui(result.get_mpz_t(), base.get_mpz_t(), exponent);
    return result;
}

unsigned timeout_ms(Clock::time_point deadline) {
    const auto remaining = std::chrono::duration_cast<std::chrono::milliseconds>(deadline - Clock::now()).count();
    return remaining < 1 ? 0 : unsigned(std::min<int64_t>(remaining, std::numeric_limits<unsigned>::max()));
}

struct Product {
    std::vector<std::pair<size_t, unsigned>> factors;
    unsigned degree = 0;
};

class NativeQuery {
    const ls_solver& input;
    const Assignment& anchor;
    const bool affine;
    const bool minimize;
    const Clock::time_point until;
    z3::context context;
    z3::solver query;
    z3::expr target;
    std::vector<z3::expr> variables;
    std::vector<std::optional<z3::expr>> labels, terms;
    std::vector<Product> products;
    std::vector<size_t> nonlinear;
    std::vector<std::vector<std::pair<size_t, unsigned>>> incidence;
    std::vector<unsigned> anchor_zeros;
    std::vector<std::set<Pins>> definitions;
    mpz_class best;

    z3::expr number(const mpz_class& value) {
        return context.int_val(value.get_str().c_str());
    }

    z3::expr term(size_t id) {
        check_time();
        if (terms[id]) return *terms[id];
        std::map<size_t, unsigned> powers;
        for (const auto& f : input._terms[id].var_epxs) powers[f.var_index] += f.exponent;
        auto& product = products[id];
        for (const auto& [v, exp] : powers) {
            product.factors.emplace_back(v, exp);
            product.degree += exp;
        }
        if (affine && product.degree > 1) {
            nonlinear.push_back(id);
            return terms[id].emplace(context.int_const(("factor_" + std::to_string(id)).c_str()));
        }
        auto value = context.int_val(1);
        for (const auto& [v, exponent] : product.factors) {
            auto factor = variables[v];
            for (unsigned remaining = exponent; remaining; remaining /= 2) {
                check_time();
                if (remaining % 2) value = value * factor;
                if (remaining > 1) factor = factor * factor;
            }
        }
        return terms[id].emplace(value);
    }

    z3::expr polynomial(__int128_t constant, const std::vector<coff_term>& coefficients) {
        z3::expr_vector summands(context);
        if (constant || coefficients.empty()) summands.push_back(number(integer(constant)));
        for (const auto& c : coefficients) if (c.coff)
            summands.push_back(number(integer(c.coff)) * term(c.term_idx));
        return summands.empty() ? context.int_val(0) : z3::sum(summands);
    }

    z3::expr label(size_t v) {
        if (!labels[v]) {
            labels[v] = context.bool_const(("fixed_" + std::to_string(v)).c_str());
            query.add(z3::implies(*labels[v], variables[v] == number(integer(anchor[v]))));
        }
        return *labels[v];
    }

    void tighten() {
        const auto bound = number(best);
        query.add(minimize ? target < bound : target > bound);
    }

public:
    NativeQuery(const ls_solver& input, const Assignment& anchor, const std::string& incumbent,
                bool affine, Clock::time_point until)
        : input(input), anchor(anchor), affine(affine), minimize(input.omt_direction == "min"),
          until(until), query(context, affine ? "QF_LIA" : "QF_NIA"),
          target(context), labels(input._num_vars), terms(input._terms.size()),
          products(input._terms.size()), definitions(input._terms.size()), best(incumbent, 10) {
        const auto minimum = number(integer(std::numeric_limits<__int128_t>::min()));
        const auto maximum = number(integer(std::numeric_limits<__int128_t>::max()));
        for (size_t v = 0; v < anchor.size(); ++v) {
            check_time();
            const auto name = "coordinate_" + std::to_string(v);
            if (input._vars[v].is_nia) {
                variables.push_back(context.int_const(name.c_str()));
                query.add(variables.back() >= minimum && variables.back() <= maximum);
            } else variables.push_back(context.bool_const(name.c_str()));
        }
        std::vector<std::optional<z3::expr>> atoms(input._lits.size());
        for (const auto& clause : input._clauses) {
            check_time();
            z3::expr_vector disjunction(context);
            for (int signed_id : clause.literals) {
                const auto id = std::abs(signed_id);
                if (!atoms[id]) {
                    const auto& lit = input._lits[id];
                    if (lit.is_nia_lit) {
                        auto expr = polynomial(lit.key, lit.coff_terms);
                        atoms[id] = lit.is_equal ? expr == 0 : expr <= 0;
                    } else atoms[id] = variables[size_t(lit.delta)];
                }
                disjunction.push_back(signed_id > 0 ? *atoms[id] : !*atoms[id]);
            }
            query.add(disjunction.empty() ? context.bool_val(false) : z3::mk_or(disjunction));
        }
        target = polynomial(input.omt_objective_constant, input.omt_objective_terms);
        tighten();
        if (affine) {
            incidence.resize(anchor.size());
            anchor_zeros.resize(nonlinear.size());
            for (size_t j = 0; j < nonlinear.size(); ++j) {
                check_time();
                for (const auto& [v, exp] : products[nonlinear[j]].factors) {
                    anchor_zeros[j] += anchor[v] == 0;
                    incidence[v].emplace_back(j, exp);
                }
            }
        }
    }

    void check_time() const {
        if (Clock::now() >= until) throw Expired{};
    }

    Clock::time_point deadline() const { return until; }

    std::vector<size_t> priority() {
        std::vector<unsigned> distance(anchor.size(), 3);
        std::vector<mpz_class> backward(anchor.size()), forward(anchor.size());
        for (const auto& c : input.omt_objective_terms) if (c.coff) {
            const auto& product = products[c.term_idx];
            for (const auto& [v, exponent] : product.factors) {
                check_time();
                distance[v] = 0;
                mpz_class multiplier = integer(c.coff);
                if (minimize) multiplier = -multiplier;
                for (const auto& [u, other_exponent] : product.factors)
                    if (u != v) multiplier *= power(integer(anchor[u]), other_exponent);
                const auto current = integer(anchor[v]);
                const auto initial = power(current, exponent);
                if (anchor[v] != std::numeric_limits<__int128_t>::min())
                    backward[v] += multiplier * (power(current - 1, exponent) - initial);
                if (anchor[v] != std::numeric_limits<__int128_t>::max())
                    forward[v] += multiplier * (power(current + 1, exponent) - initial);
            }
        }
        // A coordinate that directly compensates a target variable in a hard
        // equality should compete with unrelated nonlinear coordinates.
        for (unsigned depth = 1; depth <= 2; ++depth) {
            const auto previous = distance;
            for (const auto& clause : input._clauses) {
                check_time();
                if (clause.literals.size() != 1 || clause.literals[0] <= 0) continue;
                const auto& lit = input._lits[clause.literals[0]];
                if (!lit.is_nia_lit || !lit.is_equal) continue;
                bool related = false;
                for (const auto& c : lit.coff_terms)
                    for (const auto& [v, exponent] : products[c.term_idx].factors)
                        related |= previous[v] < depth;
                if (!related) continue;
                for (const auto& c : lit.coff_terms)
                    for (const auto& [v, exponent] : products[c.term_idx].factors)
                        distance[v] = std::min(depth, distance[v]);
            }
        }
        std::vector<size_t> result;
        std::vector<mpz_class> gain(anchor.size());
        for (size_t v = 0; v < anchor.size(); ++v) if (input._vars[v].is_nia) {
            result.push_back(v);
            gain[v] = std::max({mpz_class(0), backward[v], forward[v]});
        }
        std::stable_sort(result.begin(), result.end(), [&](size_t a, size_t b) {
            if (distance[a] != distance[b]) return distance[a] < distance[b];
            return gain[a] > gain[b];
        });
        return result;
    }

    Pins pin(const std::vector<size_t>& order) {
        std::vector<unsigned> degree(nonlinear.size()), zero=anchor_zeros;
        Pins result;
        for (const auto v : order) {
            check_time();
            const unsigned removes_zero = anchor[v] == 0;
            const auto& edges = incidence[v];
            const bool blocked = std::any_of(edges.begin(), edges.end(), [&](const auto& edge) {
                return zero[edge.first] <= removes_zero && degree[edge.first] + edge.second > 1;
            });
            if (blocked) result.push_back(v);
            else for (const auto& [j, exp] : edges) {
                degree[j] += exp;
                zero[j] -= removes_zero;
            }
        }
        std::sort(result.begin(), result.end());
        return result;
    }

    void activate(const Pins& pins) {
        std::vector<bool> fixed(anchor.size());
        for (size_t v : pins) fixed[v] = true;
        for (const auto id : nonlinear) {
            check_time();
            Pins needed;
            mpz_class coefficient = 1;
            size_t free = anchor.size();
            unsigned free_degree = 0;
            for (const auto& [v, exponent] : products[id].factors) {
                if (fixed[v]) {
                    if (anchor[v] == 0) {
                        coefficient = 0;
                        needed = {v};
                        break;
                    }
                    needed.push_back(v);
                    coefficient *= power(integer(anchor[v]), exponent);
                } else {
                    free = v;
                    free_degree += exponent;
                }
            }
            if (coefficient != 0 && free_degree > 1)
                throw std::runtime_error("non-affine incumbent restriction");
            if (!definitions[id].insert(needed).second) continue;
            z3::expr_vector guards(context);
            for (size_t v : needed) guards.push_back(label(v));
            auto value = number(coefficient);
            if (coefficient != 0 && free < anchor.size()) value = value * variables[free];
            const auto equality = *terms[id] == value;
            query.add(guards.empty() ? equality : z3::implies(z3::mk_and(guards), equality));
        }
    }

    z3::check_result improve(const Pins& pins, Clock::time_point slice_end, unsigned& queries,
                             const std::function<void(const Assignment&)>& publish) {
        z3::expr_vector assumptions(context);
        for (auto v : pins) assumptions.push_back(label(v));
        const auto end = std::min(slice_end, until);
        const unsigned ms = timeout_ms(end);
        if (!ms) return z3::unknown;
        query.set("timeout", ms);
        ++queries;
        const auto answer = query.check(assumptions);
        if (Clock::now() >= end) return z3::unknown;
        if (answer != z3::sat) return answer;
        auto model = query.get_model();
        const auto value = model.eval(target, true);
        if (!value.is_numeral()) throw std::runtime_error("native search objective is not an integer numeral");
        mpz_class current(Z3_get_numeral_string(context, value), 10);
        if (minimize ? current >= best : current <= best)
            throw std::runtime_error("native search did not improve its own incumbent");
        Assignment candidate;
        candidate.reserve(anchor.size());
        for (size_t v = 0; v < anchor.size(); ++v) {
            check_time();
            const auto assignment = model.eval(variables[v], true);
            __int128_t coordinate;
            if (input._vars[v].is_nia) {
                if (!assignment.is_numeral() ||
                    !parse_omt_integer(Z3_get_numeral_string(context, assignment), coordinate))
                    throw std::runtime_error("native search produced an out-of-range coordinate");
            } else {
                if (!assignment.is_true() && !assignment.is_false())
                    throw std::runtime_error("native search produced an invalid Boolean");
                coordinate = assignment.is_true() ? 1 : -1;
            }
            candidate.push_back(coordinate);
        }
        check_time();
        publish(candidate);
        best = std::move(current);
        tighten();
        return z3::sat;
    }

    void search_sparse(unsigned& queries, unsigned& neighborhoods,
                       const std::function<void(const Assignment&)>& publish) {
        size_t objective_coordinate = anchor.size();
        if (input.omt_objective_terms.size() == 1) {
            const auto& summand = input.omt_objective_terms.front();
            const auto& product = products[summand.term_idx];
            if (summand.coff && product.degree == 1) objective_coordinate = product.factors.front().first;
        }
        Pins coordinates;
        z3::expr_vector released(context);
        std::unordered_map<unsigned, unsigned> by_label;
        for (size_t v = 0; v < anchor.size(); ++v) {
            check_time();
            if (!input._vars[v].is_nia || v == objective_coordinate) continue;
            coordinates.push_back(v);
            by_label.emplace(label(v).id(), released.size());
            released.push_back(context.bool_const(("release_" + std::to_string(v)).c_str()));
        }

        z3::solver supports(context);
        unsigned minimum = 0;
        Pins pins = coordinates;
        while (true) {
            check_time();
            ++neighborhoods;
            z3::check_result answer = z3::unknown;
            do {
                answer = improve(pins, until, queries, publish);
            } while (answer == z3::sat);
            if (answer != z3::unsat || pins.empty()) return;
            const auto core = query.unsat_core();
            if (core.empty()) return;

            // Every improvement must release at least one coordinate in this
            // core. The statement remains valid as the bound tightens around
            // the same fixed anchor.
            z3::expr_vector choices(context);
            for (const auto& condition : core) {
                check_time();
                choices.push_back(released[by_label.at(condition.id())]);
            }
            supports.add(z3::mk_or(choices));
            minimum = std::max(minimum, 1u);
            while (true) {
                const unsigned ms = timeout_ms(until);
                if (!ms) return;
                supports.push();
                supports.add(z3::atmost(released, minimum));
                supports.set("timeout", ms);
                const auto available = supports.check();
                check_time();
                if (available == z3::sat) {
                    const auto model = supports.get_model();
                    pins.clear();
                    for (unsigned i = 0; i < released.size(); ++i) {
                        check_time();
                        if (!model.eval(released[i], true).is_true()) pins.push_back(coordinates[i]);
                    }
                    supports.pop();
                    break;
                }
                supports.pop();
                if (available != z3::unsat) return;
                if (++minimum > released.size()) throw std::logic_error("inconsistent sparse search cores");
            }
        }
    }
};
}

void search_omt_native_incumbent(
    const ls_solver& s, const Assignment& anchor, const std::string& incumbent,
    OmtIncumbentSearch method, double seconds, unsigned& queries, unsigned& neighborhoods,
    const std::function<void(const Assignment&)>& publish) {
    if (method == OmtIncumbentSearch::disabled || !std::isfinite(seconds) || seconds <= 0 ||
        anchor.size() != s._num_vars) return;
    const auto start = Clock::now();
    const auto deadline = start + std::chrono::duration_cast<Clock::duration>(std::chrono::duration<double>(seconds));
    const bool affine = method == OmtIncumbentSearch::affine;
    try {
        NativeQuery query(s, anchor, incumbent, affine, deadline);
        if (method == OmtIncumbentSearch::sparse) {
            query.search_sparse(queries, neighborhoods, publish);
            return;
        }
        if (!affine) {
            while (query.improve({}, query.deadline(), queries, publish) == z3::sat) {}
            return;
        }
        const auto ranked = query.priority();
        std::mt19937 rng(173);
        std::set<Pins> seen;
        for (unsigned choice = 0; choice < 96 && neighborhoods < 24; ++choice) {
            query.check_time();
            auto order = ranked;
            if (choice > 0 && choice % 3 == 0) std::shuffle(order.begin(), order.end(), rng);
            else if (choice > 0 && !order.empty()) {
                const auto first = order.begin() + std::uniform_int_distribution<size_t>(0, order.size()-1)(rng);
                std::rotate(order.begin(), first, first + 1);
            }
            auto pinned = query.pin(order);
            if (!seen.insert(pinned).second) continue;
            ++neighborhoods;
            query.activate(pinned);
            const auto slice = Clock::now() + std::chrono::milliseconds(180);
            for (unsigned step = 0; step < 6 && query.improve(pinned, slice, queries, publish) == z3::sat; ++step) {}
        }
    } catch (const Expired&) {}
}
}
