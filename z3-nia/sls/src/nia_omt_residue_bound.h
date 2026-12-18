#pragma once

#include <gmpxx.h>
#include <z3++.h>

#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <limits>
#include <optional>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace nia {

struct OmtResidueBoundResult {
    bool applicable = false;
    z3::check_result answer = z3::unknown;
    unsigned modulus = 0;
    unsigned queries = 0;
    std::string smt2;
    std::string reason;
};

namespace omt_residue_detail {

using Clock = std::chrono::steady_clock;
using Integer = mpz_class;

struct Expired {};
struct Unsupported : std::runtime_error { using std::runtime_error::runtime_error; };

struct Budget {
    double seconds;
    Clock::time_point started = Clock::now();
    unsigned visits = 0;

    double remaining() const {
        return seconds - std::chrono::duration<double>(Clock::now() - started).count();
    }

    void step(unsigned depth = 0) {
        if (!(remaining() > 0)) throw Expired{};
        if (++visits > 200000 || depth > 256) throw Unsupported("residue AST work limit");
    }
};

inline Integer exact_integer(const std::string& text) {
    constexpr size_t max_decimal_digits = 1234;
    const size_t first = !text.empty() && text[0] == '-' ? 1 : 0;
    if (text.size() <= first || text.size() - first > max_decimal_digits ||
        text.find_first_not_of("0123456789", first) != std::string::npos)
        throw Unsupported("unsupported exact residue integer");
    return Integer(text, 10);
}

inline Integer numeral(const z3::expr& value) {
    return exact_integer(Z3_get_numeral_string(value.ctx(), value));
}

inline std::optional<Integer> integer_literal(const z3::expr& value) {
    if (value.is_numeral()) return numeral(value);
    if (value.is_app() && value.decl().decl_kind() == Z3_OP_UMINUS && value.arg(0).is_numeral())
        return Integer(-numeral(value.arg(0)));
    return std::nullopt;
}

struct Interval {
    std::optional<Integer> lower, upper;

    void at_least(const Integer& value) {
        if (!lower || value > *lower) lower = value;
    }

    void at_most(const Integer& value) {
        if (!upper || value < *upper) upper = value;
    }

    bool empty() const { return lower && upper && *upper < *lower; }
};

inline Interval negate(const Interval& interval) {
    Interval result;
    if (interval.lower) result.upper = -*interval.lower;
    if (interval.upper) result.lower = -*interval.upper;
    return result;
}

inline Interval add(const Interval& left, const Interval& right) {
    Interval result;
    if (left.lower && right.lower) result.lower = *left.lower + *right.lower;
    if (left.upper && right.upper) result.upper = *left.upper + *right.upper;
    return result;
}

inline Interval multiply(const Interval& left, const Interval& right) {
    if (!left.lower || !left.upper || !right.lower || !right.upper) return {};
    const std::array<Integer, 4> endpoints{
        *left.lower * *right.lower, *left.lower * *right.upper,
        *left.upper * *right.lower, *left.upper * *right.upper};
    const auto extremes = std::minmax_element(endpoints.begin(), endpoints.end());
    return {*extremes.first, *extremes.second};
}

inline bool order_atom(Z3_decl_kind kind) {
    return kind == Z3_OP_LE || kind == Z3_OP_LT || kind == Z3_OP_GE || kind == Z3_OP_GT;
}

struct Order {
    z3::expr left, right;
    int offset;
};

// left - right <= offset, including the exact integer complement.
inline Order as_order(const z3::expr& atom, bool negated = false) {
    const auto kind = atom.decl().decl_kind();
    const bool reverse = (kind == Z3_OP_GE || kind == Z3_OP_GT) != negated;
    const bool strict = (kind == Z3_OP_LT || kind == Z3_OP_GT) != negated;
    return {atom.arg(reverse ? 1 : 0), atom.arg(reverse ? 0 : 1), strict ? -1 : 0};
}

class Bounds {
public:
    Bounds(const z3::expr_vector& hard, Budget& budget) : budget_(budget) {
        std::unordered_set<unsigned> seen;
        std::vector<z3::expr> pending;
        for (const auto& assertion : hard) {
            budget_.step();
            pending.push_back(assertion);
        }
        while (!pending.empty()) {
            budget_.step();
            const auto literal = pending.back();
            pending.pop_back();
            if (!seen.insert(literal.id()).second) continue;
            if (literal.is_and()) {
                for (const auto& child : literal.args()) {
                    budget_.step();
                    pending.push_back(child);
                }
            } else {
                record(literal);
            }
        }
    }

    Interval range(const z3::expr& expr, unsigned depth = 0) {
        budget_.step(depth);
        const auto cached = ranges_.find(expr.id());
        if (cached != ranges_.end()) return cached->second;

        Interval result;
        if (expr.is_numeral()) {
            const auto value = numeral(expr);
            result = {value, value};
        } else if (expr.is_app()) {
            const auto kind = expr.decl().decl_kind();
            if (kind == Z3_OP_ADD || kind == Z3_OP_SUB || kind == Z3_OP_UMINUS || kind == Z3_OP_MUL) {
                result = range(expr.arg(0), depth + 1);
                if (kind == Z3_OP_UMINUS || (kind == Z3_OP_SUB && expr.num_args() == 1))
                    result = negate(result);
                for (unsigned i = 1; i < expr.num_args(); ++i) {
                    const auto right = range(expr.arg(i), depth + 1);
                    if (kind == Z3_OP_MUL) result = multiply(result, right);
                    else result = add(result, kind == Z3_OP_SUB ? negate(right) : right);
                    check_size(result);
                }
                if (kind == Z3_OP_MUL && expr.num_args() == 2 && z3::eq(expr.arg(0), expr.arg(1)))
                    result.at_least(0);
            }
        }
        const auto direct = direct_.find(expr.id());
        if (direct != direct_.end()) {
            if (direct->second.lower) result.at_least(*direct->second.lower);
            if (direct->second.upper) result.at_most(*direct->second.upper);
        }
        ranges_.emplace(expr.id(), result);
        return result;
    }

private:
    Budget& budget_;
    std::unordered_map<unsigned, Interval> direct_, ranges_;

    static void check_size(const Interval& interval) {
        for (const auto* endpoint : {&interval.lower, &interval.upper})
            if (*endpoint && mpz_sizeinbase((*endpoint)->get_mpz_t(), 2) > 4096)
                throw Unsupported("residue interval bit limit");
    }

    void record(const z3::expr& literal) {
        const bool negated = literal.is_not();
        const auto atom = negated ? literal.arg(0) : literal;
        if (!atom.is_app() || atom.num_args() != 2 || !atom.arg(0).is_int() || !atom.arg(1).is_int())
            return;
        const auto kind = atom.decl().decl_kind();
        if (order_atom(kind)) {
            const auto order = as_order(atom, negated);
            if (const auto right = integer_literal(order.right))
                direct_[order.left.id()].at_most(*right + order.offset);
            if (const auto left = integer_literal(order.left))
                direct_[order.right.id()].at_least(*left - order.offset);
        } else if (kind == Z3_OP_EQ && !negated) {
            for (unsigned side = 0; side < 2; ++side) {
                const auto value = integer_literal(atom.arg(1 - side));
                if (!value) continue;
                auto& interval = direct_[atom.arg(side).id()];
                interval.at_least(*value);
                interval.at_most(*value);
            }
        }
    }
};

inline unsigned all_residues(unsigned modulus) { return (1u << modulus) - 1; }

inline unsigned residue_mask(const Interval& interval, unsigned modulus) {
    if (interval.empty()) return 0;
    if (!interval.lower || !interval.upper || *interval.upper - *interval.lower + 1 >= modulus)
        return all_residues(modulus);

    const Integer count = *interval.upper - *interval.lower + 1;
    unsigned residue = unsigned(mpz_fdiv_ui(interval.lower->get_mpz_t(), modulus));
    unsigned mask = 0;
    for (unsigned i = 0; i < count.get_ui(); ++i) {
        mask |= 1u << residue;
        residue = (residue + 1) % modulus;
    }
    return mask;
}

class Encoding {
public:
    Encoding(unsigned modulus, Bounds& bounds, Budget& budget)
        // Except modulo 2, the word holds the entire product before reducing it.
        : modulus_(modulus), width_(modulus == 2 ? 1 : (modulus == 3 ? 4 : 6)),
          bounds_(bounds), budget_(budget), solver_(context_, "QF_BV") {}

    void add_query(const z3::expr_vector& hard, const z3::expr& objective, unsigned mask) {
        for (const auto& assertion : hard) solver_.add(boolean(assertion));
        solver_.add(allowed(arithmetic(objective), mask));
    }

    z3::check_result check(unsigned milliseconds) {
        solver_.set("timeout", milliseconds);
        return solver_.check();
    }

    std::string smt2() { return solver_.to_smt2(); }

private:
    unsigned modulus_, width_;
    Bounds& bounds_;
    Budget& budget_;
    z3::context context_;
    z3::solver solver_;
    std::unordered_map<unsigned, z3::expr> bools_, terms_;
    unsigned next_variable_ = 0, next_boolean_ = 0;

    z3::expr word(unsigned value) { return context_.bv_val(value, width_); }

    z3::expr reduce(const z3::expr& value) {
        return modulus_ == 2 ? value : z3::urem(value, word(modulus_));
    }

    z3::expr difference(const z3::expr& left, const z3::expr& right) {
        return modulus_ == 2 ? left - right : reduce(left + word(modulus_) - right);
    }

    z3::expr arithmetic(const z3::expr& term, unsigned depth = 0) {
        budget_.step(depth);
        const auto cached = terms_.find(term.id());
        if (cached != terms_.end()) return cached->second;
        if (!term.is_int() || !term.is_app()) throw Unsupported("noninteger residue term");

        auto result = word(0);
        const auto kind = term.decl().decl_kind();
        if (term.is_numeral()) {
            const auto value = numeral(term);
            result = word(unsigned(mpz_fdiv_ui(value.get_mpz_t(), modulus_)));
        } else if (term.is_const() && kind == Z3_OP_UNINTERPRETED) {
            result = context_.bv_const(("r!" + std::to_string(next_variable_++)).c_str(), width_);
            if (modulus_ != 2) solver_.add(z3::ult(result, word(modulus_)));
        } else if (kind == Z3_OP_ADD || kind == Z3_OP_SUB || kind == Z3_OP_UMINUS || kind == Z3_OP_MUL) {
            result = arithmetic(term.arg(0), depth + 1);
            if (kind == Z3_OP_UMINUS || (kind == Z3_OP_SUB && term.num_args() == 1))
                result = difference(word(0), result);
            for (unsigned i = 1; i < term.num_args(); ++i) {
                const auto right = arithmetic(term.arg(i), depth + 1);
                if (kind == Z3_OP_MUL) result = reduce(result * right);
                else if (kind == Z3_OP_SUB) result = difference(result, right);
                else result = reduce(result + right);
            }
        } else {
            throw Unsupported("unsupported residue arithmetic");
        }
        terms_.emplace(term.id(), result);
        return result;
    }

    z3::expr allowed(const z3::expr& residue, unsigned mask) {
        if (mask == all_residues(modulus_)) return context_.bool_val(true);
        z3::expr_vector alternatives(context_);
        for (unsigned r = 0; r < modulus_; ++r)
            if (mask & (1u << r)) alternatives.push_back(residue == word(r));
        return alternatives.empty() ? context_.bool_val(false) : z3::mk_or(alternatives);
    }

    z3::expr fresh_boolean() {
        return context_.bool_const(("b!" + std::to_string(next_boolean_++)).c_str());
    }

    z3::expr predicate(const Order& order, bool equality) {
        const auto left_bounds = bounds_.range(order.left);
        const auto right_bounds = bounds_.range(order.right);
        const auto interval = add(left_bounds, negate(right_bounds));
        auto yes = interval, no = interval;
        yes.at_most(order.offset);
        no.at_least(order.offset + 1);
        if (equality) yes.at_least(0);
        auto no_mask = residue_mask(no, modulus_);
        if (equality) {
            // A nonzero difference can also be zero in the residue ring.
            auto negative = interval;
            negative.at_most(-1);
            no_mask |= residue_mask(negative, modulus_);
        }
        const auto left = arithmetic(order.left);
        const auto right = arithmetic(order.right);
        const auto residue = difference(left, right);
        auto truth = fresh_boolean();
        const auto yes_mask = residue_mask(yes, modulus_);
        if (yes_mask != all_residues(modulus_)) solver_.add(z3::implies(truth, allowed(residue, yes_mask)));
        if (no_mask != all_residues(modulus_)) solver_.add(z3::implies(!truth, allowed(residue, no_mask)));
        return truth;
    }

    z3::expr distinct(const z3::expr& formula, unsigned depth) {
        if (formula.num_args() < 2) return context_.bool_val(true);
        z3::expr_vector terms(context_);
        if (formula.arg(0).is_bool()) {
            for (const auto& argument : formula.args()) terms.push_back(boolean(argument, depth + 1));
            return z3::distinct(terms);
        }
        if (!formula.arg(0).is_int()) throw Unsupported("unsupported residue distinct sort");
        for (unsigned i = 0; i < formula.num_args(); ++i) {
            for (unsigned j = i + 1; j < formula.num_args(); ++j) {
                budget_.step(depth);
                terms.push_back(!predicate(Order{formula.arg(i), formula.arg(j), 0}, true));
            }
        }
        return z3::mk_and(terms);
    }

    z3::expr boolean(const z3::expr& formula, unsigned depth = 0) {
        budget_.step(depth);
        const auto cached = bools_.find(formula.id());
        if (cached != bools_.end()) return cached->second;
        if (!formula.is_bool() || !formula.is_app()) throw Unsupported("unsupported residue Boolean formula");

        auto child = [&](unsigned index) { return boolean(formula.arg(index), depth + 1); };
        auto result = context_.bool_val(false);
        const auto kind = formula.decl().decl_kind();
        if (formula.is_true() || formula.is_false()) result = context_.bool_val(formula.is_true());
        else if (formula.is_const() && kind == Z3_OP_UNINTERPRETED) result = fresh_boolean();
        else if (kind == Z3_OP_AND || kind == Z3_OP_OR) {
            z3::expr_vector children(context_);
            for (const auto& argument : formula.args()) children.push_back(boolean(argument, depth + 1));
            result = kind == Z3_OP_AND ? z3::mk_and(children) : z3::mk_or(children);
        } else if (kind == Z3_OP_NOT) {
            result = !child(0);
        } else if (kind == Z3_OP_DISTINCT) {
            result = distinct(formula, depth);
        } else if (order_atom(kind) && formula.arg(0).is_int() && formula.arg(1).is_int()) {
            result = predicate(as_order(formula), false);
        } else if (kind == Z3_OP_EQ && formula.arg(0).is_int() && formula.arg(1).is_int()) {
            result = predicate(Order{formula.arg(0), formula.arg(1), 0}, true);
        } else if (kind == Z3_OP_IMPLIES || kind == Z3_OP_ITE || kind == Z3_OP_EQ ||
                   kind == Z3_OP_IFF || kind == Z3_OP_XOR) {
            const auto first = child(0);
            const auto second = child(1);
            if (kind == Z3_OP_IMPLIES) result = z3::implies(first, second);
            else if (kind == Z3_OP_ITE) result = z3::ite(first, second, child(2));
            else if (kind == Z3_OP_XOR) result = first != second;
            else result = first == second;
        } else {
            throw Unsupported("unsupported residue predicate");
        }

        bools_.emplace(formula.id(), result);
        return result;
    }
};

} // namespace omt_residue_detail

// Each original model induces its source Boolean truth assignment and maps
// its Int values through Z -> Z/mZ. Every encoded predicate then holds because
// its asserted interval contains the original integer difference. The strict
// improvement window is intersected in Z before projection, so finite rings
// never supply an ordering on source Ints. An UNSAT encoding excludes every
// strict improvement. Retain the original strict query, modulus and smt2 for
// reconstruction and replay. A residue SAT assignment supplies no source model.
inline OmtResidueBoundResult solve_omt_residue_bound(
    z3::context& context, const z3::expr_vector& hard, const z3::expr& objective,
    bool minimize, const std::string& best, double seconds) {
    using namespace omt_residue_detail;
    OmtResidueBoundResult result;
    if (!std::isfinite(seconds) || seconds <= 0) {
        result.reason = "invalid residue budget";
        return result;
    }
    if (&hard.ctx() != &context || &objective.ctx() != &context || !objective.is_int()) {
        result.reason = "integer objective and hard assertions must share a context";
        return result;
    }

    Budget budget{seconds};
    try {
        Bounds bounds(hard, budget);
        const auto incumbent = exact_integer(best);
        auto window = bounds.range(objective);
        if (minimize) window.at_most(incumbent - 1);
        else window.at_least(incumbent + 1);
        if (window.empty()) {
            result.reason = "empty improvement window without residue reasoning";
            return result;
        }
        std::vector<std::pair<unsigned, unsigned>> candidates;
        for (unsigned m : {2u, 3u, 5u, 7u}) {
            const auto mask = residue_mask(window, m);
            if (mask != all_residues(m)) candidates.emplace_back(m, mask);
        }

        for (size_t i = 0; i < candidates.size(); ++i) {
            const auto [modulus, mask] = candidates[i];
            budget.step();
            std::string smt2;
            {
                Encoding encoding(modulus, bounds, budget);
                encoding.add_query(hard, objective, mask);
                const auto milliseconds = std::floor(1000 * budget.remaining() / (candidates.size() - i));
                if (milliseconds < 1) throw Expired{};
                const auto timeout = unsigned(std::min(milliseconds, double(std::numeric_limits<unsigned>::max())));
                result.applicable = true;
                ++result.queries;
                if (encoding.check(timeout) == z3::unsat) smt2 = encoding.smt2();
            }
            budget.step();
            if (!smt2.empty()) {
                result.modulus = modulus;
                result.smt2 = std::move(smt2);
                result.answer = z3::unsat;
                return result;
            }
        }
        result.reason = candidates.empty() ? "improvement window leaves every residue available" : "residue checks inconclusive";
    } catch (const Expired&) {
        result.reason = "residue time allowance exhausted";
    } catch (const Unsupported& error) {
        result.reason = error.what();
    } catch (const z3::exception& error) {
        result.reason = error.msg();
    }
    return result;
}

} // namespace nia
