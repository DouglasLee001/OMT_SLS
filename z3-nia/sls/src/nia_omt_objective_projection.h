#pragma once
#include "nia_omt_guarded_product.h"

namespace nia {
struct OmtProjectedRefutation {
    bool proved = false;
    unsigned queries = 0;
    unsigned product_links = 0;
    std::string script, certificate, reason;
};

namespace objective_projection_detail {
using guarded_product_detail::Budget;
using guarded_product_detail::Expired;
using guarded_product_detail::Unsupported;

// Each lifted source model assigns the original term value to its slack.
// The projected formula may therefore admit additional assignments.
class ObjectiveProjection {
    z3::context& context;
    const Budget& budget;
    std::unordered_map<unsigned, z3::expr> expressions;
public:
    z3::expr_vector necessary;
    z3::expr_vector product_links;
    std::vector<std::pair<z3::expr, z3::expr>> symbols;
    ObjectiveProjection(z3::context& context, const Budget& budget)
        : context(context), budget(budget), necessary(context), product_links(context) {}

    z3::expr project(const z3::expr& source, unsigned depth = 0) {
        budget.check();
        if (depth > 256 || expressions.size() >= 100000) throw Unsupported("projection resource limit");
        const auto id = source.id();
        if (auto found = expressions.find(id); found != expressions.end()) return found->second;
        const auto candidate = translate(source, depth);
        expressions.emplace(id, candidate);
        return candidate;
    }

private:
    z3::expr opaque(const z3::expr& source) {
        if (!source.is_bool() && !source.is_arith()) throw Unsupported("projection expects Bool or numeric terms");
        const auto sort = source.is_bool() ? context.bool_sort() : context.real_sort();
        // Assigning the source term's value to this slack extends every source model.
        z3::expr lifted(context, Z3_mk_fresh_const(context, "omt-projection", sort));
        symbols.emplace_back(lifted, source);
        return lifted;
    }

    z3::expr multiply(const z3::expr& source, unsigned depth) {
        mpq_class coefficient(1);
        std::vector<z3::expr> factors;
        std::map<unsigned, unsigned> powers;
        for (const auto& factor : source.args()) {
            budget.check();
            auto numeral = factor;
            if (factor.is_app() && factor.num_args() == 1 && factor.arg(0).is_numeral() &&
                (factor.decl().decl_kind() == Z3_OP_UMINUS || factor.decl().decl_kind() == Z3_OP_SUB))
                numeral = factor.simplify();
            if (numeral.is_numeral()) coefficient *= mpq_class(Z3_get_numeral_string(context, numeral));
            else {
                factors.push_back(factor);
                ++powers[factor.id()];
            }
        }
        const auto constant = context.real_val(coefficient.get_str().c_str());
        if (coefficient == 0 || factors.empty()) return constant;
        if (factors.size() == 1) return constant * project(factors[0], depth + 1);
        const auto lifted = opaque(source);
        const bool even = std::all_of(powers.begin(), powers.end(), [](const auto& p) { return p.second % 2 == 0; });
        if (even) necessary.push_back(coefficient > 0 ? lifted >= 0 : lifted <= 0);
        if (product_links.size() < 512) {
            auto zero = context.bool_val(false);
            auto negative = context.bool_val(coefficient < 0);
            for (const auto& factor : factors) {
                const auto projected = project(factor, depth + 1);
                zero = zero || projected == 0;
                negative = negative != (projected < 0);
            }
            const mpq_class magnitude = coefficient > 0 ? coefficient : mpq_class(-coefficient);
            const auto limit = context.real_val(magnitude.get_str().c_str());
            const auto negative_value = source.is_int() ? lifted <= -limit : lifted < 0;
            const auto positive_value = source.is_int() ? lifted >= limit : lifted > 0;
            product_links.push_back(z3::ite(zero, lifted == 0, z3::ite(negative, negative_value, positive_value)));
        }
        return lifted;
    }

    z3::expr translate(const z3::expr& source, unsigned depth) {
        if (source.is_true() || source.is_false()) return source;
        if (source.is_arith() && source.is_numeral())
            return context.real_val(Z3_get_numeral_string(context, source));
        if (!source.is_app()) return opaque(source);
        const auto op = source.decl().decl_kind();
        const auto arg = [&](unsigned index) { return project(source.arg(index), depth + 1); };
        switch (op) {
        case Z3_OP_UNINTERPRETED:
            if (source.is_bool() && source.num_args() == 0) return source;
            return opaque(source);
        case Z3_OP_ADD:
        case Z3_OP_SUB: {
            auto total = arg(0);
            if (op == Z3_OP_SUB && source.num_args() == 1) return -total;
            for (unsigned i = 1; i < source.num_args(); ++i) total = op == Z3_OP_ADD ? total + arg(i) : total - arg(i);
            return total;
        }
        case Z3_OP_UMINUS: return -arg(0);
        case Z3_OP_TO_REAL: return arg(0);
        case Z3_OP_MUL: return multiply(source, depth);
        case Z3_OP_NOT: return !arg(0);
        case Z3_OP_AND:
        case Z3_OP_OR: {
            z3::expr_vector children(context);
            for (const auto& child : source.args()) children.push_back(project(child, depth + 1));
            return op == Z3_OP_AND ? z3::mk_and(children) : z3::mk_or(children);
        }
        case Z3_OP_IMPLIES: return z3::implies(arg(0), arg(1));
        case Z3_OP_IFF: return arg(0) == arg(1);
        case Z3_OP_XOR: return arg(0) != arg(1);
        case Z3_OP_ITE:
            if (source.is_bool() || source.is_arith()) return z3::ite(arg(0), arg(1), arg(2));
            break;
        case Z3_OP_EQ:
            if (source.arg(0).is_bool() || source.arg(0).is_arith()) return arg(0) == arg(1);
            break;
        case Z3_OP_GE: return arg(0) >= arg(1);
        case Z3_OP_LE: return arg(0) <= arg(1);
        case Z3_OP_GT:
            if (source.arg(0).is_int() && source.arg(1).is_int()) return arg(0) >= arg(1) + 1;
            return arg(0) > arg(1);
        case Z3_OP_LT:
            if (source.arg(0).is_int() && source.arg(1).is_int()) return arg(0) + 1 <= arg(1);
            return arg(0) < arg(1);
        default: break;
        }
        return opaque(source);
    }
};

} // namespace objective_projection_detail

inline OmtProjectedRefutation refute_omt_source_projection(const z3::expr_vector& strict,
                                                           double seconds) {
    using namespace objective_projection_detail;
    OmtProjectedRefutation result;
    if (!std::isfinite(seconds) || seconds <= 0) return result;
    Budget budget(seconds);
    auto& context = strict.ctx();
    try {
        ObjectiveProjection projection(context, budget);
        z3::solver solver(context, "QF_LRA");
        for (const auto& constraint : strict) solver.add(projection.project(constraint));
        solver.add(projection.necessary);
        std::vector<bool> active(projection.product_links.size());

        for (unsigned round = 0; round < 4; ++round) {
            const auto milliseconds = std::floor(1000 * budget.remaining());
            if (milliseconds < 1) throw Expired{};
            solver.set("timeout", static_cast<unsigned>(std::min(milliseconds, 4294967294.)));
            ++result.queries;
            const auto answer = solver.check();
            budget.check();
            if (answer == z3::unsat) {
                using guarded_product_detail::quoted;
                std::ostringstream evidence;
                evidence << "{\"schema\":\"omt-source-sign-projection-v1\",\"symbols\":[";
                bool comma = false;
                for (const auto& [lifted, original] : projection.symbols) {
                    budget.check();
                    if (comma) evidence << ',';
                    comma = true;
                    evidence << '[' << quoted(lifted.to_string()) << ',' << quoted(original.to_string()) << ']';
                }
                evidence << "],\"product_links\":[";
                comma = false;
                for (unsigned i = 0; i < active.size(); ++i) {
                    budget.check();
                    if (!active[i]) continue;
                    if (comma) evidence << ',';
                    comma = true;
                    evidence << quoted(projection.product_links[i].to_string());
                }
                evidence << "]}\n";
                result.script = solver.to_smt2();
                result.certificate = evidence.str();
                result.reason = "source projection UNSAT product_links=" + std::to_string(result.product_links);
                budget.check();
                result.proved = true;
                return result;
            }
            if (answer != z3::sat || round == 3) break;
            const auto witness = solver.get_model();
            unsigned selected = 0;
            for (unsigned i = 0; i < active.size() && selected < 48; ++i) {
                budget.check();
                if (active[i]) continue;
                const auto rule = projection.product_links[i];
                if (!witness.eval(rule, true).is_false()) continue;
                solver.add(rule);
                active[i] = true;
                ++selected;
            }
            if (!selected) break;
            result.product_links += selected;
        }
        result.reason = "source projection undecided";
    } catch (const Expired&) {
        result.reason = "source projection exhausted its allowance";
    } catch (const std::exception& error) {
        result.reason = error.what();
    }
    return result;
}
} // namespace nia
