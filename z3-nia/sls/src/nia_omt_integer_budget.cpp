#include "nia_omt_integer_budget.h"
#include "nia_omt_guarded_product.h"

#include <array>
#include <cstdint>
#include <optional>

namespace nia {
namespace {
using guarded_product_detail::Budget;
using guarded_product_detail::Check;
using guarded_product_detail::Expired;
using guarded_product_detail::Polynomial;
using guarded_product_detail::Unsupported;
using guarded_product_detail::add;
using guarded_product_detail::constant;
using guarded_product_detail::decimal;
using guarded_product_detail::multiply;
using guarded_product_detail::quoted;
using guarded_product_detail::scale;

constexpr size_t max_dimensions = 16;
constexpr int max_budget = 256;
using Resolve = std::function<Polynomial(const std::string&)>;

bool integer_variable(const z3::expr& term) {
    return term.is_int() && term.is_const() && term.decl().decl_kind() == Z3_OP_UNINTERPRETED;
}

Polynomial polynomial(const z3::expr& term, const Resolve& resolve, const Check& check,
                      size_t degree, unsigned depth = 0) {
    check();
    if (depth > 128 || !term.is_int() || !term.is_app()) throw Unsupported("unsupported integer polynomial");
    if (term.is_numeral()) return constant(decimal(Z3_get_numeral_string(term.ctx(), term), check));
    if (integer_variable(term)) return resolve(term.decl().name().str());
    const auto op = term.decl().decl_kind();
    if (op != Z3_OP_MUL && op != Z3_OP_ADD && op != Z3_OP_SUB && op != Z3_OP_UMINUS)
        throw Unsupported("unsupported integer polynomial operation");
    Polynomial value;
    if (op == Z3_OP_MUL) value = constant(1);
    for (unsigned i = 0; i < term.num_args(); ++i) {
        auto part = polynomial(term.arg(i), resolve, check, degree, depth + 1);
        if (op == Z3_OP_MUL) value = multiply(value, part, check, degree);
        else {
            const bool negate = op == Z3_OP_UMINUS || (op == Z3_OP_SUB && (i || term.num_args() == 1));
            value = add(std::move(value), part, negate ? -1 : 1, check);
        }
    }
    return value;
}

mpz_class round_down(const mpz_class& numerator, const mpz_class& divisor) {
    mpz_class value;
    mpz_fdiv_q(value.get_mpz_t(), numerator.get_mpz_t(), divisor.get_mpz_t());
    return value;
}

struct Box {
    std::optional<mpz_class> lower, upper;
};

struct BudgetEquality {
    std::vector<std::string> names;
    mpz_class total;
};

struct SourceFacts {
    std::map<std::string, Box> boxes;
    std::map<std::string, z3::expr> definitions;
    std::vector<BudgetEquality> budgets;

    void retain_box(const Polynomial& lhs) {
        for (const auto& [monomial, coefficient] : lhs) {
            if (monomial.empty()) continue;
            const auto constant_term = lhs.find({});
            const mpz_class offset = constant_term == lhs.end() ? mpz_class(0) : constant_term->second;
            auto& box = boxes[monomial[0]];
            if (coefficient > 0) {
                const mpz_class bound = -round_down(offset, coefficient);
                if (!box.lower || bound > *box.lower) box.lower = bound;
            } else {
                const mpz_class bound = round_down(offset, -coefficient);
                if (!box.upper || bound < *box.upper) box.upper = bound;
            }
        }
    }

    void retain_budget(const Polynomial& row) {
        std::vector<std::string> names;
        mpz_class coefficient, total;
        for (const auto& [monomial, factor] : row) {
            if (monomial.empty()) total = -factor;
            else {
                if (names.empty()) coefficient = factor;
                if (factor != coefficient) return;
                names.push_back(monomial[0]);
            }
        }
        if (names.size() < 2 || names.size() > max_dimensions || total % coefficient != 0) return;
        budgets.push_back({std::move(names), mpz_class(total / coefficient)});
    }

    void collect(const z3::expr_vector& hard, const Check& check) {
        std::vector<z3::expr> pending;
        for (const auto& constraint : hard) pending.push_back(constraint);
        const Resolve variable = [](const std::string& name) { return Polynomial{{{name}, 1}}; };
        while (!pending.empty()) {
            check();
            const auto atom = pending.back();
            pending.pop_back();
            if (!atom.is_app()) continue;
            const auto relation = atom.decl().decl_kind();
            if (relation == Z3_OP_AND) {
                for (const auto& child : atom.args()) pending.push_back(child);
                continue;
            }
            if (!guarded_product_detail::comparison(relation) || atom.num_args() != 2 ||
                !atom.arg(0).is_int() || !atom.arg(1).is_int()) continue;
            if (relation == Z3_OP_EQ) {
                // Only top-level conjuncts supply identities and intervals.
                for (unsigned side = 0; side < 2; ++side) {
                    const auto symbol = atom.arg(side);
                    if (integer_variable(symbol) && !z3::eq(symbol, atom.arg(1-side)))
                        definitions.emplace(symbol.decl().name().str(), atom.arg(1-side));
                }
            }
            try {
                auto row = add(polynomial(atom.arg(0), variable, check, 1),
                               polynomial(atom.arg(1), variable, check, 1), -1, check);
                const size_t symbols = row.size() - row.count({});
                if (relation == Z3_OP_EQ && symbols > 1) retain_budget(row);
                if (symbols != 1) continue;
                if (relation == Z3_OP_EQ) {
                    retain_box(row);
                    retain_box(scale(row, -1, check));
                } else retain_box(guarded_product_detail::normalized(relation, row, true, check));
            } catch (const Unsupported&) {
                // Dropping unsupported hard constraints enlarges the relaxation.
            }
        }
    }
};

struct Slice {
    std::vector<std::string> names;
    std::vector<mpz_class> lower;
    std::vector<int> caps;
    int remaining;

    Slice(const BudgetEquality& equality, const SourceFacts& facts) {
        mpz_class budget = equality.total;
        for (const auto& name : equality.names) {
            const auto bound = facts.boxes.find(name);
            if (bound == facts.boxes.end() || !bound->second.lower) throw Unsupported("budget variable lacks a lower bound");
            budget -= *bound->second.lower;
        }
        if (budget < 0 || budget > max_budget) throw Unsupported("integer budget is outside the proof range");
        remaining = static_cast<int>(budget.get_si());
        std::vector<std::pair<int, std::string>> order;
        for (const auto& name : equality.names) {
            const auto& box = facts.boxes.at(name);
            const mpz_class capacity = box.upper ? mpz_class(*box.upper - *box.lower) : budget;
            if (capacity < 0) throw Unsupported("inconsistent box");
            const mpz_class capped = std::min(budget, capacity);
            order.emplace_back(static_cast<int>(capped.get_si()), name);
        }
        std::sort(order.begin(), order.end());
        for (const auto& [cap, name] : order) {
            names.push_back(name);
            lower.push_back(*facts.boxes.at(name).lower);
            caps.push_back(cap);
        }
    }
};

std::vector<mpz_class> coefficients(const z3::expr& objective, bool minimize,
                                    const Slice& slice, const SourceFacts& facts, const Check& check) {
    std::map<std::string, size_t> index;
    std::map<std::string, Polynomial> expanded;
    for (size_t i = 0; i < slice.names.size(); ++i) {
        const auto& name = slice.names[i];
        index.emplace(name, i);
        auto shift = constant(slice.lower[i]);
        shift[{name}] = 1;
        expanded.emplace(name, std::move(shift));
    }
    std::set<std::string> pending;
    const Resolve expand = [&](const std::string& name) -> Polynomial {
        if (auto found = expanded.find(name); found != expanded.end()) return found->second;
        const auto definition = facts.definitions.find(name);
        if (definition == facts.definitions.end() || pending.size() >= 32 || !pending.insert(name).second)
            throw Unsupported("objective is not determined by the budget coordinates");
        auto value = polynomial(definition->second, expand, check, slice.names.size());
        pending.erase(name);
        return expanded.emplace(name, std::move(value)).first->second;
    };
    auto value = polynomial(objective, expand, check, slice.names.size());
    std::vector<mpz_class> dense(size_t{1} << slice.names.size());
    for (const auto& [monomial, coefficient] : value) {
        check();
        size_t support = 0;
        for (const auto& name : monomial) {
            const size_t bit = size_t{1} << index.at(name);
            if (support & bit) throw Unsupported("the expanded objective is not multi-affine");
            support |= bit;
        }
        dense[support] += minimize ? -coefficient : coefficient;
    }
    return dense;
}

class BudgetSearch {
    static constexpr size_t bound_dimensions = 6;
    struct Products { std::vector<mpz_class> lower, upper; };
    const Slice& slice;
    const Budget& clock;
    const mpz_class& threshold;
    std::vector<int> suffix;
    std::vector<std::vector<mpz_class>> terms;
    std::vector<std::map<int, Products>> cache;

    const Products& products(size_t depth, int remaining) {
        auto [entry, fresh] = cache[depth].try_emplace(remaining);
        auto& bounds = entry->second;
        if (!fresh) return bounds;
        const size_t n = slice.caps.size()-depth;
        const size_t masks = size_t{1} << n;
        bounds.lower.assign(masks, 1);
        bounds.upper.assign(masks, 1);
        for (size_t mask = 1; mask < masks; ++mask) {
            clock.check();
            std::array<int, bound_dimensions> pieces{};
            // Equalize the factors within their caps to maximize the product
            // when this monomial can use the whole remaining budget.
            for (int spare = remaining; spare; --spare) {
                size_t least = n;
                for (size_t i = 0; i < n; ++i)
                    if ((mask & (size_t{1} << i)) && pieces[i] < slice.caps[depth+i] &&
                        (least == n || pieces[i] < pieces[least])) least = i;
                if (least == n) break;
                ++pieces[least];
            }
            for (size_t i = 0; i < n; ++i) if (mask & (size_t{1} << i)) {
                const int required = std::max(0, remaining - (suffix[depth] - slice.caps[depth+i]));
                bounds.lower[mask] *= required;
                bounds.upper[mask] *= pieces[i];
            }
        }
        return bounds;
    }

    bool prune(size_t depth, int remaining) {
        if (slice.caps.size()-depth > bound_dimensions) return false;
        const auto& limits = products(depth, remaining);
        const auto& polynomial = terms[depth];
        mpz_class bound;
        for (size_t mask = 0; mask < polynomial.size(); ++mask)
            bound += polynomial[mask] * (polynomial[mask] < 0 ? limits.lower[mask] : limits.upper[mask]);
        return bound <= threshold;
    }

    bool close_pair(size_t depth, int remaining) const {
        const auto& c = terms[depth];
        const mpz_class quadratic = -c[3];
        const mpz_class linear = c[1] - c[2] + remaining*c[3];
        const mpz_class constant_term = c[0] + remaining*c[2];
        const int lo = std::max(0, remaining - slice.caps[depth+1]);
        const int hi = std::min(remaining, slice.caps[depth]);
        auto closed_at = [&](int x) { return (quadratic*x+linear)*x+constant_term <= threshold; };
        if (!closed_at(lo) || !closed_at(hi)) return false;
        if (quadratic < 0) {
            const mpz_class point = round_down(-linear, 2*quadratic);
            for (int offset : {0, 1}) {
                const mpz_class coordinate = point + offset;
                if (coordinate > lo && coordinate < hi && !closed_at(static_cast<int>(coordinate.get_si())))
                    return false;
            }
        }
        return true;
    }

public:
    uint64_t prefixes = 0, pruned = 0;

    BudgetSearch(const Slice& domain, const Budget& budget, const mpz_class& cutoff,
                 std::vector<mpz_class> polynomial)
        : slice(domain), clock(budget), threshold(cutoff), suffix(slice.caps.size()+1),
          terms(slice.caps.size()-1), cache(terms.size()) {
        terms.front() = std::move(polynomial);
        for (size_t i = slice.caps.size(); i > 0; --i) suffix[i-1] = suffix[i]+slice.caps[i-1];
        for (size_t i = 1; i < terms.size(); ++i) terms[i].resize(terms[i-1].size()/2);
    }

    bool closed(size_t depth, int remaining) {
        clock.check();
        if (remaining < 0 || remaining > suffix[depth]) return true;
        if (slice.caps.size()-depth == 2) {
            ++prefixes;
            return close_pair(depth, remaining);
        }
        if (prune(depth, remaining)) {
            ++pruned;
            return true;
        }
        const int lo = std::max(0, remaining-suffix[depth+1]);
        const int hi = std::min(remaining, slice.caps[depth]);
        const auto& parent = terms[depth];
        auto& child = terms[depth+1];
        for (int value = lo; value <= hi; ++value) {
            clock.check();
            for (size_t mask = 0; mask < child.size(); ++mask)
                child[mask] = parent[2*mask] + value*parent[2*mask+1];
            if (!closed(depth+1, remaining-value)) return false;
        }
        return true;
    }
};
} // namespace

OmtIntegerBudgetProof refute_omt_integer_budget(const z3::expr_vector& hard, const z3::expr& objective,
                                               bool minimize, const std::string& incumbent, double seconds) {
    OmtIntegerBudgetProof result;
    if (!std::isfinite(seconds) || seconds <= 0) return result;
    Budget clock(seconds);
    const Check check = [&] { clock.check(); };
    try {
        const mpz_class threshold = decimal(incumbent, check)*(minimize ? -1 : 1);
        SourceFacts facts;
        facts.collect(hard, check);
        for (const auto& equality : facts.budgets) {
            try {
                Slice domain(equality, facts);
                BudgetSearch search(domain, clock, threshold, coefficients(objective, minimize, domain, facts, check));
                if (!search.closed(0, domain.remaining)) continue;
                check();
                std::ostringstream certificate;
                certificate << "{\"schema\":\"omt-integer-budget-v1\",\"remaining\":" << domain.remaining
                            << ",\"prefixes\":" << search.prefixes << ",\"pruned\":" << search.pruned
                            << ",\"coordinates\":[";
                for (size_t i = 0; i < domain.names.size(); ++i) {
                    if (i) certificate << ',';
                    certificate << '[' << quoted(domain.names[i]) << ',' << quoted(domain.lower[i].get_str())
                                << ',' << domain.caps[i] << ']';
                }
                certificate << "]}";
                result.reason = "integer_budget UNSAT prefixes=" + std::to_string(search.prefixes)
                    + " pruned=" + std::to_string(search.pruned);
                result.certificate = certificate.str();
                check();
                result.proved = true;
                return result;
            } catch (const Unsupported& error) {
                result.reason = error.what();
            }
        }
        if (result.reason.empty()) result.reason = "no integer budget refutes strict improvement";
    } catch (const Expired&) {
        result.reason = "integer budget proof exhausted its allowance";
    } catch (const std::exception& error) {
        result.reason = error.what();
    }
    return result;
}
}
