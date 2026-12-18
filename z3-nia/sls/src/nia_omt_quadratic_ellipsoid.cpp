#include "nia_omt_quadratic_ellipsoid.h"
#include "nia_omt_guarded_product.h"

#include <optional>
#include <unordered_map>
#include <unordered_set>

namespace nia {
namespace {
using guarded_product_detail::Budget;
using guarded_product_detail::Check;
using guarded_product_detail::Expired;
using guarded_product_detail::Polynomial;
using guarded_product_detail::Source;
using guarded_product_detail::Unsupported;
using guarded_product_detail::decimal;
using guarded_product_detail::quoted;
using guarded_product_detail::require;
using Z = mpz_class;
using Q = mpq_class;
using Matrix = std::vector<std::vector<Q>>;

constexpr size_t dimension_limit = 36;
constexpr uint64_t node_limit = 1'000'000;
struct NotPositiveDefinite : Unsupported {
    NotPositiveDefinite() : Unsupported("oriented source objective is not positive definite") {}
};

template <class T, class U>
Q dot(const std::vector<T>& left, const std::vector<U>& right) {
    Q answer;
    for (size_t i = 0; i < left.size(); ++i)
        if (left[i] != 0 && right[i] != 0) answer += Q(left[i]) * Q(right[i]);
    return answer;
}

Z divide(const Z& numerator, const Z& denominator, bool ceiling = false) {
    Z result;
    auto operation = ceiling ? mpz_cdiv_q : mpz_fdiv_q;
    operation(result.get_mpz_t(), numerator.get_mpz_t(), denominator.get_mpz_t());
    return result;
}

void extend_denominator(Z& scale, const Q& term) {
    mpz_lcm(scale.get_mpz_t(), scale.get_mpz_t(), term.get_den_mpz_t());
}

Z exact_integer(const Q& value) {
    if (value.get_den() != 1) throw std::logic_error("nonintegral scaled quadratic coefficient");
    return value.get_num();
}

struct Factorization {
    Matrix lower;
    std::vector<Q> diagonal;

    Factorization(const Matrix& matrix, const Budget& budget)
        : lower(matrix.size(), std::vector<Q>(matrix.size())), diagonal(matrix.size()) {
        for (size_t i = 0; i < matrix.size(); ++i) {
            budget.check();
            lower[i][i] = 1;
            diagonal[i] = matrix[i][i];
            for (size_t k = 0; k < i; ++k)
                diagonal[i] -= lower[i][k] * lower[i][k] * diagonal[k];
            if (diagonal[i] <= 0) throw NotPositiveDefinite{};
            for (size_t j = i + 1; j < matrix.size(); ++j) {
                Q coefficient = matrix[j][i];
                for (size_t k = 0; k < i; ++k)
                    coefficient -= lower[i][k] * lower[j][k] * diagonal[k];
                lower[j][i] = coefficient / diagonal[i];
            }
        }
    }

    std::vector<Q> forward(std::vector<Q> values) const {
        for (size_t i = 0; i < values.size(); ++i)
            for (size_t j = 0; j < i; ++j)
                values[i] -= lower[i][j] * values[j];
        return values;
    }

    std::vector<Q> solve(const std::vector<Q>& rhs) const {
        auto values = forward(rhs);
        for (size_t i = 0; i < values.size(); ++i) values[i] /= diagonal[i];
        for (size_t i = values.size(); i-- > 0;)
            for (size_t j = i + 1; j < values.size(); ++j)
                values[i] -= lower[j][i] * values[j];
        return values;
    }
};

bool integer_symbol(const z3::expr& expression) {
    return expression.is_int() && expression.is_const() && expression.decl().decl_kind() == Z3_OP_UNINTERPRETED;
}

bool occurs(const z3::expr& expression, const z3::expr& symbol, const Budget& budget) {
    std::vector<z3::expr> pending{expression};
    std::unordered_set<unsigned> seen;
    while (!pending.empty()) {
        budget.check();
        const auto node = pending.back();
        pending.pop_back();
        if (z3::eq(node, symbol) || !node.is_app()) return true;
        if (!seen.insert(node.id()).second) continue;
        for (const auto& child : node.args()) pending.push_back(child);
    }
    return false;
}

struct SourceReduction {
    z3::expr_vector hard;
    z3::expr objective;
    std::vector<std::pair<z3::expr, z3::expr>> definitions;

    SourceReduction(const z3::expr_vector& assertions, const z3::expr& expression, const Budget& budget)
        : hard(expression.ctx()), objective(expression) {
        std::vector<z3::expr> pending;
        for (unsigned i = assertions.size(); i-- > 0;) pending.push_back(assertions[i]);
        std::unordered_set<unsigned> seen;
        while (!pending.empty()) {
            budget.check();
            const auto node = pending.back();
            pending.pop_back();
            if (!seen.insert(node.id()).second) continue;
            if (node.is_and()) {
                for (unsigned i = node.num_args(); i-- > 0;) pending.push_back(node.arg(i));
            } else hard.push_back(node);
        }
    }

    // A compulsory equality x = p, with x absent from p, determines a unique
    // integer lift for every remaining assignment. Substitute in all hard
    // assertions and the objective, including constraints that mention x.
    void eliminate(unsigned equality, const z3::expr& symbol, const z3::expr& polynomial,
                   const Budget& budget) {
        z3::expr_vector from(objective.ctx()), to(objective.ctx()), reduced(objective.ctx());
        from.push_back(symbol);
        to.push_back(polynomial);
        for (unsigned i = 0; i < hard.size(); ++i) {
            budget.check();
            if (i != equality) reduced.push_back(hard[i].substitute(from, to));
        }
        objective = objective.substitute(from, to);
        hard = std::move(reduced);
        definitions.emplace_back(symbol, polynomial);
    }

    bool inline_objective(const Budget& budget) {
        if (!integer_symbol(objective)) return false;
        for (unsigned i = 0; i < hard.size(); ++i) {
            budget.check();
            const auto equation = hard[i];
            if (!equation.is_eq()) continue;
            for (unsigned side = 0; side < 2; ++side) {
                const auto variable = equation.arg(side);
                const auto value = equation.arg(1-side);
                if (!z3::eq(variable, objective) || occurs(value, variable, budget)) continue;
                eliminate(i, variable, value, budget);
                return true;
            }
        }
        return false;
    }
};

struct Row {
    std::vector<Z> coefficients;
    Z bound;
    bool equality;
};

struct IndexedPolynomial {
    Z constant;
    std::vector<std::pair<std::vector<size_t>, Z>> terms;

    Z value(const std::vector<Z>& point) const {
        Z answer = constant;
        for (const auto& [indices, coefficient] : terms) {
            Z term = coefficient;
            for (size_t index : indices) term *= point[index];
            answer += term;
        }
        return answer;
    }
};

struct SourceProblem {
    Source source;
    std::vector<z3::expr> variables;
    std::map<std::string, size_t> indices;
    IndexedPolynomial objective;
    std::vector<IndexedPolynomial> atoms;
    std::vector<Row> rows;

    SourceProblem(const z3::expr_vector& hard, const z3::expr& expression, const Budget& budget)
        : source(budget) {
        source.parse(hard, expression);
        require(!source.variables.empty() && source.variables.size() <= dimension_limit,
                "quadratic source dimension is outside the limit");
        for (const auto& [name, variable] : source.variables) {
            indices.emplace(name, variables.size());
            variables.push_back(variable);
        }
        objective = index(source.polynomials.at(expression.id()));
        for (const auto& atom : source.atoms) atoms.push_back(index(atom.difference));
        std::vector<z3::expr> pending;
        for (const auto& formula : hard) pending.push_back(formula);
        const Check check = [&]() { budget.check(); };
        while (!pending.empty()) {
            budget.check();
            auto formula = pending.back();
            pending.pop_back();
            if (formula.is_and()) {
                for (const auto& child : formula.args()) pending.push_back(child);
                continue;
            }
            const bool positive = !formula.is_not();
            if (!positive) formula = formula.arg(0);
            const auto atom_id = source.atom_ids.find(formula.id());
            if (atom_id == source.atom_ids.end()) continue;
            const auto& atom = source.atoms[atom_id->second];
            const bool equality = atom.relation == Z3_OP_EQ;
            if (guarded_product_detail::degree(atom.difference) != 1 || (equality && !positive))
                continue;
            // normalized returns a polynomial required to be nonnegative.
            const auto affine = index(equality ? atom.difference :
                guarded_product_detail::normalized(atom.relation, atom.difference, positive, check));
            Row row{std::vector<Z>(variables.size()), equality ? -affine.constant : affine.constant, equality};
            for (const auto& [ids, coefficient] : affine.terms)
                row.coefficients[ids[0]] = equality ? coefficient : -coefficient;
            rows.push_back(std::move(row));
        }
    }

    IndexedPolynomial index(const Polynomial& polynomial) const {
        IndexedPolynomial result;
        for (const auto& [names, coefficient] : polynomial) {
            if (names.empty()) {
                result.constant = coefficient;
                continue;
            }
            std::vector<size_t> ids;
            for (const auto& name : names) ids.push_back(indices.at(name));
            result.terms.emplace_back(std::move(ids), coefficient);
        }
        return result;
    }

    using TruthCache = std::unordered_map<unsigned, bool>;

    bool compute_truth(const z3::expr& formula, const std::vector<Z>& point,
                       TruthCache& cache, const Budget& budget) const {
        if (formula.is_true() || formula.is_false()) return formula.is_true();
        if (formula.is_not()) return !holds(formula.arg(0), point, cache, budget);
        if (formula.is_and() || formula.is_or()) {
            const bool conjunction = formula.is_and();
            for (const auto& child : formula.args())
                if (holds(child, point, cache, budget) != conjunction) return !conjunction;
            return conjunction;
        }
        const Z value = atoms[source.atom_ids.at(formula.id())].value(point);
        switch (formula.decl().decl_kind()) {
        case Z3_OP_EQ: return value == 0;
        case Z3_OP_LE: return value <= 0;
        case Z3_OP_LT: return value < 0;
        case Z3_OP_GE: return value >= 0;
        case Z3_OP_GT: return value > 0;
        default: throw std::logic_error("unexpected parsed Boolean node");
        }
    }

    bool holds(const z3::expr& formula, const std::vector<Z>& point,
               TruthCache& cache, const Budget& budget) const {
        budget.check();
        const auto found = cache.find(formula.id());
        if (found != cache.end()) return found->second;
        const bool value = compute_truth(formula, point, cache, budget);
        cache.emplace(formula.id(), value);
        return value;
    }

    bool feasible(const z3::expr_vector& hard, const std::vector<Z>& point, const Budget& budget) const {
        TruthCache cache;
        for (const auto& formula : hard)
            if (!holds(formula, point, cache, budget)) return false;
        return true;
    }
};

bool eliminate_affine_coordinate(SourceReduction& reduction, const SourceProblem& problem, const Budget& budget) {
    std::optional<unsigned> chosen;
    const Polynomial* equation = nullptr;
    const Polynomial::value_type* pivot = nullptr;
    for (unsigned i = 0; i < reduction.hard.size(); ++i) {
        budget.check();
        const auto found = problem.source.atom_ids.find(reduction.hard[i].id());
        if (found == problem.source.atom_ids.end()) continue;
        const auto& atom = problem.source.atoms[found->second];
        if (atom.relation != Z3_OP_EQ || guarded_product_detail::degree(atom.difference) != 1
            || (equation && atom.difference.size() >= equation->size())) continue;
        for (const auto& term : atom.difference) {
            if (term.first.size() == 1 && abs(term.second) == 1) {
                chosen = i;
                equation = &atom.difference;
                pivot = &term;
                break;
            }
        }
    }
    if (!chosen) return false;
    auto& context = reduction.objective.ctx();
    const auto& symbol = problem.source.variables.at(pivot->first.front());
    z3::expr_vector terms(context);
    for (const auto& term : *equation) {
        if (&term == pivot) continue;
        const auto coefficient = context.int_val(Z(-pivot->second * term.second).get_str().c_str());
        terms.push_back(term.first.empty() ? coefficient :
                        coefficient * problem.source.variables.at(term.first.front()));
    }
    const auto offset = terms.empty() ? context.int_val(0) : z3::sum(terms);
    reduction.eliminate(*chosen, symbol, offset, budget);
    return true;
}

std::unique_ptr<z3::model> lift_model(const SourceReduction& reduction, const SourceProblem& problem,
                                    const std::vector<Z>& point, const Budget& budget) {
    auto& context = reduction.objective.ctx();
    auto model = std::make_unique<z3::model>(context);
    for (size_t i = 0; i < point.size(); ++i) {
        budget.check();
        auto symbol = problem.variables[i].decl();
        auto value = context.int_val(point[i].get_str().c_str());
        model->add_const_interp(symbol, value);
    }
    for (auto it = reduction.definitions.rbegin(); it != reduction.definitions.rend(); ++it) {
        budget.check();
        auto symbol = it->first.decl();
        auto value = model->eval(it->second, true);
        if (!value.is_int() || !value.is_numeral())
            throw std::logic_error("quadratic equality lift is not an integer value");
        model->add_const_interp(symbol, value);
    }
    return model;
}

struct DualBound {
    std::vector<Q> center;
    Q minimum;
    std::vector<std::pair<size_t, Q>> multipliers;
};

DualBound center_of(const Factorization& factor, const std::vector<Q>& linear, Q constant) {
    auto center = factor.solve(linear);
    for (auto& coordinate : center) coordinate /= -2;
    constant += dot(linear, center) / 2;
    return {std::move(center), std::move(constant), {}};
}

DualBound tighten(const Factorization& factor, const std::vector<Q>& linear, const Q& constant,
                  const std::vector<Row>& rows, const std::vector<Z>& anchor, const Budget& budget) {
    auto initial = center_of(factor, linear, constant);
    struct Direction {
        size_t index;
        double scale, rhs, norm, value = 0;
        std::vector<double> row, inverse;
    };
    std::vector<Direction> directions;
    std::vector<double> point;
    for (const Q& coordinate : initial.center) {
        if (!std::isfinite(coordinate.get_d())) return initial;
        point.push_back(coordinate.get_d());
    }
    std::vector<std::pair<Q, size_t>> order;
    for (size_t i = 0; i < rows.size(); ++i) {
        budget.check();
        const auto& row = rows[i];
        Z max_abs = 0;
        for (const auto& a : row.coefficients) max_abs = std::max(max_abs, Z(abs(a)));
        if (max_abs == 0) continue;
        const Q residual = (Q(row.bound) - dot(row.coefficients, anchor)) / max_abs;
        order.emplace_back(row.equality ? Q(0) : residual, i);
    }
    std::stable_sort(order.begin(), order.end());
    for (const auto& [unused, index] : order) {
        budget.check();
        const Row& row = rows[index];
        Direction d{};
        d.index = index;
        for (const auto& value : row.coefficients) d.scale = std::max(d.scale, std::abs(value.get_d()));
        if (!std::isfinite(d.scale)) return initial;
        d.rhs = row.bound.get_d() / d.scale;
        if (!std::isfinite(d.rhs)) return initial;
        const auto inverse = factor.solve(std::vector<Q>(row.coefficients.begin(), row.coefficients.end()));
        for (size_t i = 0; i < point.size(); ++i) {
            d.row.push_back(row.coefficients[i].get_d() / d.scale);
            d.inverse.push_back(inverse[i].get_d() / d.scale);
            d.norm += d.row.back() * d.inverse.back();
        }
        if (d.norm > 0 && std::isfinite(d.norm)) directions.push_back(std::move(d));
    }
    for (unsigned sweep = 0; sweep < 72; ++sweep) {
        budget.check();
        double change = 0;
        for (auto& d : directions) {
            double gap = -d.rhs;
            for (size_t i = 0; i < point.size(); ++i) gap += d.row[i] * point[i];
            double delta = 2 * gap / d.norm;
            if (!rows[d.index].equality) delta = std::max(delta, -d.value);
            if (!std::isfinite(delta)) return initial;
            d.value += delta;
            for (size_t i = 0; i < point.size(); ++i) {
                const double step = delta * d.inverse[i] / 2;
                point[i] -= step;
                change = std::max(change, std::abs(step));
            }
        }
        if (change < 1e-7) break;
    }
    auto linear_dual = linear;
    Q constant_dual = constant;
    std::vector<std::pair<size_t, Q>> multipliers;
    // The numerical iteration proposes multipliers. Only the exact rational
    // function with valid multiplier signs is used as a lower bound.
    constexpr long denominator = 1L << 20;
    for (const auto& d : directions) {
        budget.check();
        const double scaled = d.value / d.scale * denominator;
        if (!std::isfinite(scaled) || std::abs(scaled) > 9e15) return initial;
        const long numerator = std::lround(scaled);
        if (numerator == 0) continue;
        const auto& row = rows[d.index];
        require(row.equality || numerator >= 0, "negative multiplier for an inequality");
        Q multiplier(numerator, denominator);
        multiplier.canonicalize();
        constant_dual -= multiplier * row.bound;
        for (size_t i = 0; i < linear.size(); ++i)
            linear_dual[i] += multiplier * row.coefficients[i];
        multipliers.emplace_back(d.index, multiplier);
    }
    auto improved = center_of(factor, linear_dual, constant_dual);
    improved.multipliers = std::move(multipliers);
    return improved.minimum >= initial.minimum ? improved : initial;
}

struct AffineCheck {
    bool equality;
    Z remaining_rhs;
    std::vector<Z> coefficients;
    std::vector<Q> squared_support;
};

class Enumeration {
    const SourceProblem& problem_;
    const z3::expr_vector& hard_;
    const Budget& budget_;
    const int orientation_;
    std::vector<Z> point_, units_, poles_, weights_;
    std::vector<std::vector<Z>> trailing_;
    std::vector<std::optional<Z>> lo_, hi_;
    std::vector<AffineCheck> affine_;
    Z scale_ = 1, offset_;

    Z radius() const { return scale_ * (best - 1) - offset_; }

    void visit(int level, const Z& spent) {
        budget_.check();
        if (nodes >= node_limit) throw Expired{};
        ++nodes;
        const Z remaining = radius() - spent;
        if (remaining < 0) return;
        if (level < 0) {
            const Z value = orientation_ * problem_.objective.value(point_);
            if (value >= best || !problem_.feasible(hard_, point_, budget_)) return;
            best = value;
            improvement = point_;
            return;
        }
        const size_t i = static_cast<size_t>(level);
        for (const auto& row : affine_) {
            if (!row.equality && row.remaining_rhs >= 0) continue;
            const auto& support = row.squared_support[i];
            if (row.remaining_rhs * row.remaining_rhs * support.get_den() > remaining * support.get_num()) {
                ++prunes;
                return;
            }
        }
        Z half_width = divide(remaining, weights_[i]);
        mpz_sqrt(half_width.get_mpz_t(), half_width.get_mpz_t());
        Z center = poles_[i];
        for (size_t j = i + 1; j < point_.size(); ++j) center -= trailing_[i][j-i-1] * point_[j];
        Z low = divide(center-half_width, units_[i], true);
        Z high = divide(center+half_width, units_[i]);
        if (lo_[i]) low = std::max(low, *lo_[i]);
        if (hi_[i]) high = std::min(high, *hi_[i]);
        if (low > high) return;
        const Z middle = divide(center, units_[i]);
        Z left = std::min(high, middle);
        Z right = std::max(low, Z(middle+1));
        while (left >= low || right <= high) {
            budget_.check();
            const bool use_left = left >= low &&
                (right > high || abs(units_[i]*left-center) <= abs(units_[i]*right-center));
            point_[i] = use_left ? left-- : right++;
            const Z deviation = units_[i]*point_[i]-center;
            const Z cost = spent + weights_[i]*deviation*deviation;
            if (cost > radius()) break;
            for (auto& row : affine_) row.remaining_rhs -= row.coefficients[i] * deviation;
            visit(level-1, cost);
            for (auto& row : affine_) row.remaining_rhs += row.coefficients[i] * deviation;
        }
    }

public:
    Z best;
    std::vector<Z> improvement;
    uint64_t nodes = 0, prunes = 0;

    Enumeration(const SourceProblem& problem, const z3::expr_vector& hard, const Factorization& factor,
                const DualBound& dual, Z incumbent, int orientation, const Budget& budget)
        : problem_(problem), hard_(hard), budget_(budget), orientation_(orientation),
          point_(factor.diagonal.size()), lo_(point_.size()), hi_(point_.size()), best(std::move(incumbent)) {
        const size_t size = point_.size();
        std::vector<Q> energy;
        extend_denominator(scale_, dual.minimum);
        for (size_t i = 0; i < size; ++i) {
            budget.check();
            Q projected = dual.center[i];
            for (size_t j = i+1; j < size; ++j) projected += factor.lower[j][i] * dual.center[j];
            Z unit = projected.get_den();
            for (size_t j = i+1; j < size; ++j) extend_denominator(unit, factor.lower[j][i]);
            units_.push_back(unit);
            poles_.push_back(exact_integer(projected*unit));
            std::vector<Z> scaled;
            for (size_t j = i+1; j < size; ++j) scaled.push_back(exact_integer(factor.lower[j][i]*unit));
            trailing_.push_back(std::move(scaled));
            energy.emplace_back(factor.diagonal[i] / Z(unit*unit));
            extend_denominator(scale_, energy.back());
        }
        offset_ = exact_integer(scale_ * dual.minimum);
        for (const auto& e : energy) weights_.push_back(exact_integer(scale_ * e));
        for (const auto& row : problem.rows) {
            budget.check();
            size_t count = 0, coordinate = 0;
            for (size_t i = 0; i < size; ++i)
                if (row.coefficients[i] != 0) { ++count; coordinate = i; }
            if (count == 1) {
                const auto& coefficient = row.coefficients[coordinate];
                if (row.equality || coefficient < 0) {
                    const auto b = divide(row.bound, coefficient, true);
                    if (!lo_[coordinate] || b > *lo_[coordinate]) lo_[coordinate] = b;
                }
                if (row.equality || coefficient > 0) {
                    const auto b = divide(row.bound, coefficient);
                    if (!hi_[coordinate] || b < *hi_[coordinate]) hi_[coordinate] = b;
                }
                continue;
            }
            if (count == 0) continue;
            auto row_map = factor.forward(std::vector<Q>(row.coefficients.begin(), row.coefficients.end()));
            Q limit = Q(row.bound)-dot(row.coefficients,dual.center);
            Z scale_row = limit.get_den();
            for (size_t i = 0; i < size; ++i) extend_denominator(scale_row, row_map[i]/units_[i]);
            AffineCheck condition{row.equality, exact_integer(limit*scale_row), {}, {}};
            Q support;
            for (size_t i = 0; i < size; ++i) {
                support += row_map[i]*row_map[i]/factor.diagonal[i];
                condition.coefficients.push_back(exact_integer(row_map[i]*scale_row/units_[i]));
                condition.squared_support.emplace_back(support*Z(scale_row*scale_row)/scale_);
            }
            affine_.push_back(std::move(condition));
        }
    }

    bool complete() {
        try {
            visit(static_cast<int>(point_.size())-1, Z(0));
            budget_.check();
            return true;
        } catch (const Expired&) {
            return false;
        }
    }
};

std::string certificate(const SourceProblem& problem, const SourceReduction& reduction,
                        const DualBound& dual, uint64_t nodes, uint64_t prunes) {
    std::ostringstream out;
    out << "{\"rational_lower_bound\":" << quoted(dual.minimum.get_str()) << ",\"variables\":[";
    for (size_t i = 0; i < problem.variables.size(); ++i) {
        if (i) out << ',';
        out << quoted(problem.variables[i].decl().name().str());
    }
    out << "],\"definitions\":[";
    for (size_t i = 0; i < reduction.definitions.size(); ++i) {
        if (i) out << ',';
        const auto& [symbol, value] = reduction.definitions[i];
        out << "{\"symbol\":" << quoted(symbol.decl().name().str())
            << ",\"value\":" << quoted(value.to_string()) << '}';
    }
    out << "],\"multipliers\":[";
    bool first = true;
    for (const auto& [index, weight] : dual.multipliers) {
        if (!first) out << ',';
        first = false;
        const auto& row = problem.rows[index];
        out << "{\"a\":[";
        for (size_t i = 0; i < row.coefficients.size(); ++i) {
            if (i) out << ',';
            out << quoted(row.coefficients[i].get_str());
        }
        out << "],\"b\":" << quoted(row.bound.get_str())
            << ",\"equality\":" << (row.equality ? "true" : "false")
            << ",\"value\":" << quoted(weight.get_str()) << '}';
    }
    out << "],\"nodes\":" << nodes << ",\"affine_prunes\":" << prunes << '}';
    return out.str();
}
}

OmtQuadraticEllipsoidResult solve_omt_quadratic_ellipsoid(
    const z3::expr_vector& hard, const z3::expr& objective, bool minimize,
    const std::string& incumbent, double seconds, const std::map<std::string, std::string>& anchor) {
    OmtQuadraticEllipsoidResult result;
    if (!std::isfinite(seconds) || seconds <= 0) {
        result.budget_exhausted = true;
        return result;
    }
    const Budget budget(seconds);
    // Keep time to lift the last checked improvement even if enumeration uses
    // its whole search window. That candidate carries no exhaustion claim.
    const Budget search_budget(seconds - std::min(.025, seconds*.10));
    const int orientation = minimize ? 1 : -1;
    try {
        const Z best = orientation * decimal(incumbent);
        SourceReduction reduction(hard, objective, budget);
        for (unsigned i = 0; i < 4 && reduction.inline_objective(budget); ++i) {}
        std::unique_ptr<SourceProblem> problem;
        std::optional<Factorization> factor;
        std::vector<Q> linear;
        for (unsigned attempt = 0;; ++attempt) {
            problem = std::make_unique<SourceProblem>(reduction.hard, reduction.objective, budget);
            const size_t size = problem->variables.size();
            Matrix matrix(size, std::vector<Q>(size));
            linear.assign(size, Q(0));
            bool quadratic = false;
            for (const auto& [ids, coefficient] : problem->objective.terms) {
                if (ids.size() == 1) linear[ids[0]] += orientation * coefficient;
                else {
                    quadratic = true;
                    const Q half = Q(orientation * coefficient) / 2;
                    matrix[ids[0]][ids[1]] += half;
                    matrix[ids[1]][ids[0]] += half;
                }
            }
            require(quadratic, "source objective is not quadratic after its definition is expanded");
            try {
                factor.emplace(matrix, budget);
                break;
            } catch (const NotPositiveDefinite&) {
                if (attempt >= 3 || !eliminate_affine_coordinate(reduction, *problem, budget)) throw;
            }
        }
        const size_t size = problem->variables.size();
        std::vector<Z> starting_point(size, Z(0));
        for (size_t i = 0; i < size; ++i) {
            auto found = anchor.find(problem->variables[i].decl().name().str());
            if (found != anchor.end()) starting_point[i] = decimal(found->second);
        }
        const DualBound dual = tighten(*factor, linear, Q(orientation * problem->objective.constant),
                                       problem->rows, starting_point, budget);
        result.applicable = true;
        Enumeration search(*problem, reduction.hard, *factor, dual, best, orientation, search_budget);
        result.exhausted = search.complete();
        result.nodes = search.nodes;
        result.affine_prunes = search.prunes;
        result.value = Z(orientation * search.best).get_str();
        if (!search.improvement.empty()) result.model = lift_model(reduction, *problem, search.improvement, budget);
        if (result.exhausted) {
            if (!result.model && orientation * problem->objective.value(starting_point) == best
                && problem->feasible(reduction.hard, starting_point, budget)) {
                const auto witness = lift_model(reduction, *problem, starting_point, budget);
                result.incumbent_validated = true;
                for (const auto& [symbol, value] : reduction.definitions) {
                    budget.check();
                    const auto found = anchor.find(symbol.decl().name().str());
                    if (found != anchor.end() &&
                        !z3::eq(witness->eval(symbol, true), objective.ctx().int_val(found->second.c_str()))) {
                        result.incumbent_validated = false;
                        break;
                    }
                }
            }
            result.certificate = certificate(*problem, reduction, dual, search.nodes, search.prunes);
            budget.check();
        }
        else {
            result.budget_exhausted = true;
            result.reason = "quadratic enumeration reached its work or time limit";
        }
    } catch (const Expired&) {
        result.exhausted = false;
        result.budget_exhausted = true;
        result.reason = "quadratic ellipsoid reached its time limit";
    } catch (const Unsupported& error) {
        result.reason = error.what();
    }
    return result;
}
}
