#include "nia_omt_source_gram.h"
#include "nia_omt_bound_quadratic.h"
#include "nia_omt_exact_coefficient.h"
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <limits>
#include <numeric>
#include <set>
#include <stdexcept>
#include <tuple>

namespace nia { namespace source_gram {
namespace {
namespace gp = guarded_product_detail;
namespace qd = bound_quadratic_detail;
using Q = mpq_class;
using Z = mpz_class;
using M = certificate_terms::Monomial;
using P = certificate_terms::Polynomial;
using B = certificate_terms::Basis;
using Premise = certificate_terms::Premise;
using RP = std::map<M, Q>;
using Point = std::map<std::string, Q>;
using Form = std::vector<std::pair<std::string, Z>>;
using Matrix = std::vector<std::vector<Q>>;
using Check = std::function<void()>;
void need(bool ok, const char* why) { if (!ok) throw std::invalid_argument(why); }
void tick(const Check& check) { if (check) check(); }
void qguard(const Q& q, std::size_t bits = 8192) {
    need(mpz_sgn(q.get_den_mpz_t()) > 0 && mpz_sizeinbase(q.get_num_mpz_t(), 2) <= bits &&
         mpz_sizeinbase(q.get_den_mpz_t(), 2) <= bits, "source Gram rational bit capacity");
}
Q absolute(const Q& q) { return q < 0 ? Q(-q) : q; }
Z absolute(const Z& z) { return z < 0 ? Z(-z) : z; }
void put(RP& p, const M& monomial, const Q& coefficient) {
    need(monomial.size() <= 3 && std::is_sorted(monomial.begin(), monomial.end()), "source Gram polynomial degree/order");
    auto& q = p[monomial]; q += coefficient; qguard(q);
    if (!q) p.erase(monomial);
    need(p.size() <= 4096, "source Gram polynomial monomial capacity");
}
RP rational(const P& p) { RP result; for (const auto& term : p) put(result, term.first, Q(term.second)); return result; }
RP constant(const Q& q) { RP result; if (q) put(result, {}, q); return result; }
RP add(RP left, const RP& right, const Q& scale = Q(1), const Check& check = {}) {
    for (const auto& term : right) { tick(check); put(left, term.first, Q(term.second * scale)); }
    return left;
}
RP times(const RP& left, const RP& right, const Check& check) {
    need(left.empty() || right.size() <= 131072 / left.size(), "source Gram multiplication work capacity");
    RP result;
    for (const auto& a : left) for (const auto& b : right) {
        tick(check); M monomial = a.first; monomial.insert(monomial.end(), b.first.begin(), b.first.end());
        std::sort(monomial.begin(), monomial.end()); put(result, monomial, Q(a.second * b.second));
    }
    return result;
}
std::size_t degree(const RP& p) { std::size_t d = 0; for (const auto& term : p) d = std::max(d, term.first.size()); return d; }
Q at(const RP& p, const Point& point, const Check& check) {
    Q result = 0;
    for (const auto& term : p) {
        tick(check); Q value = term.second;
        for (const auto& variable : term.first) {
            auto found = point.find(variable); need(found != point.end(), "complete source Gram point required");
            value *= found->second; qguard(value, 65536);
        }
        result += value; qguard(result, 65536);
    }
    return result;
}
P integral(const RP& p) {
    P result;
    for (const auto& term : p) {
        qguard(term.second); need(term.second.get_den() == 1, "integral source Gram basis required");
        result.emplace(term.first, term.second.get_num());
    }
    return result;
}
struct Primitive { P polynomial; Q scale; };
Primitive primitive(const RP& input, bool equality = false) {
    need(!input.empty(), "nonzero source Gram primitive required");
    Z denominator = 1, divisor = 0;
    for (const auto& term : input) {
        mpz_lcm(denominator.get_mpz_t(), denominator.get_mpz_t(), term.second.get_den_mpz_t());
        gp::integer_guard(denominator);
    }
    for (const auto& term : input) {
        Q value = term.second * denominator; need(value.get_den() == 1, "source Gram denominator clearing");
        mpz_gcd(divisor.get_mpz_t(), divisor.get_mpz_t(), value.get_num_mpz_t());
    }
    if (equality && input.begin()->second < 0) divisor = -divisor;
    Q scale(divisor, denominator); scale.canonicalize();
    return {integral(add({}, input, Q(1) / scale)), scale};
}
RP form_poly(const Form& form) { RP result; for (const auto& term : form) put(result, M{term.first}, Q(term.second)); return result; }
Form normalize_form(std::map<std::string, Q> form) {
    for (auto it = form.begin(); it != form.end();) { if (!it->second) it = form.erase(it); else ++it; }
    if (form.empty()) return {};
    Z denominator = 1, divisor = 0;
    for (const auto& term : form) { mpz_lcm(denominator.get_mpz_t(), denominator.get_mpz_t(), term.second.get_den_mpz_t()); gp::integer_guard(denominator); }
    for (const auto& term : form) { Q value = term.second * denominator; mpz_gcd(divisor.get_mpz_t(), divisor.get_mpz_t(), value.get_num_mpz_t()); }
    if (form.begin()->second < 0) divisor = -divisor;
    Form result;
    for (const auto& term : form) { Q value = term.second * denominator / divisor; need(value.get_den() == 1, "integral source frame form"); result.emplace_back(term.first, value.get_num()); }
    return result;
}
struct Rref { Matrix rows, operations; std::vector<std::size_t> pivots; };
Rref rref(Matrix rows, const Check& check) {
    Rref result; if (rows.empty()) return result;
    Matrix operations(rows.size(), std::vector<Q>(rows.size(), 0));
    for (std::size_t i = 0; i < rows.size(); ++i) operations[i][i] = 1;
    std::size_t next = 0;
    for (std::size_t col = 0; col < rows[0].size() && next < rows.size(); ++col) {
        tick(check); auto pivot = next; while (pivot < rows.size() && !rows[pivot][col]) ++pivot;
        if (pivot == rows.size()) continue;
        std::swap(rows[next], rows[pivot]); std::swap(operations[next], operations[pivot]); Q scale = rows[next][col];
        for (auto& q : rows[next]) { q /= scale; qguard(q, 65536); }
        for (auto& q : operations[next]) { q /= scale; qguard(q, 65536); }
        for (std::size_t i = 0; i < rows.size(); ++i) if (i != next && rows[i][col]) {
            tick(check); scale = rows[i][col];
            for (std::size_t j = 0; j < rows[i].size(); ++j) { rows[i][j] -= scale * rows[next][j]; qguard(rows[i][j], 65536); }
            for (std::size_t j = 0; j < operations[i].size(); ++j) { operations[i][j] -= scale * operations[next][j]; qguard(operations[i][j], 65536); }
        }
        result.pivots.push_back(col); ++next;
    }
    rows.resize(next); operations.resize(next); result.rows = std::move(rows); result.operations = std::move(operations); return result;
}
struct Problem {
    const std::vector<Premise>& premises;
    std::vector<std::string> design, free;
    std::string alias, eliminated;
    Point model;
    RP source_objective, objective, sum, replacement;
    Z N;
    Q lower, alias_weight, sum_scale;
    std::size_t alias_index = 0, sum_index = 0;
    unsigned max_degree = 2;
    std::vector<int> localizers;
    std::vector<B> derived_bounds;
    std::vector<Point> bank;

    Problem(const std::vector<Premise>& input, const std::vector<std::string>& variables,
            const P& normalized_objective, const Z& normalized_best,
            const OmtProofHandoffHints& hints, const Options& options, const Check& check)
        : premises(input), source_objective(rational(normalized_objective)), objective(source_objective) {
        const std::set<std::string> names(variables.begin(), variables.end());
        need(names.size() == variables.size() && names.size() <= max_source_variables, "bounded original Gram source dimension");
        need(hints.incumbent_source_observation.status == "available", "available own source model required");
        for (const auto& name : names) {
            auto value = hints.incumbent_source_observation.values.find(name);
            need(value != hints.incumbent_source_observation.values.end(), "complete own original-source Gram model");
            model.emplace(name, Q(gp::decimal(value->second, check)));
        }
        lower = at(source_objective, model, check);
        need(lower == normalized_best, "own source objective matches the current incumbent");
        for (const auto& premise : premises) {
            tick(check);
            const auto p = rational(premise.poly);
            need(premise.provenance_kind == "source_common" && degree(p) <= 3, "original source-only Gram premises");
            for (const auto& term : p) for (const auto& name : term.first) need(names.count(name), "declared Gram premise variable");
            const Q value = at(p, model, check); need(premise.equality ? value == 0 : value >= 0, "own model satisfies every original source assertion");
        }
        eliminate_objective_alias(check);
        for (const auto& name : names) if (name != alias) design.push_back(name);
        free = design;
        max_degree = degree(objective) > 2 ? 3 : 2;
        if (max_degree == 3) eliminate_count_equality(check);

        // The incumbent contributes the zero-face condition. Other complete
        // source points only supply directions or integer roots.
        const auto bank_limit = 1 + std::min<std::size_t>(23, options.max_source_probes);
        auto add_point = [&](const std::map<std::string, std::string>& input) {
            if (bank.size() >= bank_limit) return;
            Point point;
            for (const auto& name : design) {
                auto found = input.find(name);
                if (found == input.end()) return;
                point.emplace(name, Q(gp::decimal(found->second, check)));
            }
            if (std::find(bank.begin(), bank.end(), point) == bank.end()) bank.push_back(std::move(point));
        };
        add_point(hints.incumbent_source_observation.values);
        const auto size = std::max(hints.blocked_moves.size(), hints.repair_states.size());
        for (std::size_t i = 0; i < size && bank.size() < bank_limit; ++i) {
            if (options.use_boundary && i < hints.blocked_moves.size()) {
                const auto& source = hints.blocked_moves[i].source_observation;
                if (source.status == "available") add_point(source.values);
            }
            if (options.use_repair && i < hints.repair_states.size()) {
                const auto& source = hints.repair_states[i].source_observation;
                if (source.status == "available") add_point(source.values);
            }
        }
    }

    void eliminate_objective_alias(const Check& check) {
        if (source_objective.size() != 1 || source_objective.begin()->first.size() != 1)
            return;
        const auto& objective_term = *source_objective.begin();
        const auto& variable = objective_term.first.front();
        std::vector<std::size_t> definitions;
        for (std::size_t i = 0; i < premises.size(); ++i) {
            tick(check);
            const auto& p = premises[i];
            if (!p.equality) continue;
            auto coefficient = p.poly.find(objective_term.first);
            if (coefficient == p.poly.end() || (coefficient->second != 1 && coefficient->second != -1))
                continue;
            const bool isolated = std::none_of(p.poly.begin(), p.poly.end(), [&](const auto& term) {
                return term.first != objective_term.first &&
                    std::find(term.first.begin(), term.first.end(), variable) != term.first.end();
            });
            if (isolated) definitions.push_back(i);
        }
        if (definitions.size() != 1) return;
        alias = variable;
        alias_index = definitions.front();
        const auto definition = rational(premises[alias_index].poly);
        alias_weight = objective_term.second / definition.at(objective_term.first);
        objective = add(source_objective, definition, Q(-alias_weight), check);
        need(at(objective, model, check) == lower, "source objective definition agrees at the own model");
    }

    void eliminate_count_equality(const Check& check) {
        need(2 <= design.size() && design.size() <= 32, "bounded source count dimension");
        struct Sum { std::size_t index; Z n; Q scale; };
        std::vector<Sum> sums;
        for (std::size_t i = 0; i < premises.size(); ++i) {
            tick(check);
            if (!premises[i].equality) continue;
            const auto p = rational(premises[i].poly);
            bool linear = true;
            for (const auto& term : p) if (!term.first.empty() && (term.first.size() != 1 || term.first[0] == alias)) linear = false;
            if (!linear) continue;
            const auto first = p.find(M{design.front()});
            if (first == p.end() || (first->second != 1 && first->second != -1)) continue;
            for (const auto& name : design) { auto term = p.find(M{name}); if (term == p.end() || term->second != first->second) linear = false; }
            if (!linear) continue;
            auto zero = p.find(M{}); Q n = -(zero == p.end() ? Q(0) : zero->second) / first->second;
            if (n > 0 && n.get_den() == 1) sums.push_back({i, n.get_num(), first->second});
        }
        need(sums.size() == 1, "cubic Gram requires one complete source simplex");
        sum_index = sums[0].index; N = sums[0].n; sum_scale = sums[0].scale;
        sum = constant(Q(-N)); for (const auto& name : design) put(sum, M{name}, 1);
        std::vector<std::pair<std::string, std::size_t>> missing_upper;
        for (const auto& name : design) {
            const P lo{{M{name}, Z(1)}}, hi{{M{}, N}, {M{name}, Z(-1)}};
            auto lower_id = premises.size(), upper_id = premises.size();
            for (std::size_t i = 0; i < premises.size(); ++i) if (!premises[i].equality) {
                if (premises[i].poly == lo && lower_id == premises.size()) lower_id = i;
                if (premises[i].poly == hi && upper_id == premises.size()) upper_id = i;
            }
            need(lower_id < premises.size(), "source simplex requires nonnegative counts");
            localizers.push_back(static_cast<int>(lower_id));
            if (upper_id == premises.size()) missing_upper.emplace_back(name, lower_id);
            if (model.at(name) > 0 && (eliminated.empty() || model.at(name) > model.at(eliminated))) eliminated = name;
        }
        for (const auto& [name, lower_id] : missing_upper) {
            // N - x_i = sum_{j != i} x_j - (sum_j x_j - N).
            certificate_terms::AffineWeights weights{{sum_index, Z(-sum_scale.get_num())}};
            for (auto id : localizers) if (static_cast<std::size_t>(id) != lower_id) weights.emplace_back(id, 1);
            std::sort(weights.begin(), weights.end());
            auto bound = certificate_terms::affine_combination(premises, std::move(weights), check);
            need(bound.poly == P{{M{}, N}, {M{name}, Z(-1)}}, "source simplex upper identity");
            derived_bounds.push_back(std::move(bound));
        }
        need(!eliminated.empty(), "positive own count pivot");
        replacement = constant(Q(N));
        free.erase(std::find(free.begin(), free.end(), eliminated));
        for (const auto& name : free) put(replacement, M{name}, -1);
        need((free.size() + 1) * (free.size() + 2) * (free.size() + 3) / 6 <= 4096,
             "complete degree-three coefficient row capacity");
    }
};
std::vector<Form> source_forms(const Problem& problem, Statistics& stats, const Check& check) {
    std::vector<Point> points;
    for (const auto& point : problem.bank)
        if (at(problem.sum, point, check) == 0) points.push_back(point);
    need(!points.empty(), "own complete source point is first Gram proposal");
    for (const auto& name : problem.design) need(points[0].at(name) == problem.model.at(name), "own source point is first");
    auto coordinates = problem.design;
    if (!problem.eliminated.empty()) coordinates.erase(coordinates.begin());
    Matrix independent;
    for (std::size_t i = 1; i < points.size(); ++i) {
        tick(check); std::vector<Q> row;
        for (const auto& name : coordinates) row.push_back(Q(points[i].at(name) - points[0].at(name)));
        auto trial = independent; trial.push_back(row);
        if (rref(trial, check).pivots.size() > independent.size()) independent.push_back(std::move(row));
    }
    const auto frame = rref(independent, check); const auto rank = frame.pivots.size();
    std::set<Form> forms;
    for (const auto& name : problem.design) forms.insert(Form{{name, 1}});
    Form total; for (const auto& name : problem.design) total.emplace_back(name, 1);
    if (!total.empty()) forms.insert(total);
    for (std::size_t i = 0; i < problem.design.size(); ++i) for (std::size_t j = i + 1; j < problem.design.size(); ++j)
        for (int sign : {1, -1}) forms.insert(Form{{problem.design[i], 1}, {problem.design[j], sign}});
    auto add_form = [&](std::map<std::string, Q> candidate, std::size_t bits = 32) {
        auto form = normalize_form(std::move(candidate));
        if (!form.empty() && std::all_of(form.begin(), form.end(), [&](const auto& term) {
                return mpz_sizeinbase(term.second.get_mpz_t(), 2) <= bits;
            })) forms.insert(std::move(form));
    };
    for (std::size_t i = 0; i < rank; ++i) {
        std::map<std::string, Q> form;
        for (std::size_t j = 0; j < rank; ++j) form.emplace(coordinates[frame.pivots[j]], frame.operations[j][i]);
        add_form(std::move(form));
    }
    for (std::size_t col = 0; col < coordinates.size(); ++col)
        if (std::find(frame.pivots.begin(), frame.pivots.end(), col) == frame.pivots.end()) {
            std::map<std::string, Q> form{{coordinates[col], Q(1)}};
            for (std::size_t j = 0; j < rank; ++j) form.emplace(coordinates[frame.pivots[j]], Q(-frame.rows[j][col]));
            add_form(std::move(form));
        }
    if (problem.max_degree == 2) {
        for (const auto& premise : problem.premises) {
            if (gp::degree(premise.poly) != 1) continue;
            std::map<std::string, Q> form;
            for (const auto& term : premise.poly) {
                if (term.first.empty()) continue;
                if (term.first.front() == problem.alias) {
                    form.clear();
                    break;
                }
                form.emplace(term.first.front(), Q(term.second));
            }
            add_form(std::move(form));
        }
        P quadratic;
        for (const auto& term : problem.objective) if (term.first.size() == 2) {
            need(term.second.get_den() == 1, "integer source Hessian");
            quadratic.emplace(term.first, term.second.get_num());
        }
        qd::PsdQuadratic factorization;
        if (!quadratic.empty() && qd::exact_psd(quadratic, factorization, check)) {
            for (const auto& factor : factorization.integer_factors) {
                std::map<std::string, Q> form;
                for (std::size_t i = 0; i < factorization.variables.size(); ++i)
                    form.emplace(factorization.variables[i], Q(factor.coefficients[i]));
                add_form(std::move(form), 256);
            }
        }
    }
    stats.source_points = points.size(); stats.source_rank = rank; stats.forms = forms.size();
    return {forms.begin(), forms.end()};
}
void monomials(std::vector<M>& result, const std::vector<std::string>& names, M prefix, std::size_t start, unsigned remaining) {
    if (!remaining) { result.push_back(std::move(prefix)); return; }
    for (std::size_t i = start; i < names.size(); ++i) { auto next = prefix; next.push_back(names[i]); monomials(result, names, std::move(next), i, remaining - 1); }
}
constexpr int no_gram = -2;
struct Item { B basis; RP projected, quadratic; Q scale; int gram = no_gram; };
struct Catalog {
    const Problem& p;
    const Options& options;
    const Check& check;
    Statistics& stats;
    std::size_t limit;
    std::vector<Item> items;
    std::map<RP, std::size_t> keys;
    std::map<M, RP> projection_cache;
    std::map<M, Q> model_cache;
    std::map<RP, std::pair<RP, B>> square_cache;
    std::map<std::vector<std::size_t>, RP> product_cache;
    std::map<std::pair<Form, Z>, std::pair<RP, B>> adjacent_cache;
    std::size_t product_cells = 0, adjacent_cells = 0;
    Catalog(const Problem& problem, const Options& config, const Check& checkpoint, Statistics& statistics)
        : p(problem), options(config), check(checkpoint), stats(statistics), limit(std::min<std::size_t>(12288, config.max_columns)) {
        need(limit > 0 && options.max_support > 0, "positive source Gram caller capacities");
    }
    void discover() { tick(check); need(++stats.discovery_attempts <= 250000, "source Gram constructor work capacity"); }
    Q value(const RP& polynomial) {
        Q result = 0;
        for (const auto& term : polynomial) {
            tick(check); auto found = model_cache.find(term.first);
            if (found == model_cache.end()) {
                Q product = 1;
                for (const auto& name : term.first) { product *= p.model.at(name); qguard(product, 65536); }
                found = model_cache.emplace(term.first, product).first;
            }
            result += term.second * found->second; qguard(result, 65536);
        }
        return result;
    }
    RP project(const RP& polynomial) {
        if (p.eliminated.empty()) return polynomial;
        RP result;
        for (const auto& term : polynomial) {
            tick(check); auto found = projection_cache.find(term.first);
            if (found == projection_cache.end()) {
                RP q = constant(1);
                for (const auto& name : term.first) q = times(q, name == p.eliminated ? p.replacement : RP{{M{name}, Q(1)}}, check);
                need(projection_cache.size() < 512 && stats.projection_cells + q.size() <= 8192, "source projection recipe capacity");
                stats.projection_cells += q.size(); found = projection_cache.emplace(term.first, std::move(q)).first;
                stats.projection_plans = projection_cache.size();
            } else ++stats.projection_hits;
            result = add(std::move(result), found->second, term.second, check);
        }
        return result;
    }
    B weighted(B atom, int premise) {
        if (premise < 0) return atom;
        B localizer; localizer.kind = "inequality"; localizer.premise = static_cast<std::size_t>(premise); localizer.poly = p.premises.at(localizer.premise).poly;
        B result; result.kind = "product";
        result.poly = gp::multiply(localizer.poly, atom.poly, check, 3);
        result.factor_terms = {std::move(localizer), std::move(atom)};
        std::sort(result.factor_terms.begin(), result.factor_terms.end(), [](const B& a, const B& b) {
            return certificate_terms::polynomial_key(a.poly) < certificate_terms::polynomial_key(b.poly);
        });
        return result;
    }
    bool insert(B basis, const RP& raw, int gram = no_gram, RP quadratic = {}, int sign = 1) {
        discover();
        for (const auto& term : raw)
            need(std::find(term.first.begin(), term.first.end(), p.alias) == term.first.end(),
                 "source constructor excludes the eliminated objective alias");
        const Q v = value(raw);
        need(basis.equality ? v == 0 : (v >= 0 && sign == 1), "source constructor sign at own model");
        if (v && basis.kind != "constant") { ++stats.forced_zero; return false; }
        auto projected = project(raw); if (projected.empty()) return false;
        Q scale = 0; for (const auto& term : projected) scale = std::max(scale, absolute(term.second));
        scale *= sign;
        auto normalized = add({}, projected, Q(1) / scale, check);
        if (keys.count(normalized)) return false;
        need(items.size() < limit, "source Gram selected column capacity");
        keys.emplace(normalized, items.size()); items.push_back({std::move(basis), std::move(normalized), std::move(quadratic), scale, gram});
        stats.columns = items.size(); return true;
    }
    bool uses_design_coordinates(const RP& polynomial) const {
        return p.alias.empty() || std::none_of(polynomial.begin(), polynomial.end(), [&](const auto& term) {
            return std::find(term.first.begin(), term.first.end(), p.alias) != term.first.end();
        });
    }
    void add_equalities() {
        for (std::size_t id = 0; id < p.premises.size(); ++id) {
            const auto& premise = p.premises[id];
            if (!premise.equality || premise.poly.empty()) continue;
            if (!p.eliminated.empty() && id == p.sum_index) continue;
            const auto polynomial = rational(premise.poly);
            if (!uses_design_coordinates(polynomial) || degree(polynomial) > p.max_degree) continue;
            std::vector<M> multipliers;
            for (unsigned d = 0; d <= p.max_degree - degree(polynomial); ++d)
                monomials(multipliers, p.free, {}, 0, d);
            for (const auto& monomial : multipliers) {
                const auto product = gp::multiply(premise.poly, P{{monomial, Z(1)}}, check, p.max_degree);
                B basis;
                basis.kind = "equality_multiple";
                basis.equality = true;
                basis.premise = id;
                basis.multiplier = monomial;
                basis.poly = product;
                const auto raw = rational(product);
                // Each free coefficient is represented by its positive and
                // negative parts in the single nonnegative coefficient LP.
                insert(basis, raw);
                insert(std::move(basis), raw, no_gram, {}, -1);
            }
        }
    }
    const P& fact_polynomial(std::size_t id) const {
        return id < p.premises.size() ? p.premises[id].poly : p.derived_bounds[id - p.premises.size()].poly;
    }
    B affine_fact(std::size_t id) const {
        if (id >= p.premises.size()) return p.derived_bounds[id - p.premises.size()];
        B fact;
        fact.kind = "inequality";
        fact.premise = id;
        fact.poly = fact_polynomial(id);
        return fact;
    }
    RP source_product(const std::vector<std::size_t>& factors) {
        auto found = product_cache.find(factors); if (found != product_cache.end()) return found->second;
        RP result = rational(fact_polynomial(factors.back()));
        if (factors.size() > 1) { auto prefix = factors; prefix.pop_back(); result = times(source_product(prefix), result, check); }
        if (product_cache.size() < 4096 && product_cells + result.size() <= 65536) {
            product_cells += result.size(); product_cache.emplace(factors, result);
        }
        return result;
    }
    std::pair<RP, B> adjacent(const Form& form, const Z& k) {
        auto key = std::make_pair(form, k); auto found = adjacent_cache.find(key);
        if (found != adjacent_cache.end()) return found->second;
        auto f = form_poly(form); auto q = times(add(f, constant(Q(-k))), add(f, constant(Q(-k - 1))), check);
        B basis; basis.kind = "integer_adjacent"; basis.form = integral(f); basis.k = k; basis.poly = integral(q);
        auto answer = std::make_pair(std::move(q), std::move(basis));
        if (adjacent_cache.size() < 4096 && adjacent_cells + answer.first.size() <= 65536) {
            adjacent_cells += answer.first.size(); adjacent_cache.emplace(std::move(key), answer);
        }
        return answer;
    }
    void build(const std::vector<Form>& forms) {
        std::vector<RP> frame{constant(1)};
        for (const auto& name : p.free) frame.push_back(add(RP{{M{name}, Q(1)}}, constant(Q(-p.model.at(name)))));
        auto vectors = frame;
        for (std::size_t i = 0; i < frame.size(); ++i) for (std::size_t j = i + 1; j < frame.size(); ++j)
            for (int sign : {1, -1}) vectors.push_back(add(frame[i], frame[j], sign, check));
        std::vector<int> localizers{-1};
        localizers.insert(localizers.end(), p.localizers.begin(), p.localizers.end());
        for (int tag : localizers) for (const auto& form : vectors) {
            discover();
            if ((tag < 0 || value(rational(p.premises[tag].poly)) > 0) && value(form) != 0) { ++stats.forced_zero; continue; }
            auto found = square_cache.find(form);
            if (found == square_cache.end()) {
                auto q = times(form, form, check); B basis; basis.kind = "square"; basis.form = integral(form); basis.poly = integral(q);
                found = square_cache.emplace(form, std::make_pair(std::move(q), std::move(basis))).first;
            }
            B basis = weighted(found->second.second, tag); insert(basis, rational(basis.poly), tag, found->second.first);
        }
        std::vector<std::size_t> lower;
        std::map<std::size_t, Q> fact_values;
        for (std::size_t i = 0; i < p.premises.size(); ++i) if (!p.premises[i].equality) {
            const auto q = rational(p.premises[i].poly);
            if (!uses_design_coordinates(q)) continue;
            if (degree(q) <= 1) {
                lower.push_back(i);
                fact_values.emplace(i, value(q));
            } else if (degree(q) <= p.max_degree) {
                B basis;
                basis.kind = "inequality";
                basis.premise = i;
                basis.poly = p.premises[i].poly;
                insert(std::move(basis), q);
            }
        }
        for (std::size_t offset = 0; offset < p.derived_bounds.size(); ++offset) {
            const auto id = p.premises.size() + offset;
            lower.push_back(id);
            fact_values.emplace(id, value(rational(fact_polynomial(id))));
        }
        auto product = [&](const std::vector<std::size_t>& factors) {
            discover(); bool positive = true; for (auto id : factors) if (fact_values.at(id) <= 0) positive = false;
            if (positive) { ++stats.forced_zero; return; }
            auto raw = source_product(factors);
            B basis;
            if (factors.size() == 1) basis = affine_fact(factors.front());
            else {
                basis.kind = "product";
                basis.poly = integral(raw);
                if (factors.back() < p.premises.size()) basis.factors = factors;
                else {
                    for (auto id : factors) basis.factor_terms.push_back(affine_fact(id));
                    std::sort(basis.factor_terms.begin(), basis.factor_terms.end(), [](const B& a, const B& b) {
                        return certificate_terms::polynomial_key(a.poly) < certificate_terms::polynomial_key(b.poly);
                    });
                }
            }
            insert(std::move(basis), raw);
        };
        for (std::size_t i = 0; i < lower.size(); ++i) product({lower[i]});
        for (std::size_t i = 0; i < lower.size(); ++i) for (std::size_t j = i; j < lower.size(); ++j) product({lower[i], lower[j]});
        if (p.max_degree == 3)
            for (std::size_t i = 0; i < lower.size(); ++i) for (std::size_t j = i; j < lower.size(); ++j)
                for (std::size_t k = j; k < lower.size(); ++k) product({lower[i], lower[j], lower[k]});
        add_equalities();
        for (const auto& form : forms) {
            const auto linear = form_poly(form);
            const Q r = value(linear); need(r.get_den() == 1, "integer source form at own point"); const Z root = r.get_num();
            if (p.max_degree == 2) {
                auto f = add(linear, constant(Q(-root)));
                auto q = times(f, f, check);
                B basis;
                basis.kind = "square";
                basis.form = integral(f);
                basis.poly = integral(q);
                insert(std::move(basis), q, -1, q);
            }
            for (const Z& k : std::vector<Z>{Z(root - 1), root}) {
                auto atom = adjacent(form, k); insert(atom.second, atom.first);
                for (int tag : p.localizers) {
                    B basis = weighted(atom.second, tag); insert(basis, rational(basis.poly));
                }
            }
        }
        B one; one.kind = "constant"; one.poly = P{{M{}, Z(1)}}; insert(std::move(one), constant(1));
        if (p.localizers.empty()) return;
        struct Extra {
            B basis; RP projected; Q scale; Form form; Z root, distance, magnitude; int localizer;
            std::set<std::size_t> probes;
        };
        std::map<RP, Extra> extras;
        const auto no_probe = std::numeric_limits<std::size_t>::max();
        auto extra = [&](int tag, const Form& form, const Z& k, std::size_t probe) {
            discover(); auto atom = adjacent(form, k);
            auto basis = weighted(atom.second, tag); auto raw = rational(basis.poly); need(value(raw) == 0, "conditional source proposal on own zero face");
            auto projected = project(raw); if (projected.empty()) return;
            Q scale = 0; for (const auto& term : projected) scale = std::max(scale, absolute(term.second));
            auto normalized = add({}, projected, Q(1) / scale, check); if (keys.count(normalized)) return;
            auto found = extras.find(normalized);
            if (found == extras.end()) {
                Q r = value(form_poly(form)); need(r.get_den() == 1, "integer extra root reference");
                Z distance = std::min(absolute(Z(r.get_num() - k)), absolute(Z(r.get_num() - k - 1))), magnitude = 0;
                for (const auto& term : form) magnitude += absolute(term.second);
                Extra entry{std::move(basis), normalized, scale, form, k, distance, magnitude, tag, {}};
                found = extras.emplace(normalized, std::move(entry)).first;
            }
            if (probe != no_probe) found->second.probes.insert(probe);
        };
        for (int tag : p.localizers) {
            const auto localizer = rational(p.premises[tag].poly);
            if (value(localizer) != 0) continue;
            std::vector<std::size_t> positive_probes;
            for (std::size_t i = 0; i < p.bank.size(); ++i)
                if (at(localizer, p.bank[i], check) > 0) positive_probes.push_back(i);
            for (const auto& form : forms) {
                const auto linear = form_poly(form);
                const Q r = value(linear); need(r.get_den() == 1, "integer source extra root"); const Z root = r.get_num();
                for (const Z& k : std::vector<Z>{Z(root - 3), Z(root - 2), Z(root + 1), Z(root + 2)}) extra(tag, form, k, no_probe);
                for (auto i : positive_probes) {
                    const Q v = at(linear, p.bank[i], check); need(v.get_den() == 1, "integer source probe root");
                    for (const Z& k : std::vector<Z>{Z(v.get_num() - 1), v.get_num()}) extra(tag, form, k, i);
                }
            }
        }
        using Entry = std::pair<const RP, Extra>;
        std::vector<const Entry*> selected; for (const auto& entry : extras) selected.push_back(&entry);
        std::sort(selected.begin(), selected.end(), [&](const Entry* left, const Entry* right) {
            const auto& a = left->second; const auto& b = right->second;
            if (options.trajectory) {
                if (a.probes.empty() != b.probes.empty()) return !a.probes.empty();
                const auto ai = a.probes.empty() ? no_probe : *a.probes.begin(), bi = b.probes.empty() ? no_probe : *b.probes.begin();
                if (ai != bi) return ai < bi;
            }
            if (a.distance != b.distance) return a.distance < b.distance;
            if (a.form.size() != b.form.size()) return a.form.size() < b.form.size();
            if (a.magnitude != b.magnitude) return a.magnitude < b.magnitude;
            if (a.localizer != b.localizer) return a.localizer < b.localizer;
            if (a.form != b.form) return a.form < b.form;
            if (a.root != b.root) return a.root < b.root;
            return left->first < right->first;
        });
        if (selected.size() > 128) selected.resize(128);
        std::sort(selected.begin(), selected.end(), [](const Entry* a, const Entry* b) { return a->first < b->first; });
        for (const auto* entry : selected) {
            tick(check); need(items.size() < limit, "source Gram selected extra capacity"); const auto& a = entry->second;
            keys.emplace(entry->first, items.size()); items.push_back({a.basis, a.projected, {}, a.scale, no_gram});
        }
        stats.columns = items.size();
    }
};
RP derivative(const RP& polynomial, const std::string& variable, const Check& check) {
    RP result;
    for (const auto& term : polynomial) for (std::size_t i = 0; i < term.first.size(); ++i) if (term.first[i] == variable) {
        tick(check); auto monomial = term.first; monomial.erase(monomial.begin() + static_cast<std::ptrdiff_t>(i)); put(result, monomial, term.second);
    }
    return result;
}
std::pair<B, Q> plane_proposal(const RP& homogeneous, const Point& supplied, const Check& check) {
    auto normalized = primitive(homogeneous); auto q = rational(normalized.polynomial);
    std::set<std::string> names;
    for (const auto& term : q) { need(term.first.size() == 2, "homogeneous Gram quadratic"); names.insert(term.first.begin(), term.first.end()); }
    Point point; for (const auto& name : names) { auto found = supplied.find(name); point.emplace(name, found == supplied.end() ? Q(0) : found->second); }
    RP gap = q;
    for (const auto& name : names) gap = add(std::move(gap), RP{{M{name}, Q(1)}}, Q(-at(derivative(q, name, check), point, check)), check);
    gap = add(std::move(gap), constant(at(q, point, check)), 1, check);
    Z denominator = 1;
    for (const auto& term : gap) { tick(check); mpz_lcm(denominator.get_mpz_t(), denominator.get_mpz_t(), term.second.get_den_mpz_t()); gp::integer_guard(denominator); }
    B basis; basis.kind = "psd"; basis.quadratic = std::move(normalized.polynomial);
    basis.poly = integral(add({}, gap, Q(denominator), check));
    for (const auto& term : point) basis.point.emplace(term.first, term.second.get_str());
    return {std::move(basis), Q(normalized.scale / denominator)};
}
RP divide_sum(RP remainder, const Problem& problem, const Check& check) {
    const RP original = remainder; RP quotient;
    for (unsigned iteration = 0; ; ++iteration) {
        tick(check); std::size_t power = 0;
        for (const auto& term : remainder) power = std::max(power, static_cast<std::size_t>(std::count(term.first.begin(), term.first.end(), problem.eliminated)));
        if (!power) break;
        need(iteration < 3, "source equality division degree capacity"); RP term;
        for (const auto& entry : remainder) if (static_cast<std::size_t>(std::count(entry.first.begin(), entry.first.end(), problem.eliminated)) == power) {
            auto monomial = entry.first; monomial.erase(std::find(monomial.begin(), monomial.end(), problem.eliminated)); put(term, monomial, entry.second);
        }
        quotient = add(std::move(quotient), term, 1, check); remainder = add(std::move(remainder), times(problem.sum, term, check), -1, check);
    }
    need(remainder.empty() && times(problem.sum, quotient, check) == original && degree(quotient) <= 2, "exact source equality residue recovery");
    return quotient;
}
Proposal finish(Catalog& catalog, const std::vector<Q>& values) {
    const auto& p = catalog.p; const auto& check = catalog.check;
    need(values.size() == catalog.items.size(), "complete source Gram coefficient vector");
    RP expanded; std::vector<std::pair<Q, B>> terms; std::map<int, RP> groups;
    for (std::size_t i = 0; i < values.size(); ++i) {
        tick(check); need(values[i] >= 0, "nonnegative source Gram coefficient"); if (!values[i]) continue;
        const auto& item = catalog.items[i]; expanded = add(std::move(expanded), item.projected, values[i], check);
        const Q weight = values[i] / item.scale;
        if (item.gram == no_gram) terms.emplace_back(weight, item.basis);
        else groups[item.gram] = add(std::move(groups[item.gram]), item.quadratic, weight, check);
    }
    need(expanded == catalog.project(add(p.objective, constant(Q(-p.lower)))), "entire native quotient coefficient identity");
    for (const auto& group : groups) {
        tick(check); const int tag = group.first; const RP& q = group.second;
        if (degree(q) == 0) {
            auto value = q.find(M{}); need(tag >= 0 && value != q.end() && value->second > 0, "nonzero localizer constant Gram block");
            B basis; basis.kind = "inequality"; basis.premise = tag; basis.poly = p.premises[tag].poly;
            terms.emplace_back(value->second, std::move(basis)); continue;
        }
        RP wanted = q;
        const bool source_positive = tag < 0 || at(rational(p.premises[tag].poly), p.model, check) > 0;
        Point point = p.model;
        if (source_positive) need(at(q, p.model, check) == 0, "own-model zero Gram block");
        else {
            for (const auto& term : q) need(std::find(term.first.begin(), term.first.end(), p.eliminated) == term.first.end(), "free-coordinate raw Gram block");
            RP u = constant(-1), q1, q2;
            for (const auto& name : p.design) put(u, M{name}, Q(2) / p.N);
            for (const auto& term : q) { if (term.first.size() == 1) put(q1, term.first, term.second); if (term.first.size() == 2) put(q2, term.first, term.second); }
            auto zero = q.find(M{}); const Q c = zero == q.end() ? Q(0) : zero->second;
            wanted = add(add(std::move(q2), times(u, q1, check), 1, check), times(u, u, check), c, check);
            point.clear(); for (const auto& name : p.design) point.emplace(name, 0); point[p.eliminated] = Q(p.N) / 2;
        }
        RP homogeneous; for (const auto& term : wanted) if (term.first.size() == 2) put(homogeneous, term.first, term.second);
        auto atom = plane_proposal(homogeneous, point, check);
        need(add({}, rational(atom.first.poly), atom.second, check) == wanted, "whole regrouped Gram plane proposal identity");
        auto basis = catalog.weighted(std::move(atom.first), tag); terms.emplace_back(atom.second, std::move(basis));
    }
    RP total;
    for (const auto& term : terms) total = add(std::move(total), rational(term.second.poly), term.first, check);
    auto residue = add(add(p.objective, constant(Q(-p.lower))), total, -1, check);
    if (p.eliminated.empty()) {
        need(residue.empty(), "regrouped Gram terms match the source coefficient identity");
    } else {
        for (const auto& term : divide_sum(std::move(residue), p, check)) {
            B basis; basis.kind = "equality_multiple"; basis.equality = true; basis.premise = p.sum_index; basis.multiplier = term.first;
            basis.poly = gp::multiply(p.premises[p.sum_index].poly, P{{term.first, Z(1)}}, check, 3);
            terms.emplace_back(Q(term.second / p.sum_scale), std::move(basis));
        }
    }
    if (!p.alias.empty()) {
        B alias; alias.kind = "equality_multiple"; alias.equality = true; alias.premise = p.alias_index; alias.poly = p.premises[p.alias_index].poly;
        terms.emplace_back(p.alias_weight, std::move(alias));
    }
    struct Merged { Q amount, scale; B basis; };
    std::map<std::pair<bool, P>, std::size_t> ids; std::vector<Merged> merged;
    for (const auto& term : terms) {
        tick(check); if (!term.first || term.second.poly.empty()) continue; const bool equality = term.second.kind == "equality_multiple";
        need(equality || term.first > 0, "nonnegative reported Gram coefficient"); auto canonical = primitive(rational(term.second.poly), equality);
        auto key = std::make_pair(equality, canonical.polynomial); auto found = ids.find(key);
        if (found == ids.end()) { found = ids.emplace(std::move(key), merged.size()).first; merged.push_back({Q(0), canonical.scale, term.second}); }
        merged[found->second].amount += term.first * canonical.scale; qguard(merged[found->second].amount);
    }
    Proposal proposal; proposal.normalized_lower = p.lower; expanded.clear();
    for (const auto& term : merged) if (term.amount) {
        tick(check); const Q weight = term.amount / term.scale;
        need(term.basis.equality || weight > 0, "merged nonnegative reported Gram coefficient"); qguard(weight);
        proposal.terms.push_back(term.basis); proposal.weights.push_back(weight); expanded = add(std::move(expanded), rational(term.basis.poly), weight, check);
    }
    need(expanded == add(p.source_objective, constant(Q(-p.lower))), "exact reported original objective identity");
    catalog.stats.support = proposal.terms.size();
    proposal.available = proposal.terms.size() <= std::min<std::size_t>(256, catalog.options.max_support);
    proposal.reason = proposal.available ? "untrusted source Gram identity proposed" : "source Gram caller support capacity";
    return proposal;
}
struct Factor { Q weight; std::vector<Q> values; };
std::vector<Factor> decompose(Matrix residual, const Check& check) {
    const auto original = residual; const auto n = residual.size(); std::vector<Factor> factors;
    for (std::size_t k = 0; k < n; ++k) {
        tick(check); const Q diagonal = residual[k][k]; need(diagonal >= 0, "selected exact Gram PSD diagonal");
        if (!diagonal) { for (std::size_t j = k + 1; j < n; ++j) need(residual[k][j] == 0, "selected Gram zero row"); continue; }
        std::vector<Q> v(n, 0); v[k] = 1;
        for (std::size_t j = k + 1; j < n; ++j) { v[j] = residual[k][j] / diagonal; qguard(v[j], 65536); }
        factors.push_back({diagonal, v});
        for (std::size_t i = k + 1; i < n; ++i) for (std::size_t j = i; j < n; ++j) {
            tick(check); residual[i][j] -= diagonal * v[i] * v[j]; qguard(residual[i][j], 65536); residual[j][i] = residual[i][j];
        }
    }
    for (std::size_t i = 0; i < n; ++i) for (std::size_t j = 0; j < n; ++j) {
        tick(check); Q actual = 0; for (const auto& factor : factors) { actual += factor.weight * factor.values[i] * factor.values[j]; qguard(actual, 65536); }
        need(actual == original[i][j], "entire exact Gram factor reconstruction");
    }
    return factors;
}
// GMP's conversion truncates; choose the nearest adjacent binary64 value so
// numeric proposals follow rational-to-double nearest rounding. These doubles
// only choose integer square forms and are never proof coefficients.
double nearest_double(const Q& value) {
    const double x = value.get_d(); need(std::isfinite(x), "finite Gram factor proposal");
    if (Q(x) == value) return x;
    const double y = std::nextafter(x, value >= 0 ? std::numeric_limits<double>::infinity() : -std::numeric_limits<double>::infinity());
    need(std::isfinite(y), "finite adjacent Gram factor proposal");
    const Q a = absolute(Q(value - Q(x))), b = absolute(Q(Q(y) - value));
    if (a < b) return x; if (b < a) return y;
    std::uint64_t bits; static_assert(sizeof(bits) == sizeof(x), "binary64 proposal storage"); std::memcpy(&bits, &x, sizeof(bits));
    return bits % 2 == 0 ? x : y;
}
int round_even(double value) {
    need(std::isfinite(value) && std::abs(value) <= 65, "bounded rounded Gram proposal");
    const double lo = std::floor(value), fraction = value - lo; const int integer = static_cast<int>(lo);
    if (fraction < .5) return integer; if (fraction > .5) return integer + 1;
    return integer % 2 == 0 ? integer : integer + 1;
}
void adapt(Catalog& catalog, std::vector<Q>& values) {
    const auto& p = catalog.p; const auto& check = catalog.check; tick(check);
    std::map<int, RP> groups;
    for (std::size_t i = 0; i < values.size(); ++i) if (values[i] && catalog.items[i].gram != no_gram) {
        const auto& a = catalog.items[i]; groups[a.gram] = add(std::move(groups[a.gram]), a.quadratic, Q(values[i] / a.scale), check);
    }
    std::vector<RP> frame{constant(1)};
    for (const auto& name : p.free) frame.push_back(add(RP{{M{name}, Q(1)}}, constant(Q(-p.model.at(name)))));
    std::map<int, std::vector<RP>> directions;
    for (const auto& group : groups) {
        tick(check); const auto n = frame.size(); Matrix gram(n, std::vector<Q>(n, 0)); gram[0][0] = at(group.second, p.model, check);
        for (std::size_t i = 0; i < p.free.size(); ++i) {
            const auto first = derivative(group.second, p.free[i], check); gram[0][i + 1] = gram[i + 1][0] = at(first, p.model, check) / 2;
            for (std::size_t j = 0; j < p.free.size(); ++j) gram[i + 1][j + 1] = at(derivative(first, p.free[j], check), p.model, check) / 2;
        }
        const auto factors = decompose(std::move(gram), check); std::vector<std::vector<double>> floating; double maximum = 0; bool finite = true;
        try {
            for (const auto& factor : factors) {
                std::vector<double> row; const double scale = std::sqrt(nearest_double(factor.weight));
                for (const auto& q : factor.values) { const double value = scale * nearest_double(q); need(std::isfinite(value), "finite scaled Gram factor"); row.push_back(value); maximum = std::max(maximum, std::abs(value)); }
                floating.push_back(std::move(row));
            }
        } catch (const std::invalid_argument&) { finite = false; }
        if (!finite || !(maximum > 0) || !std::isfinite(maximum)) continue;
        for (const auto& row : floating) {
            RP form;
            for (std::size_t i = 0; i < row.size(); ++i) { const int coefficient = round_even(64 * row[i] / maximum); if (coefficient) form = add(std::move(form), frame[i], coefficient, check); }
            if (!form.empty()) directions[group.first].push_back(std::move(form));
        }
    }
    auto activate = [&](const std::map<int, std::vector<RP>>& forms) {
        std::size_t size = 0; for (const auto& group : forms) size = std::max(size, group.second.size());
        for (std::size_t i = 0; i < size && catalog.items.size() < catalog.limit; ++i) for (const auto& group : forms) {
            if (i >= group.second.size() || catalog.items.size() == catalog.limit) continue;
            const auto& f = group.second[i]; const auto q = times(f, f, check);
            B basis; basis.kind = "square"; basis.form = integral(f); basis.poly = integral(q); basis = catalog.weighted(std::move(basis), group.first);
            if (catalog.insert(basis, rational(basis.poly), group.first, q)) { values.push_back(0); ++catalog.stats.adaptive_columns; }
        }
    };
    activate(directions);
    std::map<int, std::vector<RP>> mixed;
    for (const auto& group : directions) for (std::size_t i = 0; i < group.second.size(); ++i)
        for (std::size_t j = i + 1; j < group.second.size(); ++j) for (int sign : {1, -1}) {
            tick(check); mixed[group.first].push_back(add(group.second[i], group.second[j], sign, check));
        }
    activate(mixed);
}
std::vector<Q> reweight(const Catalog& catalog, const std::vector<Q>& values, const Q& epsilon) {
    std::vector<Q> costs;
    for (std::size_t i = 0; i < catalog.items.size(); ++i) {
        if (catalog.items[i].gram != no_gram) { costs.emplace_back(0); continue; }
        unsigned k = 0; while (k < 16 && values[i] > epsilon * (1u << k)) ++k;
        costs.emplace_back(1, 1u << k);
    }
    return costs;
}
} // namespace

Proposal propose(const std::vector<certificate_terms::Premise>& premises,
                 const std::vector<std::string>& source_variables,
                 const certificate_terms::Polynomial& normalized_objective,
                 const mpz_class& normalized_best,
                 const OmtProofHandoffHints& hints, const Options& options,
                 const std::function<void()>& check) {
    tick(check); Proposal result;
    if (!coefficient::Session::available()) { result.reason = "optional native coefficient backend unavailable"; return result; }
    need(std::isfinite(options.coefficient_cpu_seconds) && options.coefficient_cpu_seconds > 0 && options.coefficient_cpu_seconds <= 120, "finite source Gram coefficient allowance");
    Problem problem(premises, source_variables, normalized_objective, normalized_best, hints, options, check);
    Catalog catalog(problem, options, check, result.statistics);
    const auto forms = source_forms(problem, result.statistics, check); catalog.build(forms);
    std::vector<M> rows; for (unsigned d = 0; d <= problem.max_degree; ++d) monomials(rows, problem.free, {}, 0, d);
    std::sort(rows.begin(), rows.end()); need(rows.size() <= 4096, "complete coefficient row capacity");
    std::map<M, std::size_t> ids; for (std::size_t r = 0; r < rows.size(); ++r) ids.emplace(rows[r], r);
    const auto target = catalog.project(add(problem.objective, constant(Q(-problem.lower))));
    std::vector<Q> rhs; for (const auto& monomial : rows) { auto value = target.find(monomial); rhs.push_back(value == target.end() ? Q(0) : value->second); }
    coefficient::Session session(std::move(rhs), options.reuse, check);
    auto append = [&] {
        std::vector<coefficient::Column> columns;
        for (std::size_t c = session.columns(); c < catalog.items.size(); ++c) {
            tick(check); coefficient::Column column;
            for (const auto& term : catalog.items[c].projected) { auto r = ids.find(term.first); need(r != ids.end(), "source column in fixed full coefficient rows"); column.emplace_back(r->second, term.second); }
            std::sort(column.begin(), column.end(), [](const auto& a, const auto& b) { return a.first < b.first; }); columns.push_back(std::move(column));
        }
        session.append(std::move(columns), check);
    };
    append(); std::vector<Q> costs, values; Q epsilon = 0;
    for (const auto& item : catalog.items) costs.emplace_back(item.gram == no_gram ? 1 : 0);
    for (unsigned round = 0; round < 4; ++round) {
        tick(check); result.statistics.rounds = round + 1;
        if (round == 2) { adapt(catalog, values); append(); costs = reweight(catalog, values, epsilon); }
        ++result.statistics.LP_calls;
        auto solved = session.solve(costs, options.coefficient_cpu_seconds, false, check,
                                    options.diagnose_separation);
        if (solved.state_reused) ++result.statistics.LP_reuses;
        if (!solved.primal_verified) {
            result.coefficient_unknown = solved.separator.empty();
            if (result.coefficient_unknown) {
                result.reason = "source coefficient LP has no verified primal";
            } else {
                ++result.statistics.checked_separators;
                result.reason = "source coefficient cone has an exact separator";
            }
            break;
        }
        values = std::move(solved.values);
        std::size_t other = 0; std::set<int> groups;
        for (std::size_t i = 0; i < values.size(); ++i) if (values[i]) { if (catalog.items[i].gram == no_gram) ++other; else groups.insert(catalog.items[i].gram); }
        const auto alias_term = problem.alias.empty() ? 0 : 1;
        if (other + groups.size() + alias_term <= std::min<std::size_t>(256, options.max_support)) {
            auto candidate = finish(catalog, values);
            if (candidate.available) { tick(check); candidate.statistics = result.statistics; return candidate; }
        }
        if (!round) {
            std::vector<Q> positive;
            for (std::size_t i = 0; i < values.size(); ++i) if (values[i] > 0 && catalog.items[i].gram == no_gram) positive.push_back(values[i]);
            need(!positive.empty(), "non-Gram sparsity reference available"); std::sort(positive.begin(), positive.end());
            const auto n = positive.size(); epsilon = (n % 2 ? positive[n / 2] : Q((positive[n / 2 - 1] + positive[n / 2]) / 2)) / 8;
        }
        costs = reweight(catalog, values, epsilon);
    }
    tick(check); if (result.reason.empty()) result.reason = "four source Gram rounds without a short identity"; return result;
}
} } // namespace nia::source_gram
