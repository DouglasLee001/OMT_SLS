#include "nia_omt_bound_relaxation.h"
#include "nia_omt_bound_polynomial.h"
#include "nia_omt_bound_quadratic.h"
#include <atomic>
#include <numeric>

namespace nia {
namespace gp = guarded_product_detail;
namespace qd = bound_quadratic_detail;
namespace {
using Polynomial = gp::Polynomial;
using Monomial = gp::Monomial;
uint64_t saturated_add(uint64_t a, uint64_t b) {
    return b > UINT64_MAX - a ? UINT64_MAX : a + b;
}
std::string polynomial_key(const Polynomial& p) {
    std::ostringstream out;
    for (const auto& term : p) {
        out << term.second.get_str() << ':' << term.first.size() << ':';
        for (const auto& name : term.first) out << name.size() << ':' << name;
        out << ';';
    }
    return out.str();
}
void json_polynomial(std::ostream& out, const Polynomial& p) {
    out << '['; bool first = true;
    for (const auto& term : p) {
        if (!first) out << ',';
        first = false;
        out << "{\"coefficient\":" << gp::quoted(term.second.get_str()) << ",\"variables\":[";
        for (size_t i = 0; i < term.first.size(); ++i) {
            if (i) out << ',';
            out << gp::quoted(term.first[i]);
        }
        out << "]}";
    }
    out << ']';
}
}

struct OmtBoundRelaxation::Impl {
    z3::context& context;
    z3::expr_vector hard;
    z3::expr objective;
    bool minimize;
    OmtBoundRelaxationOptions options;
    gp::Budget budget{std::numeric_limits<double>::infinity()};
    Checkpoint external;
    std::unique_ptr<gp::Source> source;
    std::vector<z3::expr> source_booleans;
    std::unique_ptr<z3::solver> solver;
    std::string own_best, prefix, source_unsupported;
    Polynomial own_bound;
    gp::Closure closure;
    std::vector<z3::expr> atoms;
    std::map<Monomial, z3::expr> symbols;
    std::vector<std::unique_ptr<z3::expr>> expressions;
    std::vector<bool> installed;
    std::vector<size_t> ranked;
    std::vector<Polynomial> integer_forms;
    struct IntegerRule { Polynomial form, consequence; mpz_class k; };
    std::vector<IntegerRule> integer_rules;
    std::set<std::string> integer_keys;
    std::vector<qd::PsdQuadratic> quadratics;
    std::vector<bool> quadratic_aggregate;
    std::vector<z3::expr> quadratic_symbols;
    struct PsdRule { size_t quadratic; qd::SupportPlane plane; };
    std::vector<PsdRule> psd_rules;
    std::set<std::string> psd_rule_keys, psd_point_inputs;
    std::vector<SupportPoint> point_bank;
    std::set<std::string> point_bank_keys;
    size_t point_bank_bytes = 0;
    Checkpoint progress;
    struct RegionRule {
        z3::expr expression;
        Polynomial consequence;
        std::string kind, left_atom, right_atom, variable;
        bool left_positive = true, right_positive = true;
    };
    std::vector<RegionRule> region_rules;
    std::set<std::string> region_rule_keys;
    bool source_ready = false, bound_ready = false;
    uint64_t source_preparations = 0, source_hits = 0;
    uint64_t bound_preparations = 0, bound_hits = 0;
    size_t installed_count = 0;
    std::string active_step_key;
    unsigned waiting_steps = 0;
    uint64_t consequence_version = 0, waiting_version = 0;

    Impl(z3::context& c, const z3::expr_vector& input, const z3::expr& obj,
         bool min, const OmtBoundRelaxationOptions& opt)
        : context(c), hard(c), objective(obj), minimize(min), options(opt) {
        if (&input.ctx() != &c || &obj.ctx() != &c || !obj.is_int())
            throw std::invalid_argument("bound relaxation requires one context and an integer objective");
        for (unsigned i = 0; i < input.size(); ++i) {
            if (!input[i].is_bool()) throw std::invalid_argument("bound relaxation hard formula must be Boolean");
            hard.push_back(input[i]); // Preserve roots rather than aliasing a mutable vector.
        }
        if (!std::isfinite(options.check_seconds) || options.check_seconds <= 0 ||
            !options.batch_cuts || !options.max_rounds)
            throw std::invalid_argument("invalid bound relaxation step limits");
    }
    void tick() const { budget.check(); if (external) external(); }
    gp::Check check() { return [this] { tick(); }; }
    z3::expr zero() const { return options.integer_coordinates ? context.int_val(0) : context.real_val(0); }
    z3::expr numeral(const std::string& value) const {
        return options.integer_coordinates ? context.int_val(value.c_str()) : context.real_val(value.c_str());
    }
    bool objective_quadratic_basis() const {
        return options.aggregate_psd && std::any_of(quadratic_aggregate.begin(), quadratic_aggregate.end(), [](bool value) { return value; });
    }
    z3::expr symbol(const Monomial& monomial) {
        auto at = symbols.find(monomial);
        if (at != symbols.end()) return at->second;
        gp::require(symbols.size() < gp::max_monomials, "bound relaxation monomial cap");
        auto name = prefix + std::to_string(symbols.size());
        auto value = options.integer_coordinates ? context.int_const(name.c_str()) : context.real_const(name.c_str());
        symbols.emplace(monomial, value);
        return value;
    }
    z3::expr lift(const Polynomial& poly) {
        z3::expr_vector terms(context);
        // A complete objective quadratic is itself an integer-valued lifting
        // coordinate. Keeping its support planes in that same coordinate avoids
        // artificial integer searches over every unrelated product coordinate.
        if (options.aggregate_psd) for (size_t i = 0; i < quadratics.size(); ++i) {
            if (!quadratic_aggregate[i] || i >= quadratic_symbols.size()) continue;
            const auto& q = quadratics[i].polynomial;
            auto first = poly.find(q.begin()->first); if (first == poly.end()) continue;
            mpq_class ratio(first->second, q.begin()->second); ratio.canonicalize();
            if (ratio == 0 || (options.integer_coordinates && ratio.get_den() != 1)) continue;
            size_t count = 0; bool matches = true;
            for (const auto& term : poly) if (term.first.size() >= 2) {
                ++count; auto at = q.find(term.first);
                if (at == q.end() || mpq_class(at->second) * ratio != term.second) { matches = false; break; }
            }
            if (!matches || count != q.size()) continue;
            terms.push_back(numeral(ratio.get_str()) * quadratic_symbols[i]);
            for (const auto& term : poly) if (term.first.size() < 2) {
                tick(); auto coefficient = numeral(term.second.get_str());
                terms.push_back(term.first.empty() ? coefficient : coefficient * symbol(term.first));
            }
            return z3::sum(terms);
        }
        for (const auto& term : poly) {
            tick(); auto coefficient = numeral(term.second.get_str());
            terms.push_back(term.first.empty() ? coefficient : coefficient * symbol(term.first));
        }
        return terms.empty() ? zero() : z3::sum(terms);
    }
    Polynomial parse_polynomial(const z3::expr& e, std::unordered_map<unsigned, Polynomial>& memo,
                                unsigned depth = 0) {
        tick(); gp::require(depth <= 256 && e.is_int(), "unsupported region polynomial");
        auto original = source->polynomials.find(e.id());
        if (original != source->polynomials.end()) return original->second;
        auto previous = memo.find(e.id()); if (previous != memo.end()) return previous->second;
        gp::require(e.is_app(), "region bound variable unsupported");
        Polynomial p; const auto kind = e.decl().decl_kind();
        if (e.is_numeral()) p = gp::constant(gp::decimal(Z3_get_numeral_string(context, e), check()));
        else if (kind == Z3_OP_UNINTERPRETED && e.num_args() == 0) {
            const auto name = e.decl().name().str(); auto at = source->variables.find(name);
            gp::require(at != source->variables.end() && z3::eq(at->second, e), "region uses an unknown variable");
            p[Monomial{name}] = 1;
        } else if (kind == Z3_OP_MUL && e.num_args()) {
            p = gp::constant(1);
            for (unsigned i = 0; i < e.num_args(); ++i)
                p = gp::multiply(p, parse_polynomial(e.arg(i), memo, depth + 1), check(), 2);
        } else if ((kind == Z3_OP_ADD || kind == Z3_OP_SUB || kind == Z3_OP_UMINUS) && e.num_args()) {
            p = parse_polynomial(e.arg(0), memo, depth + 1);
            if (e.num_args() == 1 && (kind == Z3_OP_SUB || kind == Z3_OP_UMINUS)) p = gp::scale(p, -1, check());
            for (unsigned i = 1; i < e.num_args(); ++i)
                p = gp::add(std::move(p), parse_polynomial(e.arg(i), memo, depth + 1), kind == Z3_OP_SUB ? -1 : 1, check());
        } else throw gp::Unsupported("unsupported region arithmetic operator");
        memo.emplace(e.id(), p); return p;
    }
    z3::expr lift_formula(const z3::expr& e, std::unordered_map<unsigned, z3::expr>& memo,
                           std::unordered_map<unsigned, Polynomial>& polynomials, unsigned depth = 0) {
        tick(); gp::require(depth <= 256 && e.is_bool() && e.is_app(), "unsupported region formula");
        auto at = memo.find(e.id()); if (at != memo.end()) return at->second;
        auto original = source->atom_ids.find(e.id());
        if (original != source->atom_ids.end()) return atoms.at(original->second);
        const auto kind = e.decl().decl_kind();
        z3::expr result(context);
        if (e.is_true() || e.is_false()) result = e;
        else if (kind == Z3_OP_UNINTERPRETED && e.num_args() == 0) result = e;
        else if (gp::comparison(kind) && e.num_args() == 2 && e.arg(0).is_int() && e.arg(1).is_int()) {
            auto p = gp::add(parse_polynomial(e.arg(0), polynomials), parse_polynomial(e.arg(1), polynomials), -1, check());
            result = kind == Z3_OP_EQ ? lift(p) == zero()
                                     : lift(gp::normalized(kind, p, true, check())) >= zero();
        } else if (kind == Z3_OP_NOT && e.num_args() == 1)
            result = !lift_formula(e.arg(0), memo, polynomials, depth + 1);
        else if (kind == Z3_OP_AND || kind == Z3_OP_OR) {
            z3::expr_vector children(context);
            for (unsigned i = 0; i < e.num_args(); ++i)
                children.push_back(lift_formula(e.arg(i), memo, polynomials, depth + 1));
            result = kind == Z3_OP_AND ? z3::mk_and(children) : z3::mk_or(children);
        } else throw gp::Unsupported("unsupported region Boolean operator");
        memo.emplace(e.id(), result); return result;
    }
    uint64_t score(const Polynomial& p, const OmtProofHandoffHints& hints) const {
        uint64_t value = 0; std::set<std::string> seen;
        for (const auto& term : p) for (const auto& name : term.first)
            if (seen.insert(name).second) {
                auto at = hints.variable_pressure.find(name);
                if (at != hints.variable_pressure.end()) value = saturated_add(value, at->second);
            }
        return value;
    }
    void prepare_quadratics() {
        if (!options.psd_cuts) return;
        std::set<std::string> seen; std::map<std::string,size_t> prepared;
        auto consider = [&](const Polynomial& polynomial, bool aggregate) {
            for (int sign : {1, -1}) {
                tick(); if (quadratics.size() >= 32) return;
                auto q = qd::primitive_quadratic(polynomial, sign);
                if (q.empty()) continue;
                auto key = polynomial_key(q);
                auto previous = prepared.find(key);
                if (previous != prepared.end()) { quadratic_aggregate[previous->second] = quadratic_aggregate[previous->second] || aggregate; continue; }
                if (!seen.insert(key).second) continue;
                qd::PsdQuadratic verified;
                if (qd::exact_psd(q, verified, check())) {
                    prepared.emplace(key,quadratics.size());quadratics.push_back(std::move(verified));quadratic_aggregate.push_back(aggregate);
                }
            }
        };
        const auto& objective_poly=source->polynomials.at(objective.id());
        consider(objective_poly, true);
        // For cost=q(x), the quadratic part of either orientation of the
        // original equality supplies q. Its support inequality is globally
        // valid itself; the original cost definition keeps its Boolean guard.
        for (const auto& atom : source->atoms) {
            tick(); if (quadratics.size() >= 32) break;
            if (atom.relation == Z3_OP_EQ) {
                bool defining=false;
                for(const auto& term:objective_poly) if(term.first.size()==1 && atom.difference.count(term.first)) defining=true;
                consider(atom.difference, defining);
            }
        }
    }
    static std::string point_key(const SupportPoint& values) {
        std::ostringstream out;
        for (const auto& item : values) out << item.first.size() << ':' << item.first << item.second.size() << ':' << item.second;
        return out.str();
    }
    SupportPoint normalize_point(const SupportPoint& input, bool filter) const {
        SupportPoint point; std::set<std::string> used;
        if (filter) for (const auto& q : quadratics) used.insert(q.variables.begin(), q.variables.end());
        if (input.size() > 8192) throw qd::Unsupported{};
        size_t bytes = 0;
        for (const auto& entry : input) {
            if (filter && !used.count(entry.first)) continue;
            if (entry.first.size() > 4096 || point.size() >= 1024) throw qd::Unsupported{};
            auto value = qd::rational(entry.second).get_str();
            bytes += entry.first.size() + value.size();
            if (bytes > 2 * 1024 * 1024) throw qd::Unsupported{};
            point.emplace(entry.first, std::move(value));
        }
        return point;
    }
    void remember_point(const SupportPoint& input) {
        if (point_bank.size() >= 64) return;
        SupportPoint point;
        try { point = normalize_point(input, !quadratics.empty()); }
        catch (const qd::Unsupported&) { return; }
        const auto key = point_key(point);
        if (point_bank_keys.count(key) || key.size() > 2 * 1024 * 1024 - point_bank_bytes) return;
        point_bank_bytes += key.size(); point_bank_keys.insert(key); point_bank.push_back(std::move(point));
    }
    bool support_point(const SupportPoint& input, const z3::model* model = nullptr) {
        if (!options.psd_cuts || quadratics.empty() || psd_rules.size() >= 2048) return false;
        SupportPoint values;
        try { values = normalize_point(input, true); }
        catch (const qd::Unsupported&) { return false; }
        auto input_key = point_key(values);
        if (!model && !psd_point_inputs.insert(input_key).second) return false;
        bool added = false;
        for (size_t at = 0; at < quadratics.size(); ++at) {
            tick(); if (psd_rules.size() >= 2048) break;
            const auto& q = quadratics[at]; std::vector<mpq_class> point;
            for (const auto& name : q.variables) {
                auto entry = values.find(name);
                point.push_back(entry == values.end() ? mpq_class(0) : qd::rational(entry->second));
            }
            for(unsigned side=0;side<(options.integer_psd_cuts?2u:1u);++side) {
                try {
                    auto plane = options.integer_psd_cuts ? qd::integer_support_plane(q, point, side != 0, check())
                                                         : qd::support_plane(q, point, check());
                    auto key = polynomial_key(plane.consequence);
                    if (psd_rule_keys.count(key)) continue;
                    auto expression = lift(plane.consequence) >= zero();
                    if (model && !model->eval(expression, true).is_false()) continue;
                    solver->add(expression); psd_rule_keys.insert(std::move(key)); ++consequence_version;
                    psd_rules.push_back({at, std::move(plane)}); added = true;
                } catch (const qd::Unsupported&) {}
                  catch (const gp::Unsupported&) {}
            }
        }
        if (added) remember_point(values);
        return added;
    }
    void seed_support_points(const OmtProofHandoffHints& hints) {
        if (!options.psd_cuts || quadratics.empty()) return;
        support_point({}); // PSD nonnegativity is the zero support plane.
        auto previous = point_bank;
        for (const auto& point : previous) { tick(); support_point(point); }
        if (!hints.variable_values.empty()) support_point(hints.variable_values);
        for (const auto& point : hints.support_points) { tick(); support_point(point); }
    }
    z3::expr_vector boolean_arithmetic_source() {
        // The shared polynomial parser intentionally handles an Int-only
        // fragment. For free Bool constants, give it only the original
        // arithmetic atoms; the actual solver still receives the complete
        // original Boolean skeleton through lift_formula(). No atom collected
        // here becomes an unconditional premise of a mathematical cut.
        z3::expr_vector arithmetic(context);
        std::vector<z3::expr> pending;
        for (unsigned i = 0; i < hard.size(); ++i) pending.push_back(hard[i]);
        std::unordered_set<unsigned> seen;
        source_booleans.clear();
        while (!pending.empty()) {
            tick(); auto expression = pending.back(); pending.pop_back();
            if (!seen.insert(expression.id()).second) continue;
            gp::require(seen.size() <= gp::max_nodes && expression.is_bool() && expression.is_app(),
                        "unsupported original Boolean source");
            const auto kind = expression.decl().decl_kind();
            if (expression.is_true() || expression.is_false()) continue;
            if (kind == Z3_OP_UNINTERPRETED && expression.num_args() == 0) {
                source_booleans.push_back(expression); continue;
            }
            if (gp::comparison(kind) && expression.num_args() == 2 &&
                expression.arg(0).is_int() && expression.arg(1).is_int()) {
                arithmetic.push_back(expression); continue;
            }
            gp::require(kind == Z3_OP_AND || kind == Z3_OP_OR ||
                        (kind == Z3_OP_NOT && expression.num_args() == 1),
                        "unsupported original Boolean source operator");
            for (unsigned i = 0; i < expression.num_args(); ++i) pending.push_back(expression.arg(i));
        }
        return arithmetic;
    }
    void prepare_source(const OmtProofHandoffHints& hints) {
        if (!source_unsupported.empty()) { ++source_hits; throw gp::Unsupported(source_unsupported.c_str()); }
        if (source_ready) { ++source_hits; return; }
        ++source_preparations;
        auto parsed = std::make_unique<gp::Source>(budget);
        try {
            try { parsed->parse(hard, objective); }
            catch (const gp::Unsupported& error) {
                if (std::string(error.what()) != "unsupported original source operator/sort") throw;
                auto arithmetic = boolean_arithmetic_source();
                if (source_booleans.empty()) throw;
                parsed = std::make_unique<gp::Source>(budget);
                parsed->parse(arithmetic, objective);
            }
        }
        catch (const gp::Unsupported& error) {
            // The original roots are immutable for this session. Remember only
            // a syntactic source-fragment rejection, never timeout/unknown or a
            // region-dependent failure. Thousands of tree nodes may share it.
            source_unsupported = error.what(); throw;
        }
        tick();
        source = std::move(parsed);
        static std::atomic<uint64_t> counter{0};
        do { prefix = "nia_bound_relaxation_" + std::to_string(++counter) + "_"; }
        while (std::any_of(source->variables.begin(), source->variables.end(), [&](const auto& variable) {
            return variable.first.find(prefix) != std::string::npos;
        }) || std::any_of(source_booleans.begin(), source_booleans.end(), [&](const auto& variable) {
            return variable.decl().name().str().find(prefix) != std::string::npos;
        }));
        if (options.integer_cuts && options.max_integer_forms) {
            std::vector<Polynomial> forms;
            std::set<std::string> unique;
            // Prefer affine forms whose squares are already represented; source
            // AST subexpressions preserve useful coupled forms such as x+y.
            for (const auto& node : source->order) {
                tick(); if (!node.is_int()) continue;
                const auto& p = source->polynomials.at(node.id());
                if (p.empty() || gp::degree(p) != 1 || p.size() > 8 || forms.size() >= 4096) continue;
                auto key = polynomial_key(p); if (unique.insert(key).second) forms.push_back(p);
            }
            std::stable_sort(forms.begin(), forms.end(), [&](const auto& a, const auto& b) {
                const auto sa = score(a, hints), sb = score(b, hints);
                if (sa != sb) return sa > sb;
                return a.size() < b.size();
            });
            forms.resize(std::min<size_t>(forms.size(), options.max_integer_forms));
            integer_forms = std::move(forms);
        }
        prepare_quadratics();
        source_ready = true;
    }
    z3::expr cut_expression(size_t index) {
        if (expressions[index]) return *expressions[index];
        const auto& cut = closure.cuts[index];
        auto polynomial = lift(cut.product);
        z3::expr value(context);
        if (cut.equality) value = z3::implies(atoms.at(cut.atom), polynomial == zero());
        else {
            auto guard = [&](const gp::Fact& fact) {
                auto atom = fact.atom == source->atoms.size() ? lift(own_bound) >= zero() : atoms.at(fact.atom);
                return fact.positive ? atom : !atom;
            };
            value = z3::implies(guard(closure.facts.at(cut.left)) && guard(closure.facts.at(cut.right)),
                                polynomial >= zero());
        }
        expressions[index] = std::make_unique<z3::expr>(value); return value;
    }
    z3::expr fact_guard(const gp::Fact& fact) {
        auto atom = fact.atom == source->atoms.size() ? lift(own_bound) >= zero() : atoms.at(fact.atom);
        return fact.positive ? atom : !atom;
    }
    bool covered(const Polynomial& poly) const {
        for (const auto& term : poly) if (!term.first.empty() && !symbols.count(term.first)) return false;
        return true;
    }
    void install_region_rule(RegionRule rule) {
        tick(); if (region_rules.size() >= 4096) return;
        auto key = rule.expression.to_string();
        if (!region_rule_keys.insert(key).second) return;
        solver->add(rule.expression); region_rules.push_back(std::move(rule)); ++consequence_version;
    }
    // Region atoms select additional instances of the same algebraic rules.
    // Their antecedents remain in every consequence, so a rule installed while
    // one node is open remains globally valid when that node is popped.
    void extend_region(const z3::expr_vector* region) {
        if (!region || region_rules.size() >= 4096) return;
        std::vector<z3::expr> pending;
        for (unsigned i = 0; i < region->size(); ++i) pending.push_back((*region)[i]);
        std::unordered_set<unsigned> seen;
        std::unordered_map<unsigned, z3::expr> booleans;
        std::unordered_map<unsigned, Polynomial> polynomials;
        std::vector<Monomial> fact_leadings;
        for (const auto& fact : closure.facts) {
            tick(); fact_leadings.push_back(fact.poly.empty() ? Monomial{} : gp::leading_monomial(fact.poly, check()));
        }
        const auto before = region_rules.size(); size_t visits = 0;
        while (!pending.empty() && region_rules.size() - before < 256 && visits < gp::max_pairs) {
            tick(); auto atom = pending.back(); pending.pop_back();
            if (!seen.insert(atom.id()).second || !atom.is_app()) continue;
            const auto kind = atom.decl().decl_kind();
            if (kind == Z3_OP_AND || kind == Z3_OP_OR || kind == Z3_OP_NOT) {
                for (unsigned i = 0; i < atom.num_args(); ++i) pending.push_back(atom.arg(i));
                continue;
            }
            if (!gp::comparison(kind) || atom.num_args() != 2 ||
                !atom.arg(0).is_int() || !atom.arg(1).is_int() || source->atom_ids.count(atom.id())) continue;
            auto difference = gp::add(parse_polynomial(atom.arg(0), polynomials), parse_polynomial(atom.arg(1), polynomials), -1, check());
            if (kind != Z3_OP_EQ && gp::normalized(kind, difference, true, check()) == own_bound) continue;
            auto guard = lift_formula(atom, booleans, polynomials);
            if (kind == Z3_OP_EQ) {
                std::set<std::string> multipliers;
                for (const auto& term : difference) if (term.first.size() == 1)
                    for (const auto& monomial : symbols) {
                        tick(); if (monomial.first.size() != 2) continue;
                        if (monomial.first[0] == term.first[0]) multipliers.insert(monomial.first[1]);
                        if (monomial.first[1] == term.first[0]) multipliers.insert(monomial.first[0]);
                    }
                for (const auto& variable : multipliers) {
                    tick(); auto product = gp::multiply(difference, Polynomial{{Monomial{variable}, 1}}, check(), 3);
                    if (!covered(product)) continue;
                    auto consequence = z3::implies(guard, lift(product) == zero());
                    install_region_rule({consequence, std::move(product), "region_equality_times_variable",
                                         atom.to_string(), {}, variable, true, true});
                    if (region_rules.size() - before >= 256) break;
                }
                continue;
            }
            for (bool positive : {true, false}) {
                auto left = gp::normalized(kind, difference, positive, check());
                if (left.empty()) continue;
                const auto leading = gp::leading_monomial(left, check());
                for (size_t i = 0; i < closure.facts.size(); ++i) {
                    tick(); if (++visits >= gp::max_pairs || region_rules.size() - before >= 256) break;
                    const auto& right = closure.facts[i];
                    if (right.poly.empty() || gp::degree(left) + gp::degree(right.poly) > 3) continue;
                    auto joined = leading; joined.insert(joined.end(), fact_leadings[i].begin(), fact_leadings[i].end());
                    std::sort(joined.begin(), joined.end());
                    if (!joined.empty() && !symbols.count(joined)) continue;
                    auto product = gp::multiply(left, right.poly, check(), 3);
                    if (!covered(product) || product.empty()) continue;
                    auto antecedent = (positive ? guard : !guard) && fact_guard(right);
                    auto consequence = z3::implies(antecedent, lift(product) >= zero());
                    install_region_rule({consequence, std::move(product), "region_nonnegative_product", atom.to_string(),
                        right.atom == source->atoms.size() ? "@bound" : source->atoms.at(right.atom).text,
                        {}, positive, right.positive});
                }
            }
        }
    }
    void add_cut(size_t index) {
        if (installed[index]) return;
        solver->add(cut_expression(index)); installed[index] = true; ++installed_count; ++consequence_version;
    }
    bool integer_rule(const Polynomial& form, const mpz_class& k, const z3::model* model = nullptr) {
        tick(); if (integer_rules.size() >= 2048) return false;
        auto key = polynomial_key(form) + "@" + k.get_str();
        if (integer_keys.count(key)) return false;
        try {
            // For an integer t, (t-k)(t-k-1) is globally nonnegative. GMP
            // expansion, rather than a sampled value/domain, defines the cut.
            auto left = gp::add(form, gp::constant(-k), 1, check());
            auto right = gp::add(form, gp::constant(mpz_class(-k - 1)), 1, check());
            auto poly = gp::multiply(left, right, check(), 2);
            auto expression = lift(poly) >= zero();
            if (model && !model->eval(expression, true).is_false()) return false;
            integer_rules.push_back({form, std::move(poly), k});
            integer_keys.insert(std::move(key)); solver->add(expression); ++consequence_version; return true;
        } catch (const gp::Unsupported&) { return false; }
    }
    void prepare_bound(const std::string& best, const OmtProofHandoffHints& hints) {
        if (bound_ready && own_best == best) { ++bound_hits; return; }
        bound_ready = false; solver.reset(); symbols.clear(); atoms.clear();
        quadratic_symbols.clear();
        expressions.clear(); installed.clear(); ranked.clear(); installed_count = 0;
        region_rules.clear(); region_rule_keys.clear();
        own_best = best;
        own_bound = gp::bound(source->polynomials.at(objective.id()), minimize, gp::decimal(best, check()), check());
        ++bound_preparations;
        closure = gp::select(*source, own_bound, budget); tick();
        solver = std::make_unique<z3::solver>(context, options.integer_coordinates ? "QF_LIA" : "QF_LRA");
        for(size_t i=0;i<quadratics.size();++i) {
            auto name=prefix+"quadratic_"+std::to_string(i);
            quadratic_symbols.push_back(options.integer_coordinates?context.int_const(name.c_str()):context.real_const(name.c_str()));
        }
        for (const auto& monomial : closure.inventory) { tick(); symbol(monomial); }
        for (const auto& atom : source->atoms) {
            tick(); atoms.push_back(atom.relation == Z3_OP_EQ ? lift(atom.difference) == zero()
                : lift(gp::normalized(atom.relation, atom.difference, true, check())) >= zero());
        }
        std::unordered_map<unsigned, z3::expr> booleans;
        std::unordered_map<unsigned, Polynomial> polynomials;
        for (unsigned i = 0; i < hard.size(); ++i) solver->add(lift_formula(hard[i], booleans, polynomials));
        solver->add(lift(own_bound) >= zero());
        for (const auto& rule : integer_rules) { tick(); solver->add(lift(rule.consequence) >= zero()); }
        for (const auto& rule : psd_rules) { tick(); solver->add(lift(rule.plane.consequence) >= zero()); }
        expressions.resize(closure.cuts.size()); installed.assign(closure.cuts.size(), false);
        ranked.resize(closure.cuts.size()); std::iota(ranked.begin(), ranked.end(), 0);
        std::vector<uint64_t> priorities(closure.cuts.size());
        for (size_t i = 0; i < priorities.size(); ++i) { tick(); priorities[i] = score(closure.cuts[i].product, hints); }
        std::stable_sort(ranked.begin(), ranked.end(), [&](size_t a, size_t b) {
            const auto sa = priorities[a], sb = priorities[b];
            if (sa != sb) return sa > sb;
            return closure.cuts[a].product.size() < closure.cuts[b].product.size();
        });
        const size_t seed = objective_quadratic_basis() ? 0 : options.seed_cuts;
        for (size_t i = 0; i < std::min<size_t>(seed, ranked.size()); ++i) { tick(); add_cut(ranked[i]); }
        if (options.integer_cuts) for (const auto& form : integer_forms) integer_rule(form, 0);
        seed_support_points(hints);
        bound_ready = true;
    }
    bool number(const z3::model& model, const z3::expr& expression, mpq_class& value) {
        tick(); auto evaluated = model.eval(expression, true);
        if (!evaluated.is_numeral()) return false;
        try { value = mpq_class(Z3_get_numeral_string(context, evaluated)); value.canonicalize(); }
        catch (const std::exception&) { return false; }
        return mpz_sizeinbase(value.get_num_mpz_t(), 2) <= gp::max_bits &&
               mpz_sizeinbase(value.get_den_mpz_t(), 2) <= gp::max_bits;
    }
    bool original_candidate(const z3::model& relaxation, const z3::expr_vector* region,
                             OmtBoundRelaxationResult& result) {
        z3::model candidate(context); SupportPoint values;
        for (const auto& variable : source->variables) {
            tick(); auto at = symbols.find(Monomial{variable.first}); mpq_class value;
            if (at == symbols.end() || !number(relaxation, at->second, value) || value.get_den() != 1) return false;
            auto declaration = variable.second.decl(); auto numeral = context.int_val(value.get_num().get_str().c_str());
            candidate.add_const_interp(declaration, numeral); values.emplace(variable.first, value.get_num().get_str());
        }
        std::vector<z3::expr> pending(source_booleans);
        if (region) for (unsigned i = 0; i < region->size(); ++i) pending.push_back((*region)[i]);
        std::unordered_set<unsigned> seen;
        while (!pending.empty()) {
            tick(); auto expression = pending.back(); pending.pop_back();
            if (!seen.insert(expression.id()).second || !expression.is_app()) continue;
            if (expression.is_bool() && expression.is_const() &&
                expression.decl().decl_kind() == Z3_OP_UNINTERPRETED) {
                auto value = relaxation.eval(expression, true);
                if (!value.is_true() && !value.is_false()) return false;
                auto declaration = expression.decl(); candidate.add_const_interp(declaration, value);
            }
            for (unsigned i = 0; i < expression.num_args(); ++i) pending.push_back(expression.arg(i));
        }
        for (unsigned i = 0; i < hard.size(); ++i) { tick(); if (!candidate.eval(hard[i], true).is_true()) return false; }
        if (region) for (unsigned i = 0; i < region->size(); ++i) { tick(); if (!candidate.eval((*region)[i], true).is_true()) return false; }
        auto value = candidate.eval(objective, true);
        if (!value.is_int() || !value.is_numeral()) return false;
        auto actual = gp::decimal(Z3_get_numeral_string(context, value), check());
        auto best = gp::decimal(own_best, check());
        if (minimize ? actual >= best : actual <= best) return false;
        result.source_candidate_values = std::move(values); result.source_candidate_value = actual.get_str();
        result.source_model = std::make_unique<z3::model>(candidate);
        result.source_candidate_available = true; return true;
    }
    std::set<Monomial> distorted(const z3::model& model, OmtBoundRelaxationResult& result) {
        std::set<Monomial> output;
        std::map<std::string, mpq_class> coordinates;
        for (const auto& variable : source->variables) {
            tick(); auto at = symbols.find(Monomial{variable.first}); mpq_class value;
            if (at != symbols.end() && number(model, at->second, value)) coordinates.emplace(variable.first, value);
        }
        for (const auto& entry : symbols) {
            tick(); if (entry.first.size() <= 1) continue;
            mpq_class actual, product = 1; bool usable = number(model, entry.second, actual);
            for (const auto& name : entry.first) {
                auto at = coordinates.find(name);
                if (at == coordinates.end()) { usable = false; break; }
                product *= at->second;
            }
            if (usable && actual != product) output.insert(entry.first);
        }
        result.distorted_products += output.size(); return output;
    }
    bool refine(const z3::model& model, OmtBoundRelaxationResult& result) {
        // Refine a violated complete objective basis before introducing raw
        // auxiliary products. Every plane still belongs to this same solver.
        if (objective_quadratic_basis() && support_point(result.relaxation_values, &model)) return true;
        auto mismatch = distorted(model, result);
        std::vector<std::pair<size_t, unsigned>> violated;
        for (const auto index : ranked) {
            tick(); if (installed[index]) continue;
            if (model.eval(cut_expression(index), true).is_false()) {
                unsigned relevance = 0;
                for (const auto& term : closure.cuts[index].product) relevance += mismatch.count(term.first) != 0;
                violated.emplace_back(index, relevance);
            }
        }
        std::stable_sort(violated.begin(), violated.end(), [&](const auto& a, const auto& b) {
            return a.second > b.second;
        });
        bool added = false;
        for (size_t i = 0; i < std::min<size_t>(options.batch_cuts, violated.size()); ++i) {
            tick(); add_cut(violated[i].first); added = true;
        }
        if (options.integer_cuts) for (const auto& form : integer_forms) {
            tick(); mpq_class value;
            if (!number(model, lift(form), value)) continue;
            mpz_class floor; mpz_fdiv_q(floor.get_mpz_t(), value.get_num_mpz_t(), value.get_den_mpz_t());
            added = integer_rule(form, floor, &model) || added;
        }
        added = support_point(result.relaxation_values, &model) || added;
        return added;
    }
    std::string certificate(const z3::expr_vector* region) {
        std::ostringstream out;
        out << "{\"schema\":\"omt-bound-relaxation-v1\",\"coordinate_sort\":"
            << gp::quoted(options.integer_coordinates ? "Int" : "Real") << ",\"minimize\":" << (minimize ? "true" : "false")
            << ",\"best\":" << gp::quoted(own_best) << ",\"objective\":" << gp::quoted(objective.to_string())
            << ",\"source_hard\":[";
        for (unsigned i = 0; i < hard.size(); ++i) { tick(); if (i) out << ','; out << gp::quoted(hard[i].to_string()); }
        out << "],\"region\":[";
        if (region) for (unsigned i = 0; i < region->size(); ++i) { tick(); if (i) out << ','; out << gp::quoted((*region)[i].to_string()); }
        out << "],\"monomials\":["; bool first = true;
        for (const auto& entry : symbols) {
            tick(); if (!first) out << ','; first = false;
            out << "{\"name\":" << gp::quoted(entry.second.decl().name().str()) << ",\"variables\":[";
            for (size_t i = 0; i < entry.first.size(); ++i) { if (i) out << ','; out << gp::quoted(entry.first[i]); }
            out << "]}";
        }
        out << "],\"psd_basis\":[";
        for (size_t q = 0; q < quadratics.size(); ++q) {
            tick(); if (q) out << ','; const auto& basis = quadratics[q];
            out << "{\"polynomial\":"; json_polynomial(out, basis.polynomial);
            out << ",\"lifted_symbol\":" << (options.aggregate_psd&&quadratic_aggregate[q]?gp::quoted(quadratic_symbols[q].decl().name().str()):"null");
            out << ",\"variables\":[";
            for (size_t i = 0; i < basis.variables.size(); ++i) { if (i) out << ','; out << gp::quoted(basis.variables[i]); }
            out << "],\"lower\":[";
            for (size_t i = 0; i < basis.lower.size(); ++i) {
                tick(); if (i) out << ','; out << '[';
                for (size_t j = 0; j < basis.lower[i].size(); ++j) { if (j) out << ','; out << gp::quoted(basis.lower[i][j].get_str()); }
                out << ']';
            }
            out << "],\"diagonal\":[";
            for (size_t i = 0; i < basis.diagonal.size(); ++i) { if (i) out << ','; out << gp::quoted(basis.diagonal[i].get_str()); }
            out << "],\"integer_factors\":[";
            for(size_t j=0;j<basis.integer_factors.size();++j) {
                if(j)out<<',';const auto& factor=basis.integer_factors[j];
                out<<"{\"weight\":"<<gp::quoted(factor.weight.get_str())<<",\"coefficients\":[";
                for(size_t i=0;i<factor.coefficients.size();++i){if(i)out<<',';out<<gp::quoted(factor.coefficients[i].get_str());}
                out<<"]}";
            }
            out << "]}";
        }
        out << "],\"consequences\":["; first = true;
        auto fact = [&](size_t index) {
            const auto& f = closure.facts.at(index);
            out << "{\"atom\":" << gp::quoted(f.atom == source->atoms.size() ? "@bound" : source->atoms.at(f.atom).text)
                << ",\"positive\":" << (f.positive ? "true" : "false") << '}';
        };
        for (size_t i = 0; i < closure.cuts.size(); ++i) if (installed[i]) {
            tick(); if (!first) out << ','; first = false; const auto& cut = closure.cuts[i];
            if (cut.equality) out << "{\"kind\":\"equality_times_variable\",\"atom\":" << gp::quoted(source->atoms.at(cut.atom).text)
                                  << ",\"variable\":" << gp::quoted(cut.variable);
            else { out << "{\"kind\":\"nonnegative_product\",\"left\":"; fact(cut.left); out << ",\"right\":"; fact(cut.right); }
            out << ",\"polynomial\":"; json_polynomial(out, cut.product); out << '}';
        }
        for (const auto& rule : integer_rules) {
            tick(); if (!first) out << ','; first = false;
            out << "{\"kind\":\"integer_adjacent_roots\",\"form\":"; json_polynomial(out, rule.form);
            out << ",\"k\":" << gp::quoted(rule.k.get_str()) << ",\"polynomial\":";
            json_polynomial(out, rule.consequence); out << '}';
        }
        for (const auto& rule : psd_rules) {
            tick(); if (!first) out << ','; first = false;
            out << "{\"kind\":"<<gp::quoted(rule.plane.integer_support?"psd_integer_support_plane":"psd_support_plane")
                <<",\"quadratic\":" << rule.quadratic << ",\"point\":[";
            for (size_t i = 0; i < rule.plane.point.size(); ++i) { if (i) out << ','; out << gp::quoted(rule.plane.point[i].get_str()); }
            out << "],\"denominator\":" << gp::quoted(rule.plane.denominator.get_str()) << ",\"polynomial\":";
            json_polynomial(out, rule.plane.consequence);
            out<<",\"integer_roots\":[";for(size_t j=0;j<rule.plane.integer_roots.size();++j){if(j)out<<',';out<<gp::quoted(rule.plane.integer_roots[j].get_str());}
            out << "]}";
        }
        for (const auto& rule : region_rules) {
            tick(); if (!first) out << ','; first = false;
            out << "{\"kind\":" << gp::quoted(rule.kind) << ",\"left_atom\":" << gp::quoted(rule.left_atom)
                << ",\"right_atom\":" << gp::quoted(rule.right_atom) << ",\"variable\":" << gp::quoted(rule.variable)
                << ",\"left_positive\":" << (rule.left_positive ? "true" : "false")
                << ",\"right_positive\":" << (rule.right_positive ? "true" : "false") << ",\"polynomial\":";
            json_polynomial(out, rule.consequence); out << '}';
        }
        out << "]}"; return out.str();
    }
    OmtBoundRelaxationResult run(const std::string& best, double seconds, const OmtProofHandoffHints& hints,
                                 const z3::expr_vector* region, const Checkpoint& checkpoint) {
        OmtBoundRelaxationResult result;
        // Persistent proof workers intentionally use an infinite internal
        // allowance: the owner pauses/kills the whole worker at slice bounds.
        // Individual LRA steps retain their finite configured soft limit.
        if (std::isnan(seconds) || seconds <= 0) { result.reason = "no bound relaxation allowance"; return result; }
        if (region && &region->ctx() != &context) throw std::invalid_argument("bound relaxation region cannot cross contexts");
        budget.began = gp::Clock::now(); budget.seconds = seconds; external = checkpoint;
        try {
            tick(); prepare_source(hints); prepare_bound(best, hints); result.applicable = true;
            extend_region(region);
            seed_support_points(hints);
            if (progress) progress();
            z3::expr_vector scope(context);
            if (region) {
                std::unordered_map<unsigned, z3::expr> booleans;
                std::unordered_map<unsigned, Polynomial> polynomials;
                for (unsigned i = 0; i < region->size(); ++i) {
                    const auto expression=(*region)[i];bool repeated=false;
                    for(unsigned j=0;j<hard.size();++j) if(z3::eq(expression,hard[j])){repeated=true;break;}
                    if(repeated)continue;
                    if(expression.is_app()&&gp::comparison(expression.decl().decl_kind())&&expression.decl().decl_kind()!=Z3_OP_EQ
                        &&expression.num_args()==2&&expression.arg(0).is_int()&&expression.arg(1).is_int()) {
                        auto difference=gp::add(parse_polynomial(expression.arg(0),polynomials),parse_polynomial(expression.arg(1),polynomials),-1,check());
                        if(gp::normalized(expression.decl().decl_kind(),difference,true,check())==own_bound)continue;
                    }
                    scope.push_back(lift_formula(expression, booleans, polynomials));
                }
            }
            std::ostringstream key;key<<best.size()<<':'<<best;
            if(region)for(unsigned i=0;i<region->size();++i){auto text=(*region)[i].to_string();key<<text.size()<<':'<<text;}
            if(active_step_key!=key.str()||waiting_version!=consequence_version)waiting_steps=0;
            active_step_key=key.str();waiting_version=consequence_version;
            for (unsigned round = 0; round < options.max_rounds; ++round) {
                tick(); const bool scoped=!scope.empty();if(scoped)solver->push();
                std::unique_ptr<z3::model> model;
                z3::check_result answer = z3::unknown;
                try {
                    if(scoped)solver->add(scope);
                    const double step = std::ldexp(options.check_seconds, int(std::min(waiting_steps, 5u)));
                    const double milliseconds = std::floor(1000 * std::min(step, budget.remaining()));
                    if (milliseconds < 1) throw gp::Expired{};
                    solver->set("timeout", unsigned(std::min(milliseconds, 4294967294.)));
                    ++result.queries; answer = solver->check();
                    if (answer == z3::sat) model = std::make_unique<z3::model>(solver->get_model());
                    if (options.retain_query && answer == z3::unsat) result.actual_query_smt2 =
                        std::string(options.integer_coordinates ? "(set-logic QF_LIA)\n" : "(set-logic QF_LRA)\n") + solver->to_smt2();
                    if (answer == z3::unknown) result.reason = solver->reason_unknown();
                    if(scoped)solver->pop();
                } catch (...) { if(scoped)solver->pop(); throw; }
                tick();
                if (answer == z3::unsat) {
                    result.refinement_pending=false;
                    result.answer = z3::unsat;
                    result.reason = "necessary guarded integer-polynomial relaxation UNSAT";
                    if (options.retain_query) result.certificate_json = certificate(region);
                    break;
                }
                if (answer == z3::unknown) {
                    // A weak integer relaxation can be harder to find a model
                    // for than to refute after strengthening. Continue the same
                    // solver with the next valid batch; no backend is changed.
                    unsigned added = 0;
                    for (const auto index : ranked) if (!installed[index] && (!objective_quadratic_basis() || waiting_steps >= 3)) {
                        tick(); add_cut(index); if (++added >= options.batch_cuts) break;
                    }
                    if(added){waiting_steps=0;waiting_version=consequence_version;}
                    else ++waiting_steps;
                    result.refinement_pending=added||waiting_steps<6;
                    if (added) { ++result.refinements; if (progress) progress(); }
                    if (budget.remaining() > options.check_seconds && result.refinement_pending) continue;
                    break;
                }
                waiting_steps = 0;
                result.answer = z3::sat;
                for (const auto& variable : source->variables) {
                    auto at = symbols.find(Monomial{variable.first}); mpq_class value;
                    if (at != symbols.end() && number(*model, at->second, value))
                        result.relaxation_values[variable.first] = value.get_str();
                }
                if (original_candidate(*model, region, result)) { result.refinement_pending=false;result.reason = "complete original strict-query candidate independently validated"; break; }
                if (!refine(*model, result)) { result.refinement_pending=false;result.reason = "necessary relaxation SAT; no further violated consequence"; break; }
                waiting_version=consequence_version;waiting_steps=0;result.refinement_pending=true;
                ++result.refinements; result.answer = z3::unknown;
                result.reason = "refinement round cap";
                if (progress) progress();
            }
            tick();
        } catch (const gp::Expired&) {
            result.answer = z3::unknown; result.refinement_pending=false;result.reason = "bound relaxation allowance exhausted";
        } catch (const gp::Unsupported& error) {
            result.answer = z3::unknown; result.refinement_pending=false;result.reason = error.what();
        } catch (const z3::exception& error) {
            result.answer = z3::unknown; result.refinement_pending=false;result.reason = std::string("bound relaxation Z3 error: ") + error.msg();
        }
        result.cuts = installed_count + integer_rules.size() + psd_rules.size() + region_rules.size();
        result.integer_cuts = integer_rules.size(); result.psd_cuts = psd_rules.size();
        result.candidates = closure.cuts.size() + region_rules.size(); result.monomials = symbols.size();
        result.source_preparations = source_preparations; result.source_cache_hits = source_hits;
        result.bound_preparations = bound_preparations; result.bound_cache_hits = bound_hits;
        result.seconds = budget.elapsed(); external = {};
        if (result.answer != z3::sat) {
            result.source_candidate_available = false; result.source_model.reset();
            result.source_candidate_values.clear(); result.source_candidate_value.clear();
        }
        if (result.seconds >= seconds) {
            result.answer = z3::unknown; result.reason = "bound relaxation result missed allowance";
            result.refinement_pending=false;
            result.source_candidate_available = false; result.source_model.reset();
            result.source_candidate_values.clear(); result.source_candidate_value.clear();
        }
        return result;
    }
};

OmtBoundRelaxation::OmtBoundRelaxation(z3::context& context, const z3::expr_vector& hard,
                                     const z3::expr& objective, bool minimize,
                                     const OmtBoundRelaxationOptions& options)
    : impl_(std::make_unique<Impl>(context, hard, objective, minimize, options)) {}
OmtBoundRelaxation::~OmtBoundRelaxation() = default;
OmtBoundRelaxationResult OmtBoundRelaxation::run(const std::string& best, double seconds,
                                                const OmtProofHandoffHints& hints,
                                                const z3::expr_vector* region,
                                                const Checkpoint& checkpoint) {
    return impl_->run(best, seconds, hints, region, checkpoint);
}
std::vector<OmtBoundRelaxation::SupportPoint> OmtBoundRelaxation::support_points() const {
    return impl_->point_bank;
}
void OmtBoundRelaxation::restore_support_points(const std::vector<SupportPoint>& points) {
    for (const auto& point : points) impl_->remember_point(point);
}
void OmtBoundRelaxation::set_progress_callback(const Checkpoint& callback) { impl_->progress = callback; }
} // namespace nia
