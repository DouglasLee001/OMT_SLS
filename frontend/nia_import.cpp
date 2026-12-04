#include "nia_import.h"
#include "../src/nia_omt_source_gram.h"
#include <z3++.h>
#include <gmpxx.h>
#include <algorithm>
#include <cctype>
#include <climits>
#include <chrono>
#include <cmath>
#include <memory>
#include <map>
#include <set>
#include <sstream>
#include <thread>
#include <unistd.h>
#include <utility>
#include <vector>

namespace nia { namespace embedded {
namespace {

constexpr std::size_t term_budget = 1024;
using Monomial = std::vector<std::pair<std::size_t, int>>;

struct Form {
    bool atom = false;
    std::string text;
    std::vector<Form> children;
};

std::vector<std::string> tokens(std::string const& source) {
    std::vector<std::string> out;
    std::size_t i = 0;
    while (i < source.size()) {
        unsigned char ch = static_cast<unsigned char>(source[i]);
        if (std::isspace(ch)) { ++i; continue; }
        if (ch == ';') {
            auto end = source.find('\n', i);
            i = end == std::string::npos ? source.size() : end + 1;
        } else if (ch == '(' || ch == ')') {
            out.push_back(source.substr(i++, 1));
        } else if (ch == '|') {
            auto end = source.find('|', i + 1);
            if (end == std::string::npos) throw ImportError("unterminated quoted SMT-LIB symbol");
            out.push_back(source.substr(i, end + 1 - i));
            i = end + 1;
        } else if (ch == '"') {
            auto start = i++;
            bool closed = false;
            while (i < source.size()) {
                if (source[i] != '"') { ++i; continue; }
                if (i + 1 < source.size() && source[i + 1] == '"') { i += 2; continue; }
                ++i;
                out.push_back(source.substr(start, i - start));
                closed = true;
                break;
            }
            if (!closed) throw ImportError("unterminated SMT-LIB string");
        } else {
            auto start = i;
            while (i < source.size() && !std::isspace(static_cast<unsigned char>(source[i])) &&
                   source[i] != '(' && source[i] != ')' && source[i] != ';') ++i;
            out.push_back(source.substr(start, i - start));
        }
    }
    return out;
}

std::vector<Form> commands(std::string const& source) {
    std::vector<Form> top;
    // A stack of unfinished lists avoids pointers invalidated by vector growth.
    std::vector<std::vector<Form>> stack;
    auto append = [&](Form form) {
        (stack.empty() ? top : stack.back()).push_back(std::move(form));
    };
    for (auto const& token : tokens(source)) {
        if (token == "(") stack.emplace_back();
        else if (token == ")") {
            if (stack.empty()) throw ImportError("unmatched closing SMT-LIB parenthesis");
            Form form;
            form.children = std::move(stack.back());
            stack.pop_back();
            append(std::move(form));
        } else append(Form{true, token, {}});
    }
    if (!stack.empty()) throw ImportError("unclosed SMT-LIB parenthesis");
    return top;
}

std::string render(Form const& form) {
    if (form.atom) return form.text;
    std::string out = "(";
    bool first = true;
    for (auto const& child : form.children) {
        if (!first) out += ' ';
        first = false;
        out += render(child);
    }
    return out + ")";
}

struct Query { std::string text, direction, objective; };
Query query(std::string const& source) {
    Query out;
    bool has_objective = false;
    unsigned checks = 0;
    std::set<std::string> const accepted = {"declare-const", "declare-fun", "define-fun", "define-fun-rec",
        "define-funs-rec", "declare-sort", "define-sort", "assert", "set-logic"};
    for (auto form : commands(source)) {
        if (form.atom || form.children.empty() || !form.children[0].atom)
            throw ImportError("expected top-level SMT-LIB commands");
        auto const command = form.children[0].text;
        if (command == "exit") break;
        bool get = command.compare(0, 4, "get-") == 0;
        if (checks && command != "echo" && command != "set-info" && !get)
            throw ImportError("command after check-sat would change the query state: " + command);
        if (command == "minimize" || command == "maximize") {
            if (has_objective || form.children.size() != 2)
                throw ImportError("expected exactly one scalar minimize or maximize objective");
            has_objective = true;
            out.objective = render(form.children[1]);
            out.direction = command == "minimize" ? "min" : "max";
            form.children[0].text = "minimize";
            out.text += render(form) + '\n';
        } else if (command == "check-sat") {
            if (form.children.size() != 1 || ++checks > 1)
                throw ImportError("only a single nonincremental OMT query is supported");
        } else if (command == "set-option" || command == "set-info" || command == "echo" || get) {
            continue;
        } else if (accepted.count(command)) out.text += render(form) + '\n';
        else throw ImportError("unsupported SMT-LIB command: " + command);
    }
    if (!has_objective) throw ImportError("expected exactly one scalar minimize or maximize objective");
    return out;
}

std::string hex(std::string const& text) {
    if (text.empty()) return "-";
    static char const digits[] = "0123456789abcdef";
    std::string out;
    out.reserve(text.size() * 2);
    for (unsigned char c : text) { out += digits[c >> 4]; out += digits[c & 15]; }
    return out;
}
std::string name(z3::func_decl const& declaration) {
    std::ostringstream out;
    out << declaration.name();
    return out.str();
}

struct Variables {
    std::vector<std::pair<char, std::string>> items;
    std::map<unsigned, std::size_t> by_decl;
    std::set<std::string> used_names, reserved_names;

    void reserve(std::vector<z3::expr> expressions) {
        std::set<unsigned> seen;
        while (!expressions.empty()) {
            auto expression = expressions.back();
            expressions.pop_back();
            if (!seen.insert(expression.id()).second) continue;
            if (expression.is_quantifier()) throw ImportError("quantifiers are not supported: expected QF_NIA");
            if (!expression.is_app()) throw ImportError("bound or non-application expressions are not supported");
            if (expression.decl().decl_kind() == Z3_OP_UNINTERPRETED) {
                if (expression.num_args()) throw ImportError("uninterpreted function is not supported: " + name(expression.decl()));
                if (!expression.is_int() && !expression.is_bool())
                    throw ImportError("unsupported variable sort: " + expression.get_sort().to_string());
                reserved_names.insert(name(expression.decl()));
            }
            for (unsigned i = 0; i < expression.num_args(); ++i) expressions.push_back(expression.arg(i));
        }
    }

    std::size_t add(z3::expr const& expression) {
        auto declaration = expression.decl();
        auto found = by_decl.find(declaration.id());
        if (found != by_decl.end()) return found->second;
        if (expression.num_args() || declaration.decl_kind() != Z3_OP_UNINTERPRETED)
            throw ImportError("expected a scalar Int or Bool variable");
        if (!expression.is_int() && !expression.is_bool())
            throw ImportError("unsupported variable sort: " + expression.get_sort().to_string());
        std::string exported = name(declaration);
        if (used_names.count(exported)) {
            auto stem = exported;
            std::size_t suffix = 0;
            while (used_names.count(exported) || reserved_names.count(exported))
                exported = stem + "!nia_omt_" + std::to_string(suffix++);
        }
        auto index = items.size();
        items.emplace_back(expression.is_int() ? 'I' : 'B', exported);
        used_names.insert(exported);
        by_decl.emplace(declaration.id(), index);
        return index;
    }

    std::size_t auxiliary() {
        auto index = items.size(), suffix = index;
        std::string exported = "__nia_omt_aux_" + std::to_string(suffix);
        while (used_names.count(exported) || reserved_names.count(exported))
            exported = "__nia_omt_aux_" + std::to_string(++suffix);
        items.emplace_back('I', exported);
        used_names.insert(exported);
        return index;
    }
};

// The map gives exact sorted canonical keys. The order vector separately
// retains Python dict insertion/deletion order for arithmetic and aliasing.
struct Polynomial {
    std::map<Monomial, mpz_class> coefficients;
    std::vector<Monomial> order;
    std::size_t size() const { return coefficients.size(); }
    mpz_class get(Monomial const& m) const {
        auto found = coefficients.find(m);
        return found == coefficients.end() ? mpz_class(0) : found->second;
    }
    void set(Monomial const& m, mpz_class const& value) {
        auto found = coefficients.find(m);
        if (value == 0) {
            if (found != coefficients.end()) {
                coefficients.erase(found);
                order.erase(std::find(order.begin(), order.end(), m));
            }
        } else {
            if (found == coefficients.end()) order.push_back(m);
            coefficients[m] = value;
        }
    }
    std::string key() const {
        std::ostringstream out;
        for (auto const& term : coefficients) {
            out << term.second << ':';
            for (auto const& factor : term.first) out << factor.first << '^' << factor.second << ',';
            out << ';';
        }
        return out.str();
    }
    bool nonconstant() const {
        return !coefficients.empty() && !coefficients.rbegin()->first.empty();
    }
};
Polynomial constant(mpz_class const& value) {
    Polynomial out;
    out.set({}, value);
    return out;
}
Polynomial variable(std::size_t index) {
    Polynomial out;
    out.set({{index, 1}}, 1);
    return out;
}

struct Polynomials {
    Variables& variables;
    std::map<unsigned, Polynomial> cache;
    std::vector<Polynomial> definitions;
    std::map<std::string, Polynomial> aliases;
    explicit Polynomials(Variables& variables) : variables(variables) {}

    Polynomial alias(Polynomial const& polynomial) {
        if (polynomial.size() <= 1) return polynomial;
        auto key = polynomial.key();
        auto found = aliases.find(key);
        if (found != aliases.end()) return found->second;
        auto index = variables.auxiliary();
        auto replacement = variable(index);
        Polynomial definition;
        for (auto const& m : polynomial.order) definition.set(m, -polynomial.get(m));
        definition.set({{index, 1}}, 1);
        definitions.push_back(std::move(definition));
        aliases.emplace(std::move(key), replacement);
        return replacement;
    }

    Polynomial add(Polynomial const& left, Polynomial const& right, int factor = 1) {
        auto result = left;
        for (auto const& m : right.order) result.set(m, result.get(m) + factor * right.get(m));
        if (result.size() > term_budget) result = alias(result);
        return result;
    }

    Polynomial multiply(Polynomial left, Polynomial right) {
        if (!left.size() || !right.size()) return {};
        if (left.size() > term_budget / right.size()) {
            left = alias(left);
            right = alias(right);
        }
        Polynomial result;
        for (auto const& a : left.order) for (auto const& b : right.order) {
            std::map<std::size_t, int> powers(a.begin(), a.end());
            for (auto const& factor : b) {
                int old = powers[factor.first];
                if (old > INT_MAX - factor.second)
                    throw ImportError("a polynomial exponent exceeds signed 32-bit range");
                powers[factor.first] = old + factor.second;
            }
            Monomial m(powers.begin(), powers.end());
            result.set(m, result.get(m) + left.get(a) * right.get(b));
        }
        return result;
    }

    Polynomial of(z3::expr const& expression) {
        auto cached = cache.find(expression.id());
        if (cached != cache.end()) return cached->second;
        Polynomial result;
        if (expression.is_numeral() && expression.is_int()) {
            result = constant(mpz_class(Z3_get_numeral_string(expression.ctx(), expression), 10));
        } else if (!expression.is_app()) {
            throw ImportError("non-polynomial or quantified arithmetic is not supported");
        } else {
            auto kind = expression.decl().decl_kind();
            if (kind == Z3_OP_UNINTERPRETED) {
                if (!expression.is_int()) throw ImportError("expected an integer arithmetic variable: " + expression.to_string());
                result = variable(variables.add(expression));
            } else if (kind == Z3_OP_ADD) {
                for (unsigned i = 0; i < expression.num_args(); ++i) result = add(result, of(expression.arg(i)));
            } else if (kind == Z3_OP_UMINUS) {
                auto argument = of(expression.arg(0));
                for (auto const& m : argument.order) result.set(m, -argument.get(m));
            } else if (kind == Z3_OP_SUB) {
                result = of(expression.arg(0));
                for (unsigned i = 1; i < expression.num_args(); ++i) result = add(result, of(expression.arg(i)), -1);
            } else if (kind == Z3_OP_MUL) {
                result = constant(1);
                for (unsigned i = 0; i < expression.num_args(); ++i) result = multiply(result, of(expression.arg(i)));
            } else if (kind == Z3_OP_POWER) {
                auto exponent = expression.arg(1);
                if (!exponent.is_numeral() || !exponent.is_int())
                    throw ImportError("only nonnegative integer polynomial exponents are supported");
                mpz_class power(Z3_get_numeral_string(exponent.ctx(), exponent), 10);
                if (power < 0 || power > INT_MAX) throw ImportError("only nonnegative integer polynomial exponents are supported");
                unsigned remaining = static_cast<unsigned>(power.get_ui());
                result = constant(1);
                auto factor = of(expression.arg(0));
                while (remaining) {
                    if (remaining & 1) result = multiply(result, factor);
                    remaining >>= 1;
                    if (remaining) factor = multiply(factor, factor);
                }
            } else throw ImportError("unsupported non-polynomial arithmetic operator: " + name(expression.decl()));
        }
        cache.emplace(expression.id(), result);
        return result;
    }
};

struct Preprocessed {
    std::vector<z3::expr> cnf;
    z3::expr objective;
    bool unsat = false;
    explicit Preprocessed(z3::expr objective) : objective(std::move(objective)) {}
};
// Used exclusively by the opt-in SourceView path. A goal retains the complete
// public tactic model-converter chain; keeping apply_result objects is not
// necessary for the importer's existing single-subgoal pipeline.
struct RetainedConverters {
    std::unique_ptr<z3::goal> preplain;
    std::unique_ptr<z3::goal> cnf;
    std::unique_ptr<z3::func_decl> marker;
};
Preprocessed preprocess(z3::context& context, std::vector<z3::expr> const& hard,
                        z3::expr const& objective, ImportOptions const& options,
                        RetainedConverters* retained = nullptr) {
    // Exactly the Python marker construction, including the fresh Bool name.
    z3::expr fresh(context, Z3_mk_fresh_const(context, "omt_marker_name", context.bool_sort()));
    Z3_sort domain[] = {context.int_sort()};
    z3::func_decl marker(context, Z3_mk_func_decl(context, Z3_get_decl_name(context, fresh.decl()),
                                               1, domain, context.bool_sort()));
    z3::goal goal(context);
    for (auto const& expression : hard) goal.add(expression);
    goal.add(marker(objective));
    z3::params simplify_params(context);
    simplify_params.set("som", false);
    simplify_params.set("mul_to_power", false);
    simplify_params.set("arith_lhs", true);
    simplify_params.set("blast_distinct", true);
    simplify_params.set("factor_nonlinear", false);
    auto simplify = z3::with(z3::tactic(context, "simplify"), simplify_params);
    z3::params no_factor(context);
    no_factor.set("factor_nonlinear", false);
    std::vector<z3::tactic> stages{simplify};
    if (options.preprocess) {
        z3::tactic solve_eqs(context, "solve-eqs");
        if (options.keep_definitions) {
            z3::params keep(context);
            keep.set("theory_solver", false);
            solve_eqs = z3::with(solve_eqs, keep);
        }
        stages.push_back(z3::with(z3::tactic(context, "propagate-values"), no_factor));
        stages.push_back(z3::with(solve_eqs & simplify, no_factor));
    }
    stages.emplace_back(context, "elim-term-ite");
    stages.push_back(simplify);
    z3::expr marked(context);
    for (auto const& stage : stages) {
        auto applied = stage(goal);
        if (applied.size() != 1) throw ImportError("preprocessing unexpectedly split the input into several goals");
        goal = applied[0];
        if (goal.inconsistent()) {
            Preprocessed result(context.int_val(0));
            result.unsat = true;
            return result;
        }
        unsigned count = 0;
        for (unsigned i = 0; i < goal.size(); ++i) {
            auto atom = goal[i];
            if (atom.is_app() && z3::eq(atom.decl(), marker)) { marked = atom; ++count; }
        }
        if (count != 1) throw ImportError("objective marker was lost or duplicated during preprocessing");
    }
    Preprocessed result(marked.arg(0));
    if (retained) {
        retained->preplain.reset(new z3::goal(goal));
        retained->marker.reset(new z3::func_decl(marker));
    }
    z3::goal plain(context);
    for (unsigned i = 0; i < goal.size(); ++i) {
        auto atom = goal[i];
        if (!(atom.is_app() && z3::eq(atom.decl(), marker))) plain.add(atom);
    }
    auto applied = z3::with(z3::tactic(context, "tseitin-cnf"), no_factor)(plain);
    if (applied.size() != 1) throw ImportError("CNF conversion unexpectedly produced several goals");
    auto cnf = applied[0];
    if (retained) retained->cnf.reset(new z3::goal(cnf));
    for (unsigned i = 0; i < cnf.size(); ++i) result.cnf.push_back(cnf[i]);
    result.unsat = cnf.inconsistent();
    return result;
}

std::string i128(mpz_class const& value) {
    static mpz_class const minimum("-170141183460469231731687303715884105728", 10);
    static mpz_class const maximum("170141183460469231731687303715884105727", 10);
    if (value < minimum || value > maximum)
        throw ImportError("integer coefficient or constant exceeds signed 128-bit range: " + value.get_str());
    return value.get_str();
}
void write_polynomial(std::ostream& out, Polynomial const& polynomial) {
    std::size_t terms = polynomial.size() - polynomial.coefficients.count({});
    out << i128(polynomial.get({})) << ' ' << terms << '\n';
    for (auto const& term : polynomial.coefficients) {
        if (term.first.empty()) continue;
        out << i128(term.second) << ' ' << term.first.size();
        for (auto const& factor : term.first) out << ' ' << factor.first << ' ' << factor.second;
        out << '\n';
    }
}

struct Literal { char kind; std::size_t variable_index; Polynomial polynomial; };
struct Encoder {
    Variables& variables;
    Polynomials& polynomials;
    std::vector<Literal> literals;
    std::map<std::string, int> literal_ids;
    std::vector<std::vector<int>> clauses;
    Encoder(Variables& v, Polynomials& p) : variables(v), polynomials(p) {}

    int intern(char kind, Polynomial const& polynomial, std::size_t variable_index = 0) {
        std::string key = std::string(1, kind) + (kind == 'B' ? std::to_string(variable_index) : polynomial.key());
        auto found = literal_ids.find(key);
        if (found != literal_ids.end()) return found->second;
        if (literals.size() >= INT_MAX) throw ImportError("too many native literals");
        int index = static_cast<int>(literals.size() + 1);
        literal_ids.emplace(std::move(key), index);
        literals.push_back({kind, variable_index, polynomial});
        return index;
    }

    // Integer 0 and a separate truth flag distinguish constant False from a literal.
    struct Atom { int literal = 0; bool truth = false; };
    Atom atom_literal(z3::expr atom) {
        int sign = 1;
        while (atom.is_not()) { sign = -sign; atom = atom.arg(0); }
        if (atom.is_true()) return {0, sign > 0};
        if (atom.is_false()) return {0, sign < 0};
        if (atom.is_const() && atom.decl().decl_kind() == Z3_OP_UNINTERPRETED) {
            if (!atom.is_bool()) throw ImportError("expected Boolean CNF atom");
            return {sign * intern('B', {}, variables.add(atom)), false};
        }
        if (!atom.is_app() || atom.num_args() != 2) throw ImportError("unsupported CNF atom: " + atom.to_string());
        auto kind = atom.decl().decl_kind();
        auto left = atom.arg(0), right = atom.arg(1);
        if ((kind != Z3_OP_LE && kind != Z3_OP_GE && kind != Z3_OP_LT && kind != Z3_OP_GT && kind != Z3_OP_EQ)
                || !left.is_int() || !right.is_int()) throw ImportError("unsupported CNF atom: " + atom.to_string());
        if (kind == Z3_OP_GE || kind == Z3_OP_GT) std::swap(left, right);
        // Evaluate left before right; C++ argument evaluation order must not
        // decide native variable indices or polynomial auxiliary numbering.
        auto left_polynomial = polynomials.of(left);
        auto right_polynomial = polynomials.of(right);
        auto value = polynomials.add(left_polynomial, right_polynomial, -1);
        if (kind == Z3_OP_LT || kind == Z3_OP_GT) value = polynomials.add(value, constant(1));
        char literal_kind = kind == Z3_OP_EQ ? 'E' : 'L';
        if (!value.nonconstant()) {
            auto c = value.get({});
            bool truth = literal_kind == 'E' ? c == 0 : c <= 0;
            return {0, sign > 0 ? truth : !truth};
        }
        return {sign * intern(literal_kind, value), false};
    }

    void encode(std::vector<z3::expr> const& cnf, bool unsat) {
        if (unsat) { clauses.emplace_back(); return; }
        for (auto const& expression : cnf) {
            std::vector<z3::expr> atoms;
            if (expression.is_or()) for (unsigned i = 0; i < expression.num_args(); ++i) atoms.push_back(expression.arg(i));
            else atoms.push_back(expression);
            std::vector<int> clause;
            bool tautology = false;
            for (auto const& atom : atoms) {
                auto result = atom_literal(atom);
                if (!result.literal) {
                    if (result.truth) { tautology = true; break; }
                    continue;
                }
                if (std::find(clause.begin(), clause.end(), -result.literal) != clause.end()) { tautology = true; break; }
                if (std::find(clause.begin(), clause.end(), result.literal) == clause.end()) clause.push_back(result.literal);
            }
            if (!tautology) clauses.push_back(std::move(clause));
        }
    }
};

struct ProjectionUnavailable : std::runtime_error { using std::runtime_error::runtime_error; };
struct ProjectionResource : std::runtime_error { using std::runtime_error::runtime_error; };

struct ProjectionWork {
    using Clock = std::chrono::steady_clock;
    Clock::time_point started = Clock::now();
    Clock::time_point deadline;
    std::size_t operations = 0, max_operations, max_integer_bits;
    explicit ProjectionWork(omt::SourceProjectionRequest const& request)
        : deadline(started), max_operations(request.max_operations), max_integer_bits(request.max_integer_bits) {
        if (!std::isfinite(request.budget_seconds) || request.budget_seconds <= 0 ||
            !max_operations || !max_integer_bits)
            throw ProjectionResource("projection budget is exhausted or invalid");
        // Clamp the duration before converting it to the clock's bounded rep.
        auto seconds = std::min(request.budget_seconds, 86400.0);
        deadline += std::chrono::duration_cast<Clock::duration>(std::chrono::duration<double>(seconds));
    }
    void tick() {
        if (operations >= max_operations || Clock::now() >= deadline)
            throw ProjectionResource("projection resource budget exhausted");
        ++operations;
    }
    void integer(mpz_class const& value) {
        tick();
        if (value != 0 && mpz_sizeinbase(value.get_mpz_t(), 2) > max_integer_bits)
            throw ProjectionResource("projection integer bit budget exhausted");
    }
    mpz_class parse_integer(std::string const& value) {
        tick();
        // Decimal syntax is deliberately independent of SMT/Z3 parsing.
        auto start = !value.empty() && value[0] == '-' ? std::size_t(1) : std::size_t(0);
        if (start == value.size()) throw ProjectionUnavailable("invalid decimal integer value");
        // Every decimal digit needs at least three bits, apart from the first.
        if (value.size() - start > max_integer_bits / 3 + 2)
            throw ProjectionResource("projection integer input exceeds bit budget");
        for (std::size_t i = start; i < value.size(); ++i)
            if (value[i] < '0' || value[i] > '9') throw ProjectionUnavailable("invalid decimal integer value");
        mpz_class result(value, 10);
        integer(result);
        if (result.get_str() != value) throw ProjectionUnavailable("integer value must use canonical decimal syntax");
        return result;
    }
    mpz_class multiply(mpz_class const& left, mpz_class const& right) {
        tick();
        if (left != 0 && right != 0) {
            auto a = mpz_sizeinbase(left.get_mpz_t(), 2), b = mpz_sizeinbase(right.get_mpz_t(), 2);
            if (a > max_integer_bits || b > max_integer_bits || a - 1 > max_integer_bits - b)
                throw ProjectionResource("projection multiplication exceeds bit budget");
        }
        mpz_class result = left * right;
        integer(result);
        return result;
    }
    mpz_class power(mpz_class factor, unsigned exponent) {
        mpz_class result = 1;
        while (exponent) {
            tick();
            if (exponent & 1) result = multiply(result, factor);
            exponent >>= 1;
            if (exponent) factor = multiply(factor, factor);
        }
        return result;
    }
};

struct ExactValue {
    bool is_bool = false;
    bool truth = false;
    mpz_class integer = 0;
    static ExactValue boolean(bool value) { ExactValue out; out.is_bool = true; out.truth = value; return out; }
    static ExactValue number(mpz_class value) { ExactValue out; out.integer = std::move(value); return out; }
    omt::SourceValue plain() const {
        return is_bool ? omt::SourceValue::boolean(truth) : omt::SourceValue::integer(integer.get_str());
    }
};

ExactValue read_plain_value(omt::SourceValue const& value, bool want_bool, ProjectionWork& work) {
    work.tick();
    if (want_bool) {
        if (value.kind != omt::SourceValue::Kind::boolean || (value.value != "true" && value.value != "false"))
            throw ProjectionUnavailable("native Boolean value must be typed true or false");
        return ExactValue::boolean(value.value == "true");
    }
    if (value.kind != omt::SourceValue::Kind::integer) throw ProjectionUnavailable("native integer value has Boolean type");
    return ExactValue::number(work.parse_integer(value.value));
}

// Evaluate the original parsed AST using independent GMP arithmetic and plain
// values. In particular, model.eval(F) is never used as a source-formula check.
struct ExactSourceEvaluator {
    ProjectionWork& work;
    std::map<unsigned, ExactValue> const& values;
    std::map<unsigned, ExactValue> memo;
    ExactValue of(z3::expr const& expression, unsigned depth = 0) {
        work.tick();
        if (depth > 1024) throw ProjectionResource("source expression depth budget exhausted");
        auto found = memo.find(expression.id());
        if (found != memo.end()) return found->second;
        auto argument = [&](unsigned i) { return of(expression.arg(i), depth + 1); };
        auto integer = [&](unsigned i) {
            auto value = argument(i);
            if (value.is_bool) throw ProjectionUnavailable("source integer expression has Boolean value");
            return value.integer;
        };
        auto boolean = [&](unsigned i) {
            auto value = argument(i);
            if (!value.is_bool) throw ProjectionUnavailable("source Boolean expression has integer value");
            return value.truth;
        };
        ExactValue result;
        if (expression.is_numeral() && expression.is_int()) {
            result = ExactValue::number(work.parse_integer(Z3_get_numeral_string(expression.ctx(), expression)));
        } else if (!expression.is_app()) {
            throw ProjectionUnavailable("source evaluator does not support quantified or bound expressions");
        } else {
            auto kind = expression.decl().decl_kind();
            if (kind == Z3_OP_UNINTERPRETED && expression.num_args() == 0) {
                auto entry = values.find(expression.decl().id());
                if (entry == values.end()) throw ProjectionUnavailable("source value is unavailable: " + name(expression.decl()));
                result = entry->second;
            } else if (kind == Z3_OP_TRUE || kind == Z3_OP_FALSE) {
                result = ExactValue::boolean(kind == Z3_OP_TRUE);
            } else if (kind == Z3_OP_ITE) {
                result = argument(boolean(0) ? 1 : 2);
            } else if (kind == Z3_OP_ADD || kind == Z3_OP_SUB || kind == Z3_OP_MUL || kind == Z3_OP_UMINUS) {
                mpz_class value = kind == Z3_OP_MUL ? 1 : 0;
                if (kind == Z3_OP_UMINUS) value = -integer(0);
                else for (unsigned i = 0; i < expression.num_args(); ++i) {
                    auto term = integer(i);
                    if (kind == Z3_OP_MUL) value = work.multiply(value, term);
                    else if (kind == Z3_OP_SUB && i > 0) value -= term;
                    else value += term;
                    work.integer(value);
                }
                work.integer(value);
                result = ExactValue::number(std::move(value));
            } else if (kind == Z3_OP_LE || kind == Z3_OP_LT || kind == Z3_OP_GE || kind == Z3_OP_GT) {
                auto left = integer(0), right = integer(1);
                bool truth = kind == Z3_OP_LE ? left <= right : kind == Z3_OP_LT ? left < right :
                             kind == Z3_OP_GE ? left >= right : left > right;
                result = ExactValue::boolean(truth);
            } else if (kind == Z3_OP_EQ || kind == Z3_OP_IFF || kind == Z3_OP_DISTINCT) {
                std::vector<ExactValue> args;
                for (unsigned i = 0; i < expression.num_args(); ++i) args.push_back(argument(i));
                bool truth = true;
                for (std::size_t i = 0; i < args.size(); ++i) for (std::size_t j = i + 1; j < args.size(); ++j) {
                    work.tick();
                    if (args[i].is_bool != args[j].is_bool) throw ProjectionUnavailable("source equality value sort mismatch");
                    bool equal = args[i].is_bool ? args[i].truth == args[j].truth : args[i].integer == args[j].integer;
                    if ((kind == Z3_OP_DISTINCT && equal) || (kind != Z3_OP_DISTINCT && !equal)) truth = false;
                }
                result = ExactValue::boolean(truth);
            } else if (kind == Z3_OP_NOT) {
                result = ExactValue::boolean(!boolean(0));
            } else if (kind == Z3_OP_AND || kind == Z3_OP_OR || kind == Z3_OP_XOR) {
                bool truth = kind == Z3_OP_AND;
                for (unsigned i = 0; i < expression.num_args(); ++i) {
                    auto value = boolean(i);
                    if (kind == Z3_OP_AND) truth = truth && value;
                    else if (kind == Z3_OP_OR) truth = truth || value;
                    else truth = truth != value;
                }
                result = ExactValue::boolean(truth);
            } else if (kind == Z3_OP_IMPLIES) {
                bool left = boolean(0), right = boolean(1);
                result = ExactValue::boolean(!left || right);
            } else {
                throw ProjectionUnavailable("unsupported original source evaluator operator: " + name(expression.decl()));
            }
        }
        memo.emplace(expression.id(), result);
        return result;
    }
};

std::map<unsigned, z3::expr> scalar_declarations(std::vector<z3::expr> expressions) {
    std::map<unsigned, z3::expr> out;
    std::set<unsigned> seen;
    while (!expressions.empty()) {
        auto expression = expressions.back();
        expressions.pop_back();
        if (!seen.insert(expression.id()).second) continue;
        if (!expression.is_app()) throw ImportError("SourceView requires scalar application expressions");
        if (expression.decl().decl_kind() == Z3_OP_UNINTERPRETED) {
            if (expression.num_args() || (!expression.is_int() && !expression.is_bool()))
                throw ImportError("SourceView requires scalar Int/Bool declarations");
            out.emplace(expression.decl().id(), expression);
        }
        for (unsigned i = 0; i < expression.num_args(); ++i) expressions.push_back(expression.arg(i));
    }
    return out;
}

bool gram_source_shape(const std::vector<z3::expr>& hard, const std::map<unsigned, z3::expr>& declarations) {
    return declarations.size() <= source_gram::max_source_variables &&
           std::all_of(declarations.begin(), declarations.end(),
                       [](const auto& symbol) { return symbol.second.is_int(); }) &&
           std::all_of(hard.begin(), hard.end(), source_gram::scalar_assertion);
}

struct SourceViewImpl final : omt::SourceView {
    // Context is declared first, hence destroyed after every owned Z3 handle.
    z3::context context;
    pid_t owner_pid = getpid();
    std::thread::id owner_thread = std::this_thread::get_id();
    std::shared_ptr<const std::string> source_blob;
    const std::string& source;
    std::string source_name, native_text, direction;
    ImportOptions options;
    std::vector<z3::expr> hard;
    std::unique_ptr<z3::expr> objective;
    RetainedConverters converters;
    std::map<unsigned, z3::expr> original_declarations;
    std::map<std::string, z3::expr> native_declarations;
    std::map<unsigned, std::string> declaration_native_names;
    std::vector<omt::SourceNativeVariable> native_metadata;
    Polynomial native_objective;
    std::vector<Literal> literals;
    std::vector<std::vector<int>> clauses;
    bool trivially_unsat = false;

    SourceViewImpl(std::shared_ptr<const std::string> text, std::string source_name, ImportOptions options)
        : source_blob(std::move(text)), source(*source_blob),
          source_name(std::move(source_name)), options(options) {}
    bool same_owner() const { return owner_pid == getpid() && owner_thread == std::this_thread::get_id(); }
    bool may_use_source_gram() const override {
        return same_owner() && gram_source_shape(hard, original_declarations);
    }
    std::shared_ptr<const std::string> original_problem_text() const override {
        return same_owner() ? source_blob : nullptr;
    }
    bool matches(std::string const& text, std::string const& filename, ImportOptions const& requested) const {
        return source == text && source_name == filename && options.preprocess == requested.preprocess &&
               options.keep_definitions == requested.keep_definitions;
    }
    std::vector<omt::SourceNativeVariable> native_variables() const override { return native_metadata; }
    void initialize();

    omt::SourceStrictQuery render_strict_query(omt::SourceStrictQueryRequest const& request) override {
        using namespace omt;
        const auto started = ProjectionWork::Clock::now();
        SourceStrictQuery out;
        auto finish = [&]() {
            out.elapsed_seconds = std::chrono::duration<double>(ProjectionWork::Clock::now() - started).count();
            if (out.status == SourceProjectionStatus::available && out.elapsed_seconds >= request.budget_seconds) {
                out.status = SourceProjectionStatus::resource_exhausted;
                out.reason = "strict_query_deadline_exhausted";
                out.text.clear();
            }
            return std::move(out);
        };
        auto reject = [&](SourceProjectionStatus status, const std::string& reason) {
            out.status = status; out.reason = reason; out.text.clear(); return finish();
        };
        // No Z3 object, including the retained objective, is touched beforehand.
        if (!same_owner()) return reject(SourceProjectionStatus::unavailable, "source_view_owner_mismatch");
        if (!std::isfinite(request.budget_seconds) || request.budget_seconds <= 0 || !request.max_output_bytes)
            return reject(SourceProjectionStatus::resource_exhausted, "strict_query_budget_exhausted");
        if (!objective || request.direction != direction || (direction != "min" && direction != "max"))
            return reject(SourceProjectionStatus::unavailable, "strict_query_objective_or_direction_mismatch");
        if (request.bound.size() > 4096)
            return reject(SourceProjectionStatus::resource_exhausted, "strict_query_bound_byte_cap");
        try {
            SourceProjectionRequest arithmetic;
            arithmetic.budget_seconds = request.budget_seconds;
            ProjectionWork work(arithmetic);
            const auto bound = work.parse_integer(request.bound);
            z3::solver rendered(context);
            for (const auto& assertion : hard) { work.tick(); rendered.add(assertion); }
            work.tick();
            const auto threshold = context.int_val(bound.get_str().c_str());
            rendered.add(direction == "min" ? *objective < threshold : *objective > threshold);
            work.tick();
            // The public serializer allocates its result before its byte size
            // can be checked. This cap rejects oversized results, but cannot
            // preempt that individual allocation or the serialization call.
            out.text = rendered.to_smt2();
            // Check the original call budget as well as the arithmetic helper's
            // budget, so setup and public serialization are both charged.
            if (std::chrono::duration<double>(ProjectionWork::Clock::now() - started).count() >= request.budget_seconds)
                return reject(SourceProjectionStatus::resource_exhausted, "strict_query_deadline_exhausted");
            if (out.text.empty() || out.text.size() > std::min(request.max_output_bytes, std::size_t(64 * 1024 * 1024)))
                return reject(SourceProjectionStatus::resource_exhausted, "strict_query_output_byte_cap");
            out.status = SourceProjectionStatus::available;
            return finish();
        } catch (const ProjectionResource& e) {
            return reject(SourceProjectionStatus::resource_exhausted, e.what());
        } catch (const std::bad_alloc&) {
            return reject(SourceProjectionStatus::resource_exhausted, "strict_query_allocation_exhausted");
        } catch (const std::exception& e) {
            return reject(SourceProjectionStatus::unavailable, e.what());
        }
    }

    mpz_class polynomial_value(Polynomial const& polynomial, std::vector<ExactValue> const& values, ProjectionWork& work) const {
        mpz_class result = 0;
        for (auto const& term : polynomial.coefficients) {
            work.tick();
            mpz_class value = term.second;
            work.integer(value);
            for (auto const& factor : term.first) {
                if (factor.first >= values.size() || values[factor.first].is_bool)
                    throw ProjectionUnavailable("native polynomial variable sort/index mismatch");
                value = work.multiply(value, work.power(values[factor.first].integer, static_cast<unsigned>(factor.second)));
            }
            result += value;
            work.integer(result);
        }
        return result;
    }

    omt::SourceProjection project(omt::SourceProjectionRequest const& request) override {
        using namespace omt;
        auto started = ProjectionWork::Clock::now();
        SourceProjection out;
        out.direction = direction;
        auto finish = [&]() {
            out.elapsed_seconds = std::chrono::duration<double>(ProjectionWork::Clock::now() - started).count();
            return out;
        };
        auto reject = [&](SourceProjectionStatus status, std::string reason) {
            out.status = status;
            out.reason = std::move(reason);
            out.role = request.use == SourceProjectionUse::failed_observation ?
                SourceProjectionRole::derived_counterfactual : SourceProjectionRole::unverified_values;
            out.source_values.clear(); out.provenance.clear();
            out.source_objective_available = out.native_objective_available = false;
            out.source_formula_checked = out.source_formula_satisfied = false;
            out.native_formula_checked = out.native_formula_satisfied = false;
            return finish();
        };
        // Do not touch a context, expression, goal or model before this check.
        if (!same_owner()) return reject(SourceProjectionStatus::unavailable, "source_view_owner_mismatch");
        if (trivially_unsat || !converters.preplain || !converters.cnf || !converters.marker)
            return reject(SourceProjectionStatus::unavailable, "source_view_has_no_model_converter");
        try {
            ProjectionWork work(request);
            if (request.use != SourceProjectionUse::feasible_candidate && request.use != SourceProjectionUse::failed_observation)
                throw ProjectionUnavailable("invalid source projection use");
            std::set<std::string> expected;
            for (auto const& variable : native_metadata) {
                work.tick();
                expected.insert(variable.native_name);
                if (!request.native_values.count(variable.native_name)) out.missing_native_variables.push_back(variable.native_name);
            }
            for (auto const& entry : request.native_values) {
                work.tick();
                if (!expected.count(entry.first)) out.unmatched_native_variables.push_back(entry.first);
            }
            if (!out.missing_native_variables.empty()) throw ProjectionUnavailable("native point is incomplete");
            std::vector<ExactValue> point;
            for (auto const& variable : native_metadata)
                point.push_back(read_plain_value(request.native_values.at(variable.native_name), variable.kind == SourceValue::Kind::boolean, work));
            out.native_objective = polynomial_value(native_objective, point, work).get_str();
            out.native_objective_available = true;
            std::vector<bool> literal_truth;
            for (auto const& literal : literals) {
                work.tick();
                if (literal.kind == 'B') literal_truth.push_back(point.at(literal.variable_index).truth);
                else {
                    auto value = polynomial_value(literal.polynomial, point, work);
                    literal_truth.push_back(literal.kind == 'E' ? value == 0 : value <= 0);
                }
            }
            bool native_satisfied = true;
            for (auto const& clause : clauses) {
                work.tick();
                bool truth = false;
                for (auto literal : clause) {
                    work.tick();
                    bool value = literal_truth.at(static_cast<std::size_t>(std::abs(literal) - 1));
                    truth = truth || (literal > 0 ? value : !value);
                }
                native_satisfied = native_satisfied && truth;
            }
            out.native_formula_checked = true;
            out.native_formula_satisfied = native_satisfied;

            z3::model native_model(context);
            for (auto const& variable : native_declarations) {
                work.tick();
                auto const& value = request.native_values.at(variable.first);
                auto declaration = variable.second.decl();
                auto interpretation = value.kind == SourceValue::Kind::boolean ? context.bool_val(value.value == "true") :
                    context.int_val(value.value.c_str());
                native_model.add_const_interp(declaration, interpretation);
            }
            work.tick();
            auto plain_model = converters.cnf->convert_model(native_model);
            work.tick();
            auto marker = *converters.marker;
            auto truth = context.bool_val(true);
            plain_model.add_func_interp(marker, truth);
            work.tick();
            auto source_model = converters.preplain->convert_model(plain_model);
            work.tick();
            std::map<unsigned, ExactValue> source_point;
            for (auto const& declaration : original_declarations) {
                work.tick();
                auto expression = declaration.second;
                auto source_symbol = name(expression.decl());
                bool had_interpretation = source_model.has_interp(expression.decl());
                auto value = source_model.eval(expression, true);
                work.tick();
                ExactValue exact;
                if (expression.is_bool()) {
                    if (!value.is_true() && !value.is_false()) throw ProjectionUnavailable("model converter did not produce a Boolean value");
                    exact = ExactValue::boolean(value.is_true());
                } else {
                    if (!value.is_int() || !value.is_numeral()) throw ProjectionUnavailable("model converter did not produce an integer value");
                    exact = ExactValue::number(work.parse_integer(Z3_get_numeral_string(context, value)));
                }
                if (!out.source_values.emplace(source_symbol, exact.plain()).second)
                    throw ProjectionUnavailable("ambiguous original source symbol name");
                source_point.emplace(declaration.first, exact);
                SourceValueProvenance provenance;
                provenance.method = had_interpretation ? "model_converter" : "model_completion";
                auto native_name = declaration_native_names.find(declaration.first);
                if (native_name != declaration_native_names.end()) {
                    provenance.native_name = native_name->second;
                    auto const& observed = request.native_values.at(native_name->second);
                    provenance.native_binding_preserved = observed.kind == exact.plain().kind && observed.value == exact.plain().value;
                    if (provenance.native_binding_preserved) provenance.method = "native_observation";
                }
                out.provenance.emplace(source_symbol, std::move(provenance));
            }
            ExactSourceEvaluator evaluator{work, source_point, {}};
            auto source_cost = evaluator.of(*objective);
            if (source_cost.is_bool) throw ProjectionUnavailable("source objective is not integer-valued");
            out.source_objective = source_cost.integer.get_str();
            out.source_objective_available = true;
            if (request.check_source_formula) {
                bool satisfied = true;
                for (auto const& assertion : hard) {
                    auto value = evaluator.of(assertion);
                    if (!value.is_bool) throw ProjectionUnavailable("source assertion is not Boolean-valued");
                    satisfied = satisfied && value.truth;
                }
                out.source_formula_checked = true;
                out.source_formula_satisfied = satisfied;
            }
            work.tick();
            out.status = SourceProjectionStatus::available;
            if (request.use == SourceProjectionUse::failed_observation)
                out.role = SourceProjectionRole::derived_counterfactual;
            else if (out.source_formula_checked && out.source_formula_satisfied && native_satisfied &&
                     out.source_objective == out.native_objective)
                out.role = SourceProjectionRole::verified_source_point;
            else out.role = SourceProjectionRole::unverified_values;
            if (out.source_formula_checked && !out.source_formula_satisfied) out.reason = "source_formula_unsatisfied";
            else if (!native_satisfied) out.reason = "native_formula_unsatisfied";
            else if (out.source_objective != out.native_objective) out.reason = "source_native_objective_mismatch";
            return finish();
        } catch (ProjectionResource const& error) {
            return reject(SourceProjectionStatus::resource_exhausted, error.what());
        } catch (ProjectionUnavailable const& error) {
            return reject(SourceProjectionStatus::unavailable, error.what());
        } catch (z3::exception const& error) {
            return reject(SourceProjectionStatus::unavailable, "public_model_converter_failed: " + std::string(error.msg()));
        } catch (std::bad_alloc const&) {
            return reject(SourceProjectionStatus::resource_exhausted, "projection allocation exhausted");
        }
    }
};

void SourceViewImpl::initialize() {
    auto parsed = query(source);
    direction = parsed.direction;
    z3::optimize optimizer(context);
    optimizer.from_string(parsed.text.c_str());
    auto objectives = optimizer.objectives();
    if (objectives.size() != 1) throw ImportError("expected one arithmetic optimization objective");
    objective.reset(new z3::expr(objectives[0]));
    if (!objective->is_int()) throw ImportError("objective must have integer sort, found " + objective->get_sort().to_string());
    auto assertions = optimizer.assertions();
    for (unsigned i = 0; i < assertions.size(); ++i) hard.push_back(assertions[i]);
    auto original_expressions = hard;
    original_expressions.push_back(*objective);
    original_declarations = scalar_declarations(original_expressions);
    Variables variables;
    variables.reserve(original_expressions);
    auto rewritten = preprocess(context, hard, *objective, options, &converters);
    auto rewritten_expressions = rewritten.cnf;
    rewritten_expressions.push_back(rewritten.objective);
    variables.reserve(rewritten_expressions);
    auto all_declarations = scalar_declarations(rewritten_expressions);
    all_declarations.insert(original_declarations.begin(), original_declarations.end());
    Polynomials polynomials(variables);
    Polynomial objective_polynomial;
    if (!(options.preprocess && options.keep_definitions)) objective_polynomial = polynomials.of(rewritten.objective);
    Encoder encoder(variables, polynomials);
    encoder.encode(rewritten.cnf, rewritten.unsat);
    if (options.preprocess && options.keep_definitions) objective_polynomial = polynomials.of(rewritten.objective);
    for (auto const& definition : polynomials.definitions) encoder.clauses.push_back({encoder.intern('E', definition)});
    bool unsat = std::any_of(encoder.clauses.begin(), encoder.clauses.end(), [](std::vector<int> const& c) { return c.empty(); });

    // This exporter is intentionally kept in the same order and format as the
    // existing convert_text path. No SourceView data is written to the payload.
    std::ostringstream out;
    out << "NIA_LS_OMT 1\nSTATUS " << (unsat ? "unsat" : "ready") << "\nSOURCE " << hex(source_name)
        << "\nORIGINAL_OBJECTIVE " << hex(parsed.objective) << "\nDIRECTION " << parsed.direction
        << "\nVARIABLES " << variables.items.size() << '\n';
    for (std::size_t i = 0; i < variables.items.size(); ++i)
        out << i << ' ' << variables.items[i].first << ' ' << hex(variables.items[i].second) << '\n';
    out << "LITERALS " << encoder.literals.size() << '\n';
    for (std::size_t i = 0; i < encoder.literals.size(); ++i) {
        auto const& literal = encoder.literals[i];
        out << i + 1 << ' ' << literal.kind << ' ';
        if (literal.kind == 'B') out << literal.variable_index << '\n';
        else write_polynomial(out, literal.polynomial);
    }
    out << "CLAUSES " << encoder.clauses.size() << '\n';
    for (auto const& clause : encoder.clauses) {
        out << clause.size();
        for (int literal : clause) out << ' ' << literal;
        out << '\n';
    }
    out << "OBJECTIVE ";
    write_polynomial(out, objective_polynomial);
    out << "END\n";
    native_text = out.str();

    std::vector<unsigned> native_declaration_ids(variables.items.size(), 0);
    for (auto const& entry : variables.by_decl) native_declaration_ids.at(entry.second) = entry.first;
    for (std::size_t i = 0; i < variables.items.size(); ++i) {
        omt::SourceNativeVariable metadata;
        metadata.native_name = variables.items[i].second;
        metadata.kind = variables.items[i].first == 'B' ? omt::SourceValue::Kind::boolean : omt::SourceValue::Kind::integer;
        auto id = native_declaration_ids[i];
        metadata.exporter_alias = id == 0;
        if (id) {
            auto declaration = all_declarations.find(id);
            if (declaration == all_declarations.end()) throw ImportError("SourceView could not bind an exported native declaration");
            native_declarations.emplace(metadata.native_name, declaration->second);
            declaration_native_names.emplace(id, metadata.native_name);
            if (original_declarations.count(id)) metadata.source_name = name(declaration->second.decl());
        }
        native_metadata.push_back(std::move(metadata));
    }
    native_objective = std::move(objective_polynomial);
    literals = std::move(encoder.literals);
    clauses = std::move(encoder.clauses);
    trivially_unsat = unsat;
}

class DeferredSourceView final : public omt::SourceView {
    using Clock = std::chrono::steady_clock;
    const pid_t owner_pid_ = getpid();
    const std::thread::id owner_thread_ = std::this_thread::get_id();
    const std::shared_ptr<const std::string> source_;
    const std::string source_name_;
    const ImportOptions options_;
    const bool gram_shape_;
    mutable std::string native_text_;
    mutable std::unique_ptr<SourceViewImpl> view_;

    bool same_owner() const {
        return owner_pid_ == getpid() && owner_thread_ == std::this_thread::get_id();
    }

    SourceViewImpl* bind() const {
        if (!view_ && !native_text_.empty()) {
            auto replay = std::make_unique<SourceViewImpl>(source_, source_name_, options_);
            replay->initialize();
            if (replay->native_text == native_text_) view_ = std::move(replay);
            std::string{}.swap(native_text_);
        }
        return view_.get();
    }

    template<class Result, class Request>
    Result with_view(const Request& request, Result (SourceViewImpl::*operation)(const Request&)) {
        using omt::SourceProjectionStatus;
        const auto start = Clock::now();
        auto seconds = [&] { return std::chrono::duration<double>(Clock::now() - start).count(); };
        auto reject = [&](SourceProjectionStatus status, const std::string& reason) {
            Result result;
            result.status = status;
            result.reason = reason;
            result.elapsed_seconds = seconds();
            return result;
        };
        if (!same_owner()) return reject(SourceProjectionStatus::unavailable, "source_view_owner_mismatch");
        if (view_) return ((*view_).*operation)(request);
        if (!(request.budget_seconds > 0) || !std::isfinite(request.budget_seconds))
            return reject(SourceProjectionStatus::resource_exhausted, "source_view_replay_budget_exhausted");
        try {
            auto* view = bind();
            auto bounded = request;
            const double preparation = seconds();
            bounded.budget_seconds -= preparation;
            if (!(bounded.budget_seconds > 0))
                return reject(SourceProjectionStatus::resource_exhausted, "source_view_replay_deadline_exhausted");
            if (!view)
                return reject(SourceProjectionStatus::unavailable, "replayed_native_encoding_differs_from_search_input");
            auto result = ((*view).*operation)(bounded);
            result.elapsed_seconds += preparation;
            return result;
        } catch (const std::bad_alloc&) {
            return reject(SourceProjectionStatus::resource_exhausted, "source_view_replay_allocation_exhausted");
        } catch (const std::exception& error) {
            return reject(SourceProjectionStatus::unavailable, error.what());
        }
    }

public:
    DeferredSourceView(std::string source, const std::string& source_name, const ImportOptions& options,
                       const std::string& native_text, bool gram_shape)
        : source_(std::make_shared<const std::string>(std::move(source))), source_name_(source_name),
          options_(options), gram_shape_(gram_shape), native_text_(native_text) {}

    std::shared_ptr<const std::string> original_problem_text() const override {
        return same_owner() ? source_ : nullptr;
    }
    bool may_use_source_gram() const override { return same_owner() && gram_shape_; }
    std::vector<omt::SourceNativeVariable> native_variables() const override {
        auto* view = same_owner() ? bind() : nullptr;
        return view ? view->native_variables() : std::vector<omt::SourceNativeVariable>{};
    }
    omt::SourceProjection project(const omt::SourceProjectionRequest& request) override {
        return with_view(request, &SourceViewImpl::project);
    }
    omt::SourceStrictQuery render_strict_query(const omt::SourceStrictQueryRequest& request) override {
        return with_view(request, &SourceViewImpl::render_strict_query);
    }
};

} // namespace

static std::string convert_text_impl(const std::string& source, const std::string& source_name,
                                     const ImportOptions& options, bool* gram_shape) {
    try {
        auto parsed = query(source);
        // No process-wide Z3 settings are changed. This context and all tactic
        // parameters belong exclusively to this one import operation.
        z3::context context;
        z3::optimize optimizer(context);
        optimizer.from_string(parsed.text.c_str());
        auto objectives = optimizer.objectives();
        if (objectives.size() != 1) throw ImportError("expected one arithmetic optimization objective");
        auto objective = objectives[0];
        if (!objective.is_int()) throw ImportError("objective must have integer sort, found " + objective.get_sort().to_string());
        auto assertions = optimizer.assertions();
        std::vector<z3::expr> hard;
        for (unsigned i = 0; i < assertions.size(); ++i) hard.push_back(assertions[i]);
        Variables variables;
        auto reserved = hard;
        reserved.push_back(objective);
        variables.reserve(std::move(reserved));
        auto rewritten = preprocess(context, hard, objective, options);
        reserved = rewritten.cnf;
        reserved.push_back(rewritten.objective);
        variables.reserve(std::move(reserved));
        Polynomials polynomials(variables);
        Polynomial objective_polynomial;
        if (!(options.preprocess && options.keep_definitions)) objective_polynomial = polynomials.of(rewritten.objective);
        Encoder encoder(variables, polynomials);
        encoder.encode(rewritten.cnf, rewritten.unsat);
        if (options.preprocess && options.keep_definitions) objective_polynomial = polynomials.of(rewritten.objective);
        for (auto const& definition : polynomials.definitions) encoder.clauses.push_back({encoder.intern('E', definition)});
        bool unsat = std::any_of(encoder.clauses.begin(), encoder.clauses.end(), [](std::vector<int> const& c) { return c.empty(); });
        std::ostringstream out;
        out << "NIA_LS_OMT 1\nSTATUS " << (unsat ? "unsat" : "ready") << "\nSOURCE " << hex(source_name)
            << "\nORIGINAL_OBJECTIVE " << hex(parsed.objective) << "\nDIRECTION " << parsed.direction
            << "\nVARIABLES " << variables.items.size() << '\n';
        for (std::size_t i = 0; i < variables.items.size(); ++i)
            out << i << ' ' << variables.items[i].first << ' ' << hex(variables.items[i].second) << '\n';
        out << "LITERALS " << encoder.literals.size() << '\n';
        for (std::size_t i = 0; i < encoder.literals.size(); ++i) {
            auto const& literal = encoder.literals[i];
            out << i + 1 << ' ' << literal.kind << ' ';
            if (literal.kind == 'B') out << literal.variable_index << '\n';
            else write_polynomial(out, literal.polynomial);
        }
        out << "CLAUSES " << encoder.clauses.size() << '\n';
        for (auto const& clause : encoder.clauses) {
            out << clause.size();
            for (int literal : clause) out << ' ' << literal;
            out << '\n';
        }
        out << "OBJECTIVE ";
        write_polynomial(out, objective_polynomial);
        out << "END\n";
        if (gram_shape) {
            auto expressions = hard;
            expressions.push_back(objective);
            *gram_shape = gram_source_shape(hard, scalar_declarations(std::move(expressions)));
        }
        return out.str();
    } catch (z3::exception const& error) {
        throw ImportError("Z3 parsing or preprocessing failed: " + std::string(error.msg()));
    }
}

std::string convert_text(const std::string& source, const std::string& source_name, const ImportOptions& options) {
    return convert_text_impl(source, source_name, options, nullptr);
}

ImportBundle convert_with_deferred_source_view(std::string source, const std::string& source_name,
                                              const ImportOptions& options) {
    bool gram_shape = false;
    auto native = convert_text_impl(source, source_name, options, &gram_shape);
    auto view = std::make_shared<DeferredSourceView>(std::move(source), source_name, options, native, gram_shape);
    return {std::move(native), std::move(view)};
}

ImportBundle convert_with_source_view(std::string const& source, std::string const& source_name,
                                     ImportOptions const& options, omt::SourceViewHandle const& cached_view) {
    try {
        if (cached_view) {
            auto cached = std::dynamic_pointer_cast<SourceViewImpl>(cached_view);
            if (cached && !cached->same_owner()) throw ImportError("cached SourceView belongs to another process or thread");
            if (cached && cached->matches(source, source_name, options)) return {cached->native_text, cached};
        }
        auto view = std::make_shared<SourceViewImpl>(std::make_shared<const std::string>(source), source_name, options);
        view->initialize();
        return {view->native_text, std::move(view)};
    } catch (z3::exception const& error) {
        throw ImportError("Z3 parsing or preprocessing failed: " + std::string(error.msg()));
    }
}

} }
