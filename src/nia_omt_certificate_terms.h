#pragma once
// Untrusted value types shared by certificate producers and the native reader.
// Possessing one of these objects never means that its claims were verified.
#include "nia_omt_bound_polynomial.h"
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

namespace nia { namespace certificate_terms {
using Polynomial = guarded_product_detail::Polynomial;
using Monomial = guarded_product_detail::Monomial;
using Point = std::map<std::string, std::string>;
using AffineWeights = std::vector<std::pair<std::size_t, mpz_class>>;
struct Premise {
    std::string expression;
    bool equality = false;
    Polynomial poly;
    std::string provenance_kind;
    std::size_t provenance_index = 0;
};
struct Basis {
    std::string kind;
    Polynomial poly, form, quadratic;
    Point point;
    Monomial multiplier;
    std::size_t premise = 0, left = 0, right = 0;
    std::vector<std::size_t> factors;
    std::vector<Basis> factor_terms;
    AffineWeights affine_weights;
    mpz_class k = 0;
    bool equality = false;
    std::set<std::string> vars;
};
inline Basis affine_combination(const std::vector<Premise>& premises, AffineWeights weights,
                                const guarded_product_detail::Check& check) {
    namespace gp = guarded_product_detail;
    gp::require(!weights.empty() && weights.size() <= premises.size(), "invalid affine combination size");
    Basis basis;
    basis.kind = "affine_combination";
    basis.affine_weights = std::move(weights);
    std::size_t next = 0;
    for (const auto& [id, coefficient] : basis.affine_weights) {
        check();
        gp::require(id >= next && id < premises.size(), "invalid or repeated affine premise");
        next = id + 1;
        const auto& premise = premises[id];
        gp::require(coefficient != 0 && (premise.equality || coefficient > 0), "invalid affine premise coefficient");
        gp::require(gp::degree(premise.poly) <= 1, "affine combination requires affine premises");
        for (const auto& [monomial, scalar] : premise.poly) {
            check();
            gp::accumulate(basis.poly, monomial, coefficient * scalar);
        }
    }
    return basis;
}
inline std::string polynomial_key(const Polynomial& polynomial) {
    std::ostringstream out;
    for (const auto& term : polynomial) {
        out << term.second << ':';
        for (const auto& variable : term.first) out << variable.size() << ':' << variable;
        out << ';';
    }
    return out.str();
}
inline std::string poly_json(const Polynomial& polynomial) {
    std::ostringstream out; out << '['; bool first = true;
    for (const auto& term : polynomial) {
        if (!first) out << ','; first = false; out << "{\"monomial\":["; bool first_variable = true;
        for (const auto& variable : term.first) { if (!first_variable) out << ','; first_variable = false; out << guarded_product_detail::quoted(variable); }
        out << "],\"coefficient\":" << guarded_product_detail::quoted(term.second.get_str()) << '}';
    }
    return out.str() + ']';
}
inline std::string strings_json(const std::vector<std::string>& values) {
    std::ostringstream out; out << '[';
    for (std::size_t i = 0; i < values.size(); ++i) { if (i) out << ','; out << guarded_product_detail::quoted(values[i]); }
    return out.str() + ']';
}
inline std::string basis_json(const Basis& basis, const mpq_class& coefficient) {
    namespace gp = guarded_product_detail;
    std::ostringstream out; out << "{\"coefficient\":" << gp::quoted(coefficient.get_str()) << ",\"kind\":" << gp::quoted(basis.kind)
                                << ",\"polynomial\":" << poly_json(basis.poly);
    if (basis.kind == "inequality" || basis.kind == "equality_multiple") out << ",\"premise\":" << basis.premise;
    if (basis.kind == "equality_multiple") out << ",\"multiplier\":" << strings_json(basis.multiplier);
    if (basis.kind == "affine_combination") {
        out << ",\"combination\":[";
        bool first = true;
        for (const auto& [id, weight] : basis.affine_weights) {
            if (!first) out << ',';
            first = false;
            out << "{\"premise\":" << id << ",\"weight\":" << gp::quoted(weight.get_str()) << '}';
        }
        out << ']';
    }
    if (basis.kind == "product") {
        if (!basis.factor_terms.empty()) {
            out << ",\"factor_terms\":[";
            for (std::size_t i = 0; i < basis.factor_terms.size(); ++i) { if (i) out << ','; out << basis_json(basis.factor_terms[i], mpq_class(1)); }
            out << ']';
        } else if (basis.factors.empty()) out << ",\"left\":" << basis.left << ",\"right\":" << basis.right;
        else { out << ",\"factors\":["; for (std::size_t i = 0; i < basis.factors.size(); ++i) { if (i) out << ','; out << basis.factors[i]; } out << ']'; }
    }
    if (basis.kind == "square" || basis.kind == "integer_adjacent") out << ",\"form\":" << poly_json(basis.form);
    if (basis.kind == "integer_adjacent") out << ",\"k\":" << gp::quoted(basis.k.get_str());
    if (basis.kind == "psd") {
        out << ",\"quadratic\":" << poly_json(basis.quadratic) << ",\"point\":{"; bool first = true;
        for (const auto& point : basis.point) { if (!first) out << ','; first = false; out << gp::quoted(point.first) << ':' << gp::quoted(point.second); }
        out << '}';
    }
    return out.str() + '}';
}
using WeightedTerm = std::pair<const Basis*, mpq_class>;
inline std::string polynomial_record(const std::vector<std::string>& source_assertions,
        const std::string& objective, bool minimize, const std::vector<std::string>& guard,
        const std::vector<Premise>& premises, const std::vector<WeightedTerm>& terms,
        const mpq_class& lower, bool conflict = false, unsigned source_degree_limit = 3) {
    namespace gp = guarded_product_detail;
    mpz_class integer_lower; mpz_cdiv_q(integer_lower.get_mpz_t(), lower.get_num_mpz_t(), lower.get_den_mpz_t());
    std::ostringstream out;
    out << "{\"schema\":\"omt-polynomial-bound-certificate-v2\",\"source_degree_limit\":" << source_degree_limit
        << ",\"rule\":" << gp::quoted(conflict ? "conflict_leaf" : "polynomial_bound")
        << ",\"source_assertions\":" << strings_json(source_assertions) << ",\"objective\":" << gp::quoted(objective)
        << ",\"direction\":" << gp::quoted(minimize ? "min" : "max") << ",\"guard\":" << strings_json(guard)
        << ",\"normalized_lower_bound\":" << gp::quoted(conflict ? std::string() : lower.get_str())
        << ",\"integer_lower_bound\":" << gp::quoted(conflict ? std::string() : integer_lower.get_str());
    if (conflict) out << ",\"target\":\"-1\"";
    out << ",\"premises\":[";
    for (std::size_t i = 0; i < premises.size(); ++i) {
        if (i) out << ','; const auto& p = premises[i];
        out << "{\"expression\":" << gp::quoted(p.expression) << ",\"relation\":" << gp::quoted(p.equality ? "eq" : "ge")
            << ",\"polynomial\":" << poly_json(p.poly) << ",\"provenance\":{\"kind\":" << gp::quoted(p.provenance_kind)
            << ",\"index\":" << p.provenance_index << "}}";
    }
    out << "],\"terms\":["; bool first = true;
    for (const auto& term : terms) if (term.second != 0) {
        gp::require(term.first != nullptr, "null untrusted certificate term");
        if (!first) out << ','; first = false; out << basis_json(*term.first, term.second);
    }
    out << "]}"; auto text = out.str(); gp::require(text.size() <= 4 * 1024 * 1024, "certificate record cap"); return text;
}
} }
