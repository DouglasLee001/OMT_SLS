#pragma once
// Exact quadratic identities used as consequences by the same bound engine.
// LDL follows the earlier repository convex prototype's rational PSD test;
// there is no separate solver, projection, objective replacement or budget.
#include "nia_omt_bound_polynomial.h"
#include <memory>

namespace nia { namespace bound_quadratic_detail {
using Polynomial = guarded_product_detail::Polynomial;
using Monomial = guarded_product_detail::Monomial;
using Check = guarded_product_detail::Check;
using Matrix = std::vector<std::vector<mpq_class>>;
struct Unsupported {};
inline void tick(const Check& check) { if (check) check(); }
inline void guard(const mpq_class& q) {
    if (mpz_sizeinbase(q.get_num_mpz_t(), 2) > 65536 ||
        mpz_sizeinbase(q.get_den_mpz_t(), 2) > 65536) throw Unsupported{};
}
inline mpq_class rational(const std::string& text) {
    if (text.empty() || text.size() > 4096) throw Unsupported{};
    auto slash = text.find('/');
    auto integer = [](const std::string& s, bool denominator) {
        size_t offset = !s.empty() && s[0] == '-' ? 1 : 0;
        if (s.size() == offset || (denominator && offset)) throw Unsupported{};
        for (size_t i = offset; i < s.size(); ++i) if (s[i] < '0' || s[i] > '9') throw Unsupported{};
        mpz_class n(s, 10);
        if ((denominator && n <= 0) || mpz_sizeinbase(n.get_mpz_t(), 2) > 8192) throw Unsupported{};
        return n;
    };
    mpq_class value;
    if (slash == std::string::npos) value = integer(text, false);
    else value = mpq_class(integer(text.substr(0, slash), false), integer(text.substr(slash + 1), true));
    value.canonicalize(); return value;
}
struct PsdQuadratic {
    Polynomial polynomial; // Homogeneous quadratic part; linear terms cancel.
    std::vector<std::string> variables;
    Matrix hessian, lower;
    std::vector<mpq_class> diagonal;
    struct IntegerFactor { std::vector<mpz_class> coefficients; mpq_class weight; };
    std::vector<IntegerFactor> integer_factors;
};
// A positive scalar multiple gives the same family of support inequalities.
inline Polynomial primitive_quadratic(const Polynomial& input, int sign = 1) {
    Polynomial result; mpz_class divisor = 0;
    for (const auto& term : input) if (term.first.size() == 2) {
        auto monomial = term.first; std::sort(monomial.begin(), monomial.end());
        result[monomial] += sign * term.second;
    }
    for (auto at = result.begin(); at != result.end();) {
        if (at->second == 0) at = result.erase(at);
        else { mpz_gcd(divisor.get_mpz_t(), divisor.get_mpz_t(), at->second.get_mpz_t()); ++at; }
    }
    if (divisor > 1) for (auto& term : result) term.second /= divisor;
    return result;
}
inline bool exact_psd(const Polynomial& input, PsdQuadratic& output, const Check& check = {}) {
    auto p = primitive_quadratic(input);
    if (p.empty()) return false;
    std::set<std::string> names;
    for (const auto& term : p) { tick(check); names.insert(term.first.begin(), term.first.end()); }
    if (names.size() > 64) return false;
    PsdQuadratic candidate; candidate.polynomial = p;
    candidate.variables.assign(names.begin(), names.end()); const auto n = names.size();
    std::map<std::string, size_t> indices;
    for (size_t i = 0; i < n; ++i) indices.emplace(candidate.variables[i], i);
    candidate.hessian.assign(n, std::vector<mpq_class>(n));
    candidate.lower.assign(n, std::vector<mpq_class>(n)); candidate.diagonal.resize(n);
    for (const auto& term : p) {
        tick(check); auto i = indices.at(term.first[0]), j = indices.at(term.first[1]);
        if (i == j) candidate.hessian[i][i] += 2 * term.second;
        else { candidate.hessian[i][j] += term.second; candidate.hessian[j][i] += term.second; }
    }
    try {
        for (size_t k = 0; k < n; ++k) {
            tick(check); auto pivot = candidate.hessian[k][k]; candidate.lower[k][k] = 1;
            for (size_t j = 0; j < k; ++j) {
                pivot -= candidate.lower[k][j] * candidate.lower[k][j] * candidate.diagonal[j]; guard(pivot);
            }
            if (pivot < 0) return false;
            candidate.diagonal[k] = pivot;
            for (size_t i = k + 1; i < n; ++i) {
                tick(check); auto residual = candidate.hessian[i][k];
                for (size_t j = 0; j < k; ++j) {
                    residual -= candidate.lower[i][j] * candidate.lower[k][j] * candidate.diagonal[j]; guard(residual);
                }
                if (pivot == 0) { if (residual != 0) return false; }
                else { candidate.lower[i][k] = residual / pivot; guard(candidate.lower[i][k]); }
            }
        }
        // Independently reconstruct every coefficient before publishing a PSD
        // identity; the later support-plane rule does not trust work arrays.
        for (size_t i = 0; i < n; ++i) for (size_t j = 0; j < n; ++j) {
            tick(check); mpq_class actual = 0;
            for (size_t k = 0; k < n; ++k) {
                actual += candidate.lower[i][k] * candidate.diagonal[k] * candidate.lower[j][k]; guard(actual);
            }
            if (actual != candidate.hessian[i][j]) return false;
        }
        for (size_t j = 0; j < n; ++j) if (candidate.diagonal[j] > 0) {
            tick(check); mpz_class denominator = 1, divisor = 0;
            for (size_t i = 0; i < n; ++i) {
                mpz_lcm(denominator.get_mpz_t(), denominator.get_mpz_t(), candidate.lower[i][j].get_den_mpz_t());
                guard(mpq_class(denominator));
            }
            PsdQuadratic::IntegerFactor factor; factor.coefficients.resize(n);
            for (size_t i = 0; i < n; ++i) {
                tick(check); mpq_class coefficient = candidate.lower[i][j] * denominator;
                if (coefficient.get_den() != 1) return false;
                factor.coefficients[i] = coefficient.get_num();
                mpz_gcd(divisor.get_mpz_t(), divisor.get_mpz_t(), factor.coefficients[i].get_mpz_t());
            }
            if (divisor == 0) return false;
            bool negative = false, first = true;
            for (auto& coefficient : factor.coefficients) {
                coefficient /= divisor;
                if (first && coefficient != 0) { negative = coefficient < 0; first = false; }
            }
            if (negative) for (auto& coefficient : factor.coefficients) coefficient = -coefficient;
            mpq_class scale(divisor, denominator); scale.canonicalize();
            factor.weight = candidate.diagonal[j] * scale * scale / 2; factor.weight.canonicalize(); guard(factor.weight);
            if (factor.weight <= 0) return false;
            candidate.integer_factors.push_back(std::move(factor));
        }
        for (size_t i = 0; i < n; ++i) for (size_t j = 0; j < n; ++j) {
            tick(check); mpq_class actual = 0;
            for (const auto& factor : candidate.integer_factors) {
                actual += factor.weight * factor.coefficients[i] * factor.coefficients[j]; guard(actual);
            }
            if (actual != candidate.hessian[i][j] / 2) return false;
        }
    } catch (const Unsupported&) { return false; }
    output = std::move(candidate); return true;
}
struct SupportPlane {
    Polynomial consequence;
    std::vector<mpq_class> point;
    mpz_class denominator = 1;
    bool integer_support = false;
    std::vector<mpz_class> integer_roots;
};
// For q with H=L*D*L^T and D>=0, q(x)-q(a)-grad(q,a).(x-a)
// equals 1/2*(x-a)^T H (x-a)>=0 for every real x. Multiplication
// by a positive common denominator produces exact integer coefficients.
inline SupportPlane support_plane_data(const Polynomial& polynomial,
        const std::vector<std::string>& variables, const Matrix& hessian,
        const std::vector<mpq_class>& point, const Check& check) {
    if (point.size() != variables.size()) throw Unsupported{};
    SupportPlane result; result.point = point;
    std::map<Monomial, mpq_class> gap;
    for (const auto& term : polynomial) gap[term.first] += term.second;
    mpq_class value = 0;
    for (size_t i = 0; i < point.size(); ++i) {
        tick(check); mpq_class gradient = 0;
        for (size_t j = 0; j < point.size(); ++j) {
            gradient += hessian[i][j] * point[j]; guard(gradient);
        }
        gap[Monomial{variables[i]}] -= gradient;
        value += gradient * point[i] / 2; guard(value);
    }
    gap[{}] += value;
    for (const auto& term : gap) {
        tick(check); guard(term.second);
        mpz_lcm(result.denominator.get_mpz_t(), result.denominator.get_mpz_t(), term.second.get_den_mpz_t());
        guarded_product_detail::integer_guard(result.denominator);
    }
    for (const auto& term : gap) {
        tick(check); mpq_class coefficient = term.second * result.denominator; guard(coefficient);
        if (coefficient.get_den() != 1) throw Unsupported{};
        guarded_product_detail::integer_guard(coefficient.get_num());
        if (coefficient != 0) result.consequence.emplace(term.first, coefficient.get_num());
    }
    return result;
}
inline SupportPlane support_plane(const PsdQuadratic& q, const std::vector<mpq_class>& point,
                                  const Check& check = {}) {
    return support_plane_data(q.polynomial, q.variables, q.hessian, point, check);
}

// A point-independent positive lemma, constructible only after exact_psd has
// checked and reconstructed the matrix. It cannot be passed to the separate
// integer-support operation, which needs the full integer factorization.
class VerifiedSupportQuadratic {
    friend class VerifiedSupportKernelCache;
    Polynomial polynomial_;
    std::vector<std::string> variables_;
    Matrix hessian_;
    explicit VerifiedSupportQuadratic(PsdQuadratic&& checked)
        :polynomial_(std::move(checked.polynomial)),
         variables_(std::move(checked.variables)), hessian_(std::move(checked.hessian)) {}
public:
    const Polynomial& polynomial() const { return polynomial_; }
    const std::vector<std::string>& variables() const { return variables_; }
    SupportPlane plane(const std::vector<mpq_class>& point, const Check& check = {}) const {
        return support_plane_data(polynomial_, variables_, hessian_, point, check);
    }
};

class VerifiedSupportKernelCache {
public:
    struct Stats {
        uint64_t checks=0, hits=0, bypasses=0;
        size_t entries=0, cells=0, bytes=0;
    };
private:
    using Kernel = std::shared_ptr<const VerifiedSupportQuadratic>;
    std::map<std::string,Kernel> retained_;
    Stats stats_;
    bool enabled_;
    size_t entry_limit_, cell_limit_, byte_limit_;
    static size_t integer_payload(mpz_srcptr z) {
        // The GMP header exposes allocated limb capacity. Charge that capacity,
        // plus fixed per-allocation allowance, rather than just used bit length.
        return 64 + size_t(std::max(0,z->_mp_alloc))*sizeof(mp_limb_t);
    }
    static size_t retained_bytes(const std::string& key,const VerifiedSupportQuadratic& q) {
        // Accounted retained data only: map/control-block/node allowances,
        // string/vector capacities and actual GMP limb capacities. This is
        // neither an allocator peak nor a whole-process RSS bound.
        size_t bytes=512+sizeof(VerifiedSupportQuadratic)+key.capacity()+1;
        bytes+=q.variables_.capacity()*sizeof(std::string);
        for(const auto&name:q.variables_)bytes+=64+name.capacity()+1;
        for(const auto&term:q.polynomial_){
            bytes+=128+sizeof(decltype(term))+term.first.capacity()*sizeof(std::string);
            for(const auto&name:term.first)bytes+=64+name.capacity()+1;
            bytes+=integer_payload(term.second.get_mpz_t());
        }
        bytes+=q.hessian_.capacity()*sizeof(std::vector<mpq_class>);
        for(const auto&row:q.hessian_){
            bytes+=64+row.capacity()*sizeof(mpq_class);
            for(const auto&value:row)bytes+=integer_payload(value.get_num_mpz_t())+integer_payload(value.get_den_mpz_t());
        }
        return bytes;
    }
public:
    explicit VerifiedSupportKernelCache(bool enabled=true,size_t entries=32,
            size_t cells=8192,size_t bytes=4*1024*1024)
        :enabled_(enabled),entry_limit_(std::min<size_t>(entries,32)),
         cell_limit_(std::min<size_t>(cells,8192)),byte_limit_(std::min<size_t>(bytes,4*1024*1024)) {}
    Stats stats() const { return stats_; }
    Kernel get(const Polynomial& input,const Check& check = {}) {
        tick(check);
        std::string key;
        for(const auto&term:input){
            tick(check);guarded_product_detail::integer_guard(term.second);
            key+=term.second.get_str()+":";
            for(const auto&name:term.first)key+=std::to_string(name.size())+":"+name;
            key+=';';
        }
        auto found=retained_.find(key);
        if(found!=retained_.end()){tick(check);++stats_.hits;return found->second;}
        ++stats_.checks;
        PsdQuadratic verified;
        if(!exact_psd(input,verified,check)||verified.polynomial!=input)return {};
        tick(check);
        Kernel kernel(new VerifiedSupportQuadratic(std::move(verified)));
        verified=PsdQuadratic{}; // Drop L/D/integer factors before retaining the small lemma.
        size_t cells=kernel->polynomial_.size();
        for(const auto&row:kernel->hessian_)cells+=row.size();
        if(enabled_&&stats_.entries<entry_limit_&&cells<=cell_limit_-stats_.cells){
            // Measure the owned key after insertion. An oversize candidate is
            // immediately erased and still returned as an uncached valid lemma.
            auto entry=retained_.emplace(std::move(key),kernel);
            size_t bytes=retained_bytes(entry.first->first,*kernel);
            if(bytes<=byte_limit_-stats_.bytes){
                stats_.entries=retained_.size();stats_.cells+=cells;stats_.bytes+=bytes;
                return kernel;
            }
            retained_.erase(entry.first);
        }
        ++stats_.bypasses;return kernel;
    }
};
// q=sum_j w_j*t_j(x)^2, with integer linear t_j and positive rational w_j.
// q-sum_j w_j*((2*k_j+1)*t_j-k_j*(k_j+1)) is a nonnegative weighted sum
// of the same consecutive-integer products used by the scalar integer rule.
inline SupportPlane integer_support_plane(const PsdQuadratic& q, const std::vector<mpq_class>& point,
                                          bool left_neighbor = false, const Check& check = {}) {
    if (point.size() != q.variables.size()) throw Unsupported{};
    SupportPlane result; result.point = point; result.integer_support = true;
    std::map<Monomial, mpq_class> gap;
    for (const auto& term : q.polynomial) gap[term.first] = term.second;
    for (const auto& factor : q.integer_factors) {
        tick(check); mpq_class value = 0;
        for (size_t i = 0; i < point.size(); ++i) { value += factor.coefficients[i] * point[i]; guard(value); }
        mpz_class k; mpz_fdiv_q(k.get_mpz_t(), value.get_num_mpz_t(), value.get_den_mpz_t());
        if (left_neighbor) --k;
        result.integer_roots.push_back(k);
        for (size_t i = 0; i < point.size(); ++i) if (factor.coefficients[i] != 0) {
            gap[Monomial{q.variables[i]}] -= factor.weight * (2*k+1) * factor.coefficients[i];
            guard(gap[Monomial{q.variables[i]}]);
        }
        gap[{}] += factor.weight * k * (k+1); guard(gap[{}]);
    }
    for (const auto& term : gap) {
        tick(check); mpz_lcm(result.denominator.get_mpz_t(),result.denominator.get_mpz_t(),term.second.get_den_mpz_t());
        guarded_product_detail::integer_guard(result.denominator);
    }
    for (const auto& term : gap) {
        tick(check); mpq_class coefficient = term.second * result.denominator;
        if (coefficient.get_den() != 1) throw Unsupported{};
        guarded_product_detail::integer_guard(coefficient.get_num());
        if (coefficient != 0) result.consequence.emplace(term.first, coefficient.get_num());
    }
    return result;
}
} } // namespace nia::bound_quadratic_detail
