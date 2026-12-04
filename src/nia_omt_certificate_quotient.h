#pragma once
// Exact linear quotient of a FIXED finite list of equality columns.
// This is coefficient-space elimination, not polynomial ideal reduction.
#include <gmpxx.h>
#include <algorithm>
#include <cstddef>
#include <functional>
#include <limits>
#include <map>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace nia { namespace certificate_quotient {

using Vector = std::map<std::size_t, mpq_class>;
using Check = std::function<void()>;

struct Limits {
    std::size_t max_rows = 4096;
    std::size_t max_cells = 65536;
    std::size_t max_bytes = 32 * 1024 * 1024;
    std::size_t max_bits = 65536;
};
struct Resource : std::runtime_error { using std::runtime_error::runtime_error; };
struct InvalidInput : std::runtime_error { using std::runtime_error::runtime_error; };
struct NotInSpan : std::runtime_error { using std::runtime_error::runtime_error; };

namespace detail {
inline Limits bounded_limits(const Limits& input) {
    // A caller may tighten resources, never expand this helper's hard bounds.
    const Limits hard;
    Limits result;
    result.max_rows = std::min(input.max_rows, hard.max_rows);
    result.max_cells = std::min(input.max_cells, hard.max_cells);
    result.max_bytes = std::min(input.max_bytes, hard.max_bytes);
    result.max_bits = std::min(input.max_bits, hard.max_bits);
    return result;
}
inline std::size_t add_size(std::size_t a, std::size_t b) {
    if (b > std::numeric_limits<std::size_t>::max() - a)
        throw Resource("quotient storage accounting overflow");
    return a + b;
}
inline std::size_t multiply_size(std::size_t a, std::size_t b) {
    if (a && b > std::numeric_limits<std::size_t>::max() / a)
        throw Resource("quotient storage accounting overflow");
    return a * b;
}
inline std::size_t bits(mpz_srcptr value) { return mpz_sizeinbase(value, 2); }
inline std::size_t coefficient_bytes(const mpq_class& value) {
    // Conservative dynamic-storage fee: sparse node plus twice the rounded
    // used GMP limb payload and one extra limb per integer. Small scalar
    // arithmetic temporaries are separately bounded by max_bits.
    const auto numerator = bits(value.get_num_mpz_t());
    const auto denominator = bits(value.get_den_mpz_t());
    const auto limb_bits = sizeof(mp_limb_t) * 8;
    const auto limbs = add_size(add_size((numerator - 1) / limb_bits + 1,
                                        (denominator - 1) / limb_bits + 1), 2);
    return add_size(128, multiply_size(multiply_size(limbs, sizeof(mp_limb_t)), 2));
}

class Accounting {
    const Limits& limits_;
    const Check& check_;
    std::size_t cells_, bytes_;
public:
    Accounting(const Limits& limits, const Check& check,
               std::size_t cells = 0, std::size_t bytes = 0)
        : limits_(limits), check_(check), cells_(cells), bytes_(bytes) {
        checkpoint();
        if (cells_ > limits_.max_cells) throw Resource("quotient rational cell capacity exhausted");
        if (bytes_ > limits_.max_bytes) throw Resource("quotient byte capacity exhausted");
    }
    void checkpoint() const { if (check_) check_(); }
    void guard(const mpq_class& value) const {
        checkpoint();
        if (!mpz_sgn(value.get_den_mpz_t())) throw InvalidInput("quotient zero rational denominator");
        if (bits(value.get_num_mpz_t()) > limits_.max_bits ||
            bits(value.get_den_mpz_t()) > limits_.max_bits)
            throw Resource("quotient rational bit capacity exhausted");
    }
    mpq_class canonical(const mpq_class& value) const {
        guard(value);
        mpq_class result(value);
        result.canonicalize();
        guard(result);
        return result;
    }
    void add_metadata(std::size_t bytes) {
        checkpoint();
        const auto next = add_size(bytes_, bytes);
        if (next > limits_.max_bytes) throw Resource("quotient metadata byte capacity exhausted");
        bytes_ = next;
    }
    void put(Vector& target, std::size_t index, const mpq_class& input) {
        checkpoint();
        auto value = canonical(input);
        auto old = target.find(index);
        const auto old_bytes = old == target.end() ? 0 : coefficient_bytes(old->second);
        const auto new_bytes = value == 0 ? 0 : coefficient_bytes(value);
        const auto next_bytes = add_size(bytes_ - old_bytes, new_bytes);
        const auto next_cells = cells_ - (old != target.end()) + (value != 0);
        if (next_cells > limits_.max_cells) throw Resource("quotient rational cell capacity exhausted");
        if (next_bytes > limits_.max_bytes) throw Resource("quotient byte capacity exhausted");
        if (value == 0) {
            if (old != target.end()) target.erase(old);
        } else if (old != target.end()) {
            old->second.swap(value);
        } else {
            target.emplace(index, std::move(value));
        }
        cells_ = next_cells;
        bytes_ = next_bytes;
    }
    Vector copy(const Vector& input, std::size_t row_count) {
        Vector result;
        for (const auto& entry : input) {
            checkpoint();
            if (entry.first >= row_count) throw InvalidInput("quotient row index out of range");
            put(result, entry.first, entry.second);
        }
        return result;
    }
    void axpy(Vector& target, const mpq_class& scale, const Vector& source) {
        guard(scale);
        if (scale == 0) return;
        for (const auto& entry : source) {
            checkpoint();
            auto coefficient = canonical(entry.second);
            mpq_class value = scale * coefficient;
            guard(value);
            auto old = target.find(entry.first);
            if (old != target.end()) { value += old->second; guard(value); }
            put(target, entry.first, value);
        }
    }
    void scale(Vector& target, const mpq_class& scale) {
        guard(scale);
        for (auto at = target.begin(); at != target.end();) {
            checkpoint();
            const auto current = at++;
            mpq_class value = current->second * scale;
            guard(value);
            put(target, current->first, value);
        }
    }
    void release(Vector& value) {
        for (const auto& entry : value) {
            checkpoint();
            --cells_;
            bytes_ -= coefficient_bytes(entry.second);
        }
        value.clear();
    }
    std::size_t cells() const noexcept { return cells_; }
    std::size_t bytes() const noexcept { return bytes_; }
};
} // namespace detail

// The same conservative fee is available to the caller that retains projected
// B columns. That caller must bound their AGGREGATE storage with the factor.
inline std::size_t vector_storage_bytes(const Vector& value) {
    std::size_t result = 0;
    for (const auto& entry : value) {
        if (!mpz_sgn(entry.second.get_den_mpz_t()))
            throw InvalidInput("quotient zero rational denominator");
        if (entry.second != 0)
            result = detail::add_size(result, detail::coefficient_bytes(entry.second));
    }
    return result;
}

struct Projection {
    Vector quotient;          // Original row IDs, restricted to NONPIVOT rows.
    Vector equality_weights; // Local indices in the original ordered_H list.
};

class Factor {
    struct Step {
        std::size_t pivot;
        Vector reduced;       // Pivot coefficient one; all prior pivots zero.
        Vector combination;   // reduced = sum_j ordered_H[j] * combination[j].
    };
    Limits limits_;
    std::size_t row_count_ = 0, equality_count_ = 0;
    std::vector<Step> steps_;
    std::vector<unsigned char> is_pivot_;
    std::vector<std::size_t> free_rows_, pivot_rows_;
    std::size_t retained_cells_ = 0, retained_bytes_ = 0;

    Projection reduce(const Vector& input, bool witness, const Check& check,
                      std::size_t reserved_cells, std::size_t reserved_bytes) const {
        detail::Accounting work(limits_, check,
            detail::add_size(retained_cells_, reserved_cells),
            detail::add_size(retained_bytes_, reserved_bytes));
        Projection result;
        result.quotient = work.copy(input, row_count_);
        for (const auto& step : steps_) {
            work.checkpoint();
            auto at = result.quotient.find(step.pivot);
            if (at == result.quotient.end()) continue;
            const mpq_class coefficient = at->second;
            work.axpy(result.quotient, -coefficient, step.reduced);
            if (witness) work.axpy(result.equality_weights, coefficient, step.combination);
        }
        for (const auto& entry : result.quotient) {
            work.checkpoint();
            if (is_pivot_[entry.first]) throw InvalidInput("quotient internal pivot residual");
        }
        work.checkpoint();
        return result;
    }

public:
    // A default Factor is the valid zero-dimensional empty quotient. build()
    // returns a completed value; exceptions cannot expose a partial factor.
    Factor() = default;

    static Factor build(std::size_t row_count, const std::vector<Vector>& ordered_H,
                        const Check& check = Check{}, const Limits& limits = Limits{}) {
        const auto bounded = detail::bounded_limits(limits);
        detail::Accounting work(bounded, check);
        if (row_count > bounded.max_rows) throw Resource("quotient row capacity exhausted");
        Factor result;
        result.limits_ = bounded;
        result.row_count_ = row_count;
        result.equality_count_ = ordered_H.size();
        work.add_metadata(detail::multiply_size(row_count, sizeof(std::size_t) + sizeof(unsigned char)));
        result.is_pivot_.assign(row_count, 0);
        result.free_rows_.reserve(row_count);
        for (std::size_t index = 0; index < ordered_H.size(); ++index) {
            work.checkpoint();
            auto reduced = work.copy(ordered_H[index], row_count);
            Vector combination;
            work.put(combination, index, mpq_class(1));
            for (const auto& step : result.steps_) {
                work.checkpoint();
                auto at = reduced.find(step.pivot);
                if (at == reduced.end()) continue;
                const mpq_class coefficient = at->second;
                work.axpy(reduced, -coefficient, step.reduced);
                work.axpy(combination, -coefficient, step.combination);
            }
            if (reduced.empty()) { work.release(combination); continue; }
            const auto pivot = reduced.begin()->first;
            if (result.is_pivot_[pivot]) throw InvalidInput("quotient duplicate internal pivot");
            const mpq_class inverse = mpq_class(1) / reduced.begin()->second;
            work.guard(inverse);
            work.scale(reduced, inverse);
            work.scale(combination, inverse);
            // Four step slots cover vector growth/reallocation overhead; this
            // fee deliberately overestimates retained metadata.
            work.add_metadata(detail::multiply_size(4, sizeof(Step) + sizeof(std::size_t)));
            result.steps_.push_back({pivot, std::move(reduced), std::move(combination)});
            result.pivot_rows_.push_back(pivot);
            result.is_pivot_[pivot] = 1;
        }
        for (std::size_t row = 0; row < row_count; ++row) {
            work.checkpoint();
            if (!result.is_pivot_[row]) result.free_rows_.push_back(row);
        }
        result.retained_cells_ = work.cells();
        result.retained_bytes_ = work.bytes();

        // Verify the positive factorization before publishing it. This checks
        // both inclusions of its kernel with the FIXED original finite span.
        for (const auto& step : result.steps_) {
            detail::Accounting verify(bounded, check, result.retained_cells_, result.retained_bytes_);
            auto difference = verify.copy(step.reduced, row_count);
            for (const auto& entry : step.combination) {
                verify.checkpoint();
                if (entry.first >= ordered_H.size()) throw InvalidInput("quotient internal equality index");
                verify.axpy(difference, -entry.second, ordered_H[entry.first]);
            }
            if (!difference.empty()) throw InvalidInput("quotient factor expansion mismatch");
        }
        for (const auto& equality : ordered_H) {
            work.checkpoint();
            if (!result.project(equality, check).empty()) throw InvalidInput("quotient equality kernel mismatch");
        }
        work.checkpoint();
        return result;
    }

    // Reservations account for caller-owned caches that stay live during the
    // operation; work maps and the returned vectors share the remaining cap.
    Vector project(const Vector& input, const Check& check = Check{},
                   std::size_t reserved_cells = 0, std::size_t reserved_bytes = 0) const {
        auto result = reduce(input, false, check, reserved_cells, reserved_bytes);
        return std::move(result.quotient);
    }
    // input = embed(quotient) + sum_j ordered_H[j] * equality_weights[j].
    Projection project_with_witness(const Vector& input, const Check& check = Check{},
                                   std::size_t reserved_cells = 0, std::size_t reserved_bytes = 0) const {
        return reduce(input, true, check, reserved_cells, reserved_bytes);
    }
    Vector recover(const Vector& residual, const Check& check = Check{},
                   std::size_t reserved_cells = 0, std::size_t reserved_bytes = 0) const {
        auto result = reduce(residual, true, check, reserved_cells, reserved_bytes);
        if (!result.quotient.empty()) throw NotInSpan("quotient residual is outside the fixed equality span");
        return std::move(result.equality_weights);
    }
    // Transpose of the complete elimination sequence, in reverse order.
    // Returns original moments w with w(v) = z(project(v)) and w(H) = 0.
    Vector lift(const Vector& quotient_functional, const Check& check = Check{},
                std::size_t reserved_cells = 0, std::size_t reserved_bytes = 0) const {
        detail::Accounting work(limits_, check,
            detail::add_size(retained_cells_, reserved_cells),
            detail::add_size(retained_bytes_, reserved_bytes));
        Vector result;
        for (const auto& entry : quotient_functional) {
            work.checkpoint();
            if (entry.first >= row_count_) throw InvalidInput("quotient functional row index out of range");
            if (is_pivot_[entry.first]) throw InvalidInput("quotient functional contains a pivot row");
            work.put(result, entry.first, entry.second);
        }
        for (auto at = steps_.rbegin(); at != steps_.rend(); ++at) {
            work.checkpoint();
            mpq_class value = 0;
            for (const auto& entry : at->reduced) {
                work.checkpoint();
                auto coordinate = result.find(entry.first);
                if (coordinate != result.end()) {
                    mpq_class term = entry.second * coordinate->second;
                    work.guard(term);
                    value += term;
                    work.guard(value);
                }
            }
            auto old = result.find(at->pivot);
            if (old != result.end()) { value -= old->second; work.guard(value); }
            work.put(result, at->pivot, -value);
        }
        work.checkpoint();
        return result;
    }

    std::size_t row_count() const noexcept { return row_count_; }
    std::size_t equality_count() const noexcept { return equality_count_; }
    std::size_t rank() const noexcept { return steps_.size(); }
    const std::vector<std::size_t>& free_rows() const noexcept { return free_rows_; }
    const std::vector<std::size_t>& pivot_rows() const noexcept { return pivot_rows_; }
    std::size_t retained_cells() const noexcept { return retained_cells_; }
    std::size_t retained_bytes() const noexcept { return retained_bytes_; }
};

}} // namespace nia::certificate_quotient
