#pragma once

#include <climits>
#include <gmpxx.h>
#include <string>

namespace nia {

// Parse without passing through a 64-bit intermediate.  This also accepts
// -2^127, whose positive magnitude is not representable by signed __int128.
bool parse_omt_integer(const std::string& text, __int128_t& value);

// Unlike the legacy printer, this is defined for the most negative integer.
std::string format_omt_integer(__int128_t value);

inline mpz_class exact_omt_integer(__int128_t value) {
    if (value >= LONG_MIN && value <= LONG_MAX)
        return mpz_class(static_cast<long>(value));
    const bool negative = value < 0;
    const __uint128_t magnitude = negative ? -__uint128_t(value) : __uint128_t(value);
    mpz_class exact;
    mpz_import(exact.get_mpz_t(), 1, 1, sizeof(magnitude), 0, 0, &magnitude);
    if (negative) mpz_neg(exact.get_mpz_t(), exact.get_mpz_t());
    return exact;
}

inline bool native_omt_integer(const mpz_class& exact, __int128_t& value) {
    if (exact.fits_slong_p()) {
        value = exact.get_si();
        return true;
    }
    if (mpz_sizeinbase(exact.get_mpz_t(), 2) > 128) return false;
    __uint128_t magnitude = 0;
    size_t words = 0;
    mpz_export(&magnitude, &words, 1, sizeof(magnitude), 0, 0, exact.get_mpz_t());
    const bool negative = exact < 0;
    const __uint128_t sign_bit = __uint128_t(1) << 127;
    if (magnitude > sign_bit || (magnitude == sign_bit && !negative)) return false;
    value = negative ? -static_cast<__int128_t>(magnitude - 1) - 1
                     : static_cast<__int128_t>(magnitude);
    return true;
}

}
