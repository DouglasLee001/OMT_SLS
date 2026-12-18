"""Exact interpolation for proposing eliminated integer coordinates of tail witnesses.

Always check the resulting polynomials against all original assertions. Interpolation
alone does not certify that a proposal agrees with a model at unsampled parameters.
"""
from fractions import Fraction


def interpolate_integer(values, start=0):
    """Return monomial coefficients at 0, or None if a noninteger is needed."""
    if type(start) is not int or not values or any(type(v) is not int for v in values):
        raise ValueError('expected consecutive integer values and an integer start')
    # Build the Newton basis C(t-start, k) using exact rational arithmetic.
    basis = [Fraction(1)]
    out = [Fraction(0)] * len(values)
    differences = list(values)
    for k in range(len(values)):
        if not any(differences):
            break
        for j, value in enumerate(basis):
            out[j] += value * differences[0]
        differences = [b - a for a, b in zip(differences, differences[1:])]
        new = [Fraction(0)] * (len(basis) + 1)
        for j, value in enumerate(basis):
            scale = value / (k + 1)
            new[j] -= (start + k) * scale
            new[j + 1] += scale
        basis = new
    if any(v.denominator != 1 for v in out):
        return None
    while out and out[-1] == 0:
        out.pop()
    return tuple(int(v) for v in out)

