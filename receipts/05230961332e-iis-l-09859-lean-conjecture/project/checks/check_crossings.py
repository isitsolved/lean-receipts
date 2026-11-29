"""Certify the early Theodorus winding indices using rational arithmetic."""
from fractions import Fraction
from math import isqrt

PRECISION = 10**8
PI_LO = Fraction(333, 106)
PI_HI = Fraction(355, 113)


def arctan_sum(x, terms):
    return sum((-1)**k * x**(2*k + 1) / (2*k + 1) for k in range(terms))


def bounds(j):
    # sqrt(j) lies in [s/P, (s+1)/P]. The alternating sums bound atan.
    s = isqrt(j * PRECISION**2)
    lo = arctan_sum(Fraction(PRECISION, s + 1), 10)
    hi = arctan_sum(Fraction(PRECISION, s), 11)
    return (PRECISION * lo).__floor__(), (PRECISION * hi).__ceil__()


def main():
    crossings = (17, 54, 110, 186, 281, 396, 532, 686)
    lower = upper = 0
    k = 1
    for j in range(2, crossings[-1] + 1):
        before_upper = upper
        lo, hi = bounds(j)
        lower += lo
        upper += hi
        if j == crossings[k - 1]:
            # The initial angle is pi/4. Every other angle is in the sum.
            threshold = Fraction(8*k - 1, 4)
            assert Fraction(before_upper, PRECISION) < threshold * PI_LO
            assert Fraction(lower, PRECISION) > threshold * PI_HI
            k += 1
    assert k == len(crossings) + 1
    m = (0,) + crossings
    diffs = [c - 2*b + a for a, b, c in zip(m, m[1:], m[2:])]
    assert set(diffs) == {18, 19, 20, 21}
    print("Crossing indices:", *m)
    print("Second differences:", *diffs)


if __name__ == "__main__":
    main()
