"""Compute the quadratic form directly from the 1,024 rational points."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod


def quadratic_form():
    weights = {-3: -1, -1: 3, 1: -3, 3: 1}
    points = [(x, prod(weights[i] for i in x)) for x in product(weights, repeat=5)]
    by_denominator = Counter()
    for x, wx in points:
        for y, wy in points:
            t = [16 - a * b for a, b in zip(x, y)]
            denominator = (sum(t) ** 2 - sum(i * i for i in t)) // 2
            by_denominator[denominator] += wx * wy
    return sum(Fraction(256 * w, d) for d, w in by_denominator.items())


if __name__ == "__main__":
    q = quadratic_form()
    assert -Fraction(1, 50000) < q < -Fraction(1, 51000)
    print(q)
