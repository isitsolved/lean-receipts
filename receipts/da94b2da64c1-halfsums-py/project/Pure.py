"""Ranks on the two maximal orders, using jets of inertia in the power basis.

Run with Python 3, no dependencies. Coordinates b,c and u,v are in GF(8).
One binary bit labels each coefficient of each chosen orbit representative.
"""

from itertools import product


def mul(x, y):
    z = 0
    while y:
        if y & 1:
            z ^= x
        y >>= 1
        x <<= 1
        if x & 8:
            x ^= 11  # z^3 + z + 1
    return z


def rank(rows):
    pivots = {}
    for value in rows:
        while value:
            pivot = value.bit_length()
            if pivot not in pivots:
                pivots[pivot] = value
                break
            value ^= pivots[pivot]
    return len(pivots)


def add(values):
    out = 0
    for v in values:
        out ^= v
    return out


# A homogeneous tuple represents either a point or a covector.
F = range(8)
objects = [(1, b, c) for b in F for c in F] + [(0, b, 1) for b in F] + [(0, 1, 0)]
covectors = [(b, a, c) for a, b, c in objects]


def incident(p, l):
    return add(mul(x, y) for x, y in zip(p, l)) == 0


def shear(p, x, dual):
    a, b, c = p
    if dual:
        return (a ^ mul(x, b), b, c)
    return (a, b ^ mul(x, a), c)


def orbits(X, dual):
    seen = set()
    for p in (covectors if dual else objects):
        if p in seen:
            continue
        orbit = {shear(p, x, dual) for x in X}
        seen.update(orbit)
        assert len(orbit) in (1, len(X))
        yield p, orbit


def jet(v, trivial):
    # In degree four pi maps to pi+pi^2+pi^3 outside the subgroup Y.
    # In degree two inertia acts trivially.
    if trivial:
        return v
    a, b, c, d = v
    return (a, b, b ^ c, b ^ d)


def check(X, Y, dual):
    e = len(X)
    source = {}
    start = 0
    trace = 0
    for p, orbit in orbits(X, dual):
        v = tuple(1 << (start + i) if i < len(orbit) else 0 for i in range(e))
        start += len(orbit)
        if len(orbit) == 1:
            trace ^= v[0]
        for x in X:
            source[shear(p, x, dual)] = jet(v, x in Y)
    assert start == 73 and len(source) == 73
    assert tuple(add(x[i] for x in source.values()) for i in range(e)) == (trace,) + (0,) * (e-1)

    # Sum on all nine neighbors before selecting the target coordinates.
    image = {}
    for line in (objects if dual else covectors):
        terms = [v for p, v in source.items() if incident(p, line)]
        assert len(terms) == 9
        image[line] = tuple(add(v[i] for v in terms) for i in range(e))

    rows, shifted = [], []
    for line, orbit in orbits(X, not dual):
        v = image[line]
        assert not any(v[len(orbit):])  # fixed targets lie in the base ring
        for x in X:
            assert image[shear(line, x, not dual)] == jet(v, x in Y)
        rows.extend(v[:len(orbit)])
        shifted.extend((v[0] ^ trace,) + v[1:len(orbit)])
    assert len(rows) == len(shifted) == 73
    result = rank(rows), rank(shifted)
    assert result == (28, 27)
    return result


def affine_rank(X):
    reps = [b for b in F if b == min(b ^ x for x in X)]
    return rank(
        add(1 << (8 * reps.index(min(u ^ mul(c, v) ^ x for x in X)) + c) for c in F)
        for u in reps for v in F
    )


def main():
    for m in (1, 2):
        groups = {frozenset((0, a)) for a in range(1, 8)}
        if m == 2:
            groups = {frozenset((0, a, b, a ^ b)) for a, b in product(range(1, 8), repeat=2) if a != b}
        assert len(groups) == 7
        count = 0
        for X in groups:
            assert affine_rank(X) == {1: 13, 2: 5}[m]
            for y in X - {0}:
                Y = {0, y}
                for dual in (False, True):
                    raw, shifted = check(X, Y, dual)
                    count += 1
        print(f"m={m}: {count} directed tests, rank={raw}, shifted rank={shifted}")


if __name__ == "__main__":
    main()
