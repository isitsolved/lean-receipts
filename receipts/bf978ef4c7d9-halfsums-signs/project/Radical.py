"""Incidence on the radical lattices mod twice the radical, in powers pi^1,...,pi^e."""

from itertools import product
from Pure import add, F, orbits, shear, objects, covectors, incident, rank


def jet(v, x, g3, g5):
    if len(v) == 2:
        a, b = v
        return (a, a ^ b) if x == g3 else v
    a, b, c, d = v
    if x == g3 or x == g3 ^ g5:
        b, c, d = b ^ a, c ^ a, d ^ b ^ c
    if x == g5 or x == g3 ^ g5:
        d ^= a
    return a, b, c, d


def check(X, g3, g5, dual):
    e = len(X)
    source = {}
    start = 0
    for p, orbit in orbits(X, dual):
        if len(orbit) == 1:
            v = (0,) * (e-1) + (1 << start,)
        else:
            v = tuple(1 << (start + i) for i in range(e))
        start += len(orbit)
        for x in X:
            source[shear(p, x, dual)] = jet(v, x, g3, g5)
    assert start == 73 and len(source) == 73
    total = tuple(add(v[i] for v in source.values()) for i in range(e))
    assert not any(total[:-1])

    image = {}
    for line in (objects if dual else covectors):
        terms = [v for p, v in source.items() if incident(p, line)]
        assert len(terms) == 9
        image[line] = tuple(add(v[i] for v in terms) for i in range(e))

    rows, shifted = [], []
    for line, orbit in orbits(X, not dual):
        v = image[line]
        assert not any(v[:-len(orbit)])
        for x in X:
            assert image[shear(line, x, not dual)] == jet(v, x, g3, g5)
        rows.extend(v[-len(orbit):])
        shifted.extend((v[:-1] + (v[-1] ^ total[-1],))[-len(orbit):])
    assert len(rows) == len(shifted) == 73
    return rank(rows), rank(shifted)


def main():
    cases = {
        "m=1, break 1": [({0, x}, x, None) for x in F if x],
        "m=1, break 2": [({0, x}, None, None) for x in F if x],
        "m=2": [({0, x, y, x ^ y}, x, y) for x, y in product(F, repeat=2) if x and y and x != y],
    }
    for tag, choices in cases.items():
        results = {check(X, g3, g5, dual) for X, g3, g5 in choices for dual in (False, True)}
        assert results == {(28, 27)}
        print(tag, 2 * len(choices), results)


if __name__ == "__main__":
    main()
