#!/usr/bin/env python3
"""Independent integer checks of Han's Conjecture 2.6 and the signed reduction.

Run with Python 3.10 or later. Only the standard library is used. The primary
computation multiplies the truncated Mahler factors directly and uses signed,
fraction-free elimination on the resulting shifted Hankel matrices. No symbolic
proof or precomputed determinant table is loaded. These tests supplement the
all-orders formal proof.
"""
from itertools import permutations, product
from random import Random

CENTER = [1, -2, -1]


def coefficients(rho, bound):
    """Return [x^j] G for 0 <= j < 2*bound by multiplying polynomial factors."""
    assert rho[0] == 1
    g = [1] + [0] * (2 * bound - 1)
    terms = [(i, a) for i, a in enumerate(rho) if i and a]
    step = 1
    while step < len(g):
        for k in range(len(g) - 1, step - 1, -1):
            g[k] += sum(a * g[k - i * step] for i, a in terms if i * step <= k)
        step *= 2
    return g


def leading_determinants(matrix):
    """In-place Bareiss elimination on the upper triangle of a symmetric matrix."""
    n = len(matrix)
    previous = 1
    values = [1]
    for k in range(n):
        row = matrix[k]
        pivot = row[k]
        if not pivot:
            raise ArithmeticError(f"Zero leading determinant of order {k + 1}")
        values.append(pivot)
        for i in range(k + 1, n):
            target = matrix[i]
            for j in range(i, n):
                target[j], rem = divmod(pivot * target[j] - row[i] * row[j], previous)
                if rem:
                    raise ArithmeticError("Nonexact division in Bareiss elimination")
        previous = pivot
    return values


def hankel(g, n):
    """The shift by one corresponds to f = (G - 1)/x."""
    return [g[i + 1:i + 1 + n] for i in range(n)]


def leibniz(a):
    """Direct determinant evaluation for the small checks."""
    total = 0
    for p in permutations(range(len(a))):
        term = 1
        for i, j in enumerate(p):
            term *= a[i][j]
            if sum(k > j for k in p[:i]) % 2:
                term = -term
        total += term
    return total


def v2(x):
    if not x:
        raise ArithmeticError("Zero has no finite valuation")
    return (x & -x).bit_length() - 1


def expected(n):
    return n - 2 + (2, 2, 0, 1, 0, 2)[n % 6]


def examples():
    """All degrees are low enough that the top coefficient can affect the test."""
    for t in product((-1, 0, 1), repeat=4):
        if any(t):
            yield "small", [1, -2 + 16*t[0], -1 + 16*t[1], 16*t[2], 16*t[3]], 30
    # Degrees 1 through 4 have already occurred in the small grid.
    for d in range(5, 65):
        for delta in (-16, 16):
            rho = CENTER + [0] * max(0, d - 2)
            rho[d] += delta
            yield "sparse", rho, 42
    rng = Random(261242464)
    for d in range(5, 102, 2):
        t = [rng.randint(-15, 15) for _ in range(d)]
        t[-1] = t[-1] or 1
        rho = [1] + [16*c for c in t]
        rho[1] -= 2
        rho[2] -= 1
        yield "random", rho, 60
    for d in (127, 128, 129, 173, 191, 223):
        rho = CENTER + [0] * (d - 2)
        for i, t in ((3, -3), (d//2, 6), (d-1, 5), (d, -7)):
            rho[i] += 16*t
        yield "high", rho, 120


def sparse_product(a, b):
    c = {}
    for i, x in a.items():
        for j, y in b.items():
            c[i+j] = c.get(i+j, 0) + x*y
    return {i:x for i, x in c.items() if x}


def add(a, b):
    c = a.copy()
    for j, y in b.items():
        c[j] = c.get(j, 0) + y
    return c


def lift(k):
    """Binary polynomial pair over the integers, in ascending exponent order."""
    p, q = {0:1}, {}
    for digit in bin(k)[2:]:
        p2 = {2*i:c for i, c in p.items()}
        q2 = {2*i:c for i, c in q.items()}
        total = add(p2, q2)
        if digit == "0":
            p, q = total, sparse_product({2:1, 3:1}, q2)
        else:
            p, q = sparse_product({2:1, 3:1}, p2), total
    return p, q


def basis(i):
    k, r = divmod(i, 6)
    p, q = lift(k)
    u = add(p, q) if r < 2 else p
    poly = {2*j+r:c for j, c in u.items()}
    assert max(poly) == i and poly[i] == 1
    return sparse_product({0:-1, 2:1}, poly)


def signed_check(g, h, size):
    """Verify the integer Schur complement including its sign and factor 17."""
    def half(poly, shift=0):
        a, b = divmod(sum(c*g[j+shift+1] for j, c in poly.items()), 2)
        assert not b
        return a

    polys = [basis(i) for i in range(size)]
    v = [(half(p), half(p, 1)) for p in polys]
    s = [[0] * size for _ in range(size)]
    for i, p in enumerate(polys):
        a, b = v[i]
        for j in range(i, size):
            c, d = v[j]
            beta = half(sparse_product(p, polys[j]))
            s[i][j] = s[j][i] = 17*beta + 2*(4*a*c + 3*a*d + 3*b*c - 2*b*d)
    # Check each of the two block types before computing the full determinants.
    for i in range(size):
        assert s[i][i] % 2 == 0
        if i % 6 == 0:
            assert s[i][i] % 4 == 2
        if i % 6 == 2:
            assert s[i][i] % 8 == 4
            if i + 1 < size:
                assert s[i][i + 1] % 4 == 2
        k, r = divmod(i, 6)
        edge = 6*k + (1-r if r < 2 else 7-r)
        assert all(s[i][j] % 2 == 0 for j in range(min(edge, size)))
        if edge < size:
            assert s[i][edge] % 2 == 1
    # The leading pivot has determinant -17 and S is scaled by positive 17.
    for m, d in enumerate(leading_determinants(s)):
        assert 17**m * h[m+2] == -17 * 2**m * d


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so every assertion is checked")
    nmax = 180
    g = coefficients(CENTER, nmax)
    h = leading_determinants(hankel(g, nmax))
    for n in range(1, nmax + 1):
        assert v2(h[n]) == expected(n), n
    for n in range(1, 8):
        assert leibniz(hankel(g, n)) == h[n]
    print(f"Center through order {nmax}, first five signed determinants {h[1:6]}")
    signed_check(g, h, 120)
    print("Signed identity and block checks through reduced size 120 passed")
    counts = {}
    seen = set()
    residue_counts = [nmax // 6] * 6
    for label, rho, bound in examples():
        assert rho[0] == 1 and len(rho) <= 2*bound
        assert all((a - (CENTER[i] if i < 3 else 0)) % 16 == 0
                   for i, a in enumerate(rho))
        while not rho[-1]:
            rho.pop()
        coeff = coefficients(rho, bound)
        assert all((a-b) % 16 == 0 for a, b in zip(coeff, g))
        values = leading_determinants(hankel(coeff, bound))
        for n in range(1, bound + 1):
            assert v2(values[n]) == expected(n), (label, n, rho)
            assert (values[n] - h[n]) % (16 if n == 1 else 2**(n+1)) == 0
            residue_counts[n % 6] += 1
        assert tuple(rho) not in seen and rho != CENTER
        seen.add(tuple(rho))
        samples, checks = counts.get(label, (0, 0))
        counts[label] = samples + 1, checks + bound
    for name, (samples, checks) in counts.items():
        print(f"{name} series with {samples} inputs and {checks} determinants")
    assert len(seen) == 255 and residue_counts == [1880] * 6
    print(f"{len(seen) + 1} distinct polynomials and {sum(residue_counts)} valuation checks")
    print("Counts by order modulo 6 in order 0 through 5", residue_counts)
    perturbed = coefficients(CENTER + [0]*6 + [8], 5)
    small = leibniz(hankel(perturbed, 5))
    assert perturbed[:9] == g[:9] and perturbed[9] == g[9] + 8
    assert small == h[5] + 8*h[4] == 122560 and v2(small) == 6 != expected(5)
    print(f"Adding 8*x^9 gives H_5 = {small}, v2 = 6, predicted 5")


if __name__ == "__main__":
    main()
