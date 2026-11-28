"""Exact check of the candidate pairs written by o7_wheel.

Usage: python o7_check.py candfile [candfile ...]

The header line gives x y z L S P Q sp sq (S, P, Q are indices 0, 1, 2 for A, B, C).  For each pair (p, q) we form
val = sp * p^ep + sq * q^eq with big integers and test whether it is an exact es-th power.  Every solution found is
printed with gcd(A, B, C) and whether C^z <= 10^L (the margins of the search may reach slightly beyond N).
"""
import sys
from math import gcd

try:
    import gmpy2
    mpz, iroot = gmpy2.mpz, gmpy2.iroot
except ImportError:                       # pure-Python fallback (exact)
    mpz = int

    def iroot(n, k):
        """(r, exact) with r = floor(n^(1/k)), for n >= 0."""
        if n < 2:
            return n, True
        r = int(round(float(n) ** (1.0 / k))) if n.bit_length() < 1000 else 1 << (n.bit_length() // k)
        while r ** k > n:
            r -= 1
        while (r + 1) ** k <= n:
            r += 1
        return r, r ** k == n


def check(path):
    with open(path) as f:
        hdr = f.readline().split()
        x, y, z = map(int, hdr[1:4])
        L = float(hdr[4])
        S, P, Q = map(int, hdr[5:8])
        sp, sq = int(hdr[8]), int(hdr[9])
        ex = [x, y, z]
        ep, eq, es = ex[P], ex[Q], ex[S]
        n = sols = cop = 0
        complete = False
        N = mpz(10) ** int(L) if L == int(L) else None
        for line in f:
            if line.startswith('#'):
                complete = complete or line.startswith('# END')
                continue
            a, b = line.split()
            p, q = mpz(a), mpz(b)
            n += 1
            val = sp * p ** ep + sq * q ** eq
            if val <= 0:
                continue
            r, exact = iroot(val, es)
            if not exact:
                continue
            v = [0, 0, 0]
            v[S], v[P], v[Q] = int(r), int(p), int(q)
            A, B, C = v
            assert A ** x + B ** y == C ** z and A > 0 and B > 0
            g = gcd(gcd(A, B), C)
            sols += 1
            cop += g == 1
            inside = '' if N is None else ('' if C ** z <= N else ' (beyond N)')
            print(f"SOL {A}^{x} + {B}^{y} = {C}^{z} gcd={g}{inside}")
        print(f"CHECKED x={x} y={y} z={z} L={L:g} candidates={n} solutions={sols} coprime={cop} "
              f"complete={'yes' if complete else 'NO'}")


if __name__ == '__main__':
    for path in sys.argv[1:]:
        check(path)
