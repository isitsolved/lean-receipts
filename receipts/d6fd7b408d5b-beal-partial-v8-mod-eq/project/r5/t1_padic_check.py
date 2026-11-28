"""T1c: completeness of the local profile at the primes that the mod-l test of t1_profile.py does not cover.

t1_profile.py decides local solvability mod l, which is exact (by Hensel) when the two free exponents are prime to l.
Here we treat the remaining primes: l = 2, 3, and every prime l >= 5 that divides the exponent of a free variable.

For a fixed variable V with K = V^eV, the equation U^e1 + s*W^e2 = K has a primitive l-adic solution iff it has one
mod l^k with k = 2*max(v_l(e1), v_l(e2)) + 1 (at least 1): a solution mod l^k in which a free variable is a unit lifts
by Hensel's lemma in that variable (f' has valuation v_l(e) <= (k-1)/2), and primitivity forces a unit among the free
variables (both units when l | V).  So the set of residues V mod l^k that admit no primitive solution is computed
exactly by brute force mod l^k.
"""
import json
import math
from pathlib import Path

import numpy as np


def vl(n, l):
    v = 0
    while n % l == 0:
        n //= l
        v += 1
    return v


def primes_of(n):
    return [p for p in range(2, n + 1) if n % p == 0 and all(p % q for q in range(2, int(p ** 0.5) + 1))]


def forbidden_padic(l, k, eV, e1, e2, s):
    M = l ** k
    r = np.arange(M, dtype=np.int64)
    unit = (r % l) != 0

    def img(e):
        vals = np.array([pow(int(a), e, M) for a in range(M)], dtype=np.int64)
        return np.unique(vals[unit]), np.unique(vals)

    P1u, P1a = img(e1)
    P2u, P2a = img(e2)
    reach_unitV = np.zeros(M, dtype=bool)
    reach_zeroV = np.zeros(M, dtype=bool)
    # V a unit: U, W not both divisible by l, so one of them is a unit
    for a in (P1u if len(P1u) <= len(P2a) else []):
        reach_unitV[(a + s * P2a) % M] = True
    if len(P1u) > len(P2a):
        for b in P2a:
            reach_unitV[(P1u + s * b) % M] = True
    for b in (P2u if len(P2u) <= len(P1a) else []):
        reach_unitV[(P1a + s * b) % M] = True
    if len(P2u) > len(P1a):
        for a in P1a:
            reach_unitV[(a + s * P2u) % M] = True
    # V divisible by l: both free variables are units
    small, big, sg = (P1u, P2u, 1) if len(P1u) <= len(P2u) else (P2u, P1u, -1)
    for a in small:
        reach_zeroV[(a + s * big) % M if sg == 1 else (big + s * a) % M] = True
    bad = []
    for v in range(M):
        K = pow(v, eV, M)
        ok = reach_unitV[K] if v % l else reach_zeroV[K]
        if not ok:
            bad.append(v)
    return bad


sigs = [(3, 4, 13), (3, 4, 17), (3, 4, 19), (3, 4, 23), (3, 5, 7), (3, 5, 11)]
report = {}
total_new = 0
for (a, b, c) in sigs:
    for (x, y, z) in [(a, b, c), (a, c, b), (b, c, a)]:
        cases = [("C", z, x, y, +1), ("A", x, z, y, -1), ("B", y, z, x, -1)]
        for name, eV, e1, e2, s in cases:
            ls = sorted(set([2, 3] + [p for p in primes_of(e1) + primes_of(e2) if p >= 5]))
            for l in ls:
                k = 2 * max(vl(e1, l), vl(e2, l)) + 1
                bad = forbidden_padic(l, k, eV, e1, e2, s)
                # reduce to the smallest level j at which the bad set is a union of classes
                lev = None
                for j in range(1, k + 1):
                    Mj = l ** j
                    cls = {v % Mj for v in bad}
                    if all(((v % Mj) in cls) == (v in set(bad)) for v in range(l ** k)):
                        lev = (j, sorted(cls))
                        break
                key = f"{x},{y},{z}:{name}:l={l}"
                report[key] = {"k": k, "n_bad": len(bad), "level": lev}
                if bad:
                    total_new += 1
                    print(f"A^{x}+B^{y}=C^{z}, fixed {name}, l={l}: forbidden {name} mod {l}^{lev[0]}: {lev[1][:20]}"
                          f"{' ...' if len(lev[1]) > 20 else ''} ({len(lev[1])} classes)")
print("cases checked:", len(report), " cases with an obstruction:", total_new)
json.dump(report, open(Path(__file__).resolve().parent / "t1_padic.json", "w"), indent=1)
