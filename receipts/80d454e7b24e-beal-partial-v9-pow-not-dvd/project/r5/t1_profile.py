"""T1b / O13: local profile of a hypothetical primitive solution in each remaining signature.

For a signature A^x + B^y = C^z (one order), fix one variable V; the other two satisfy
  fix C:  A^x + B^y = K,  K = C^z;     fix A:  C^z - B^y = K,  K = A^x;     fix B:  C^z - A^x = K,  K = B^y.
For a prime l not dividing 6*x*y*z... (we treat every l > 3 the same way: a primitive solution mod l is a non-singular
point, because at most one variable is divisible by l, so it lifts by Hensel's lemma), local solvability of the
two-variable equation mod l is decided mod l.  By the Jacobi-sum bound the number of solutions is
l + O((d1-1)(d2-1) sqrt l) with d = gcd(exponent, l-1), so obstructions can only occur for
l <= ((d1-1)(d2-1))^2.  We test every prime 5 <= l <= that bound and report the residues of V mod l that are impossible.

Primitive mod l: if l | V, the other two must be units; otherwise not both of them divisible by l.
"""
import json
import math
from pathlib import Path


def primes(n):
    s = bytearray([1]) * (n + 1)
    s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


def forbidden_K(l, e1, e2, s2):
    """residues K mod l with no primitive solution of U^e1 + s2*W^e2 = K (U, W mod l)."""
    p1u = {pow(u, e1, l) for u in range(1, l)}
    p2u = {(s2 * pow(w, e2, l)) % l for w in range(1, l)}
    p1 = p1u | {0}
    p2 = p2u | {0}
    # K != 0: any (U, W) not both zero; K = 0: both units
    reach_nonzero = {(a + b) % l for a in p1 for b in p2} - set()
    reach_zero = {(a + b) % l for a in p1u for b in p2u}
    bad = []
    for K in range(l):
        if K == 0:
            if 0 not in reach_zero:
                bad.append(0)
        else:
            # exclude the pair (0, 0), which only gives K = 0 anyway
            if K not in reach_nonzero:
                bad.append(K)
    return bad


def profile(x, y, z):
    out = []
    # (fixed variable, its exponent, equation U^e1 + s*W^e2 = K)
    cases = [("C", z, x, y, +1), ("A", x, z, y, -1), ("B", y, z, x, -1)]
    for name, eV, e1, e2, s2 in cases:
        lim = 0
        for l in primes(5000)[2:]:
            d1, d2 = math.gcd(e1, l - 1), math.gcd(e2, l - 1)
            if l <= ((d1 - 1) * (d2 - 1)) ** 2:
                lim = max(lim, l)
        found = []
        for l in primes(max(lim, 5))[2:]:
            d1, d2 = math.gcd(e1, l - 1), math.gcd(e2, l - 1)
            if l > ((d1 - 1) * (d2 - 1)) ** 2:
                continue
            badK = forbidden_K(l, e1, e2, s2)
            if not badK:
                continue
            badV = sorted(v for v in range(l) if pow(v, eV, l) in badK)
            if badV:
                found.append((l, badV))
        out.append({"fixed": name, "equation": f"U^{e1} {'+' if s2 > 0 else '-'} W^{e2} = {name}^{eV}",
                    "max_l_tested": lim, "forbidden": found})
    return out


if __name__ == "__main__":
    sigs = [(3, 4, 13), (3, 4, 17), (3, 4, 19), (3, 4, 23), (3, 5, 7), (3, 5, 11)]
    res = {}
    for (a, b, c) in sigs:
        for (x, y, z) in [(a, b, c), (a, c, b), (b, c, a)]:
            pr = profile(x, y, z)
            res[f"{x},{y},{z}"] = pr
            print(f"A^{x} + B^{y} = C^{z}:")
            for item in pr:
                frac = 1.0
                for l, bad in item["forbidden"]:
                    frac *= 1 - len(bad) / l
                print(f"   fix {item['fixed']} ({item['equation']}), primes tested <= {item['max_l_tested']}: "
                      f"{[(l, bad) for l, bad in item['forbidden']]}  allowed fraction {frac:.4f}")
    json.dump(res, open(Path(__file__).resolve().parent / "t1_profile.json", "w"), indent=1)
