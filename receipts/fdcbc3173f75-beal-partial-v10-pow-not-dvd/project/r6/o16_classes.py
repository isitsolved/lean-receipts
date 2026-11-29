"""O16: where would a counterexample be most likely?  Local density of solutions per residue class.

For an order A^x + B^y = C^z and a prime l, the expected number of solutions with C in a given class c mod l is
proportional to the local density  delta_l(c) = N_l(c) / l,  N_l(c) = #{(a, b) mod l : a^x + b^y = c^z, primitive}.
delta_l averages to 1 over the classes of C.  The product over l <= 60 of max_c delta_l(c) bounds how much more
likely the best combination of classes is than average; min (over allowed classes) gives the least likely one.
Same for the variables A and B (fixing A: C^z - B^y = a^x).
"""
import math


def primes(n):
    return [p for p in range(2, n + 1) if all(p % q for q in range(2, int(p ** 0.5) + 1))]


def densities(l, eV, e1, e2, s):
    cnt = {}
    p1 = [pow(u, e1, l) for u in range(l)]
    p2 = [pow(w, e2, l) for w in range(l)]
    from collections import Counter
    c2 = Counter(p2)
    out = []
    for v in range(l):
        K = pow(v, eV, l)
        n = 0
        for u in range(l):
            t = ((K - p1[u]) * s) % l          # W^e2 = s*(K - U^e1)
            for w in range(l):
                if p2[w] == t:
                    # primitivity: not two of (u, w, v) divisible by l
                    if (u % l == 0) + (w % l == 0) + (v % l == 0) <= 1:
                        n += 1
        out.append(n / l)
    mean = sum(out) / l
    return [d / mean for d in out]


sigs = [(3, 4, 13), (3, 4, 17), (3, 4, 19), (3, 4, 23), (3, 5, 7), (3, 5, 11)]
print(f"{'order':>12} {'var':>3} {'best class / average':>22} {'worst allowed / average':>24}")
for (a, b, c) in sigs:
    for (x, y, z) in [(a, b, c), (a, c, b), (b, c, a)]:
        for name, eV, e1, e2, s in (("C", z, x, y, 1), ("A", x, z, y, -1), ("B", y, z, x, -1)):
            hi = lo = 1.0
            for l in primes(60):
                d = densities(l, eV, e1, e2, s)
                allowed = [v for v in d if v > 0]
                hi *= max(d)
                lo *= min(allowed)
            print(f"{str((x, y, z)):>12} {name:>3} {hi:22.3f} {lo:24.3f}")
