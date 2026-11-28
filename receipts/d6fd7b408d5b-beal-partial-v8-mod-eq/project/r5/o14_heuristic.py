"""O14: heuristic expected number of primitive solutions in each remaining signature.

Model: the values n = A^x + B^y (A, B >= 1) have counting function ~ c X^(1/x+1/y) with
c = Gamma(1+1/x) Gamma(1+1/y) / Gamma(1+1/x+1/y); a value of size t is a z-th power with probability ~ t^(1/z-1)/z.
Hence the expected number of solutions with C^z in [X0, X1] is
   E = S * c (1/x+1/y)/z * (X0^(s-1) - X1^(s-1)) / (1 - s),   s = 1/x + 1/y + 1/z,
where S collects the local (singular series) and coprimality factors.  We compute S from local densities at primes
l <= 50 (the ratio of the l-adic density of primitive solutions to the naive one) and report E above the searched
range (X0 = searched bound, X1 = infinity) and in the range 10^6 .. searched bound.
"""
import math


def gamma_c(x, y):
    return math.gamma(1 + 1 / x) * math.gamma(1 + 1 / y) / math.gamma(1 + 1 / x + 1 / y)


def local_factor(x, y, z, l):
    """ratio: E[#C with C^z = A^x + B^y mod l, primitive] over pairs (A, B) not both 0, divided by the same average for
    a random residue, which is 1.
    Primitive: (A, B, C) not two of them divisible by l."""
    zp = {}
    for c in range(l):
        zp.setdefault(pow(c, z, l), []).append(c)
    hits = tot = 0
    for a in range(l):
        for b in range(l):
            if a % l == 0 and b % l == 0:
                continue
            tot += 1
            n = (pow(a, x, l) + pow(b, y, l)) % l
            for c in zp.get(n, []):
                if (a == 0) + (b == 0) + (c == 0) <= 1:
                    hits += 1
    # E over pairs of #{C : C^z = A^x + B^y, primitive}, divided by the same average for a random residue (= 1)
    return hits / tot


def primes(n):
    return [p for p in range(2, n + 1) if all(p % q for q in range(2, int(p ** 0.5) + 1))]


searched = {(3, 4, 13): 50, (3, 4, 17): 48, (3, 4, 19): 48, (3, 4, 23): 48, (3, 5, 7): 42, (3, 5, 11): 50}
print(f"{'order':>12} {'s':>7} {'S (l<=50)':>10} {'E above searched':>18} {'E in 10^6..searched':>20}")
for sig, L0 in searched.items():
    a, b, c = sig
    for (x, y, z) in [(a, b, c), (a, c, b), (b, c, a)]:
        s = 1 / x + 1 / y + 1 / z
        S = 1.0
        for l in primes(50):
            S *= local_factor(x, y, z, l)
        coef = S * gamma_c(x, y) * (1 / x + 1 / y) / z / (1 - s)
        e_above = coef * 10 ** (L0 * (s - 1))
        e_below = coef * (10 ** (6 * (s - 1)) - 10 ** (L0 * (s - 1)))
        print(f"{str((x, y, z)):>12} {s:7.4f} {S:10.3f} {e_above:18.3e} {e_below:20.3e}")
