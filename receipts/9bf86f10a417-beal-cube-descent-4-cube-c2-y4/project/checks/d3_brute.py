"""Sanity check for Theorems D and D2: B^4 - C^n = +-A^3 with gcd(B, C) = 1, A != 0, C in the families, n in {3,5,7},
B <= 20000.  (Covers both orders A^3 + B^4 = C^n and A^3 + C^n = B^4.)"""
import math
rd = lambda f: [int(x) for x in open(f).read().strip().strip("[]").split(",")]
FD2 = [c for c in rd("d3_FD2.txt") if c <= 300]
FD = [c for c in rd("d2_FD.txt") if c <= 300]
def icbrt(N):
    s = -1 if N < 0 else 1; N = abs(N); a = round(N ** (1 / 3))
    for c in (a - 1, a, a + 1):
        if c >= 0 and c ** 3 == N: return s * c
    return None
hits = []
for fam, ns, name in ((FD2, (3, 5, 7), "D2"), (FD, (5,), "D")):
    for C in fam:
        for n in ns:
            Cn = C ** n
            for B in range(1, 20001):
                if math.gcd(B, C) != 1: continue
                A = icbrt(B ** 4 - Cn)
                if A not in (None, 0): hits.append((name, C, n, B, A))
print("solutions found:", hits)
