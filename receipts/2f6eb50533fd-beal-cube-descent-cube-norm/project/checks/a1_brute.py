"""Sanity check of Theorem A: search A^3 = B^4 + b^n, gcd(B, b) = 1, for b <= 300, n in {3, 5, 7}, B <= 20000."""
import math, sys
F = set(int(x) for x in open("a1_F.txt").read().strip().strip("[]").split(","))
def icbrt(N):
    a = round(N ** (1 / 3))
    for c in (a - 1, a, a + 1):
        if c ** 3 == N:
            return c
    return None
hitsF, hitsOther = [], []
for b in range(2, 301):
    for n in (3, 5, 7):
        bn = b ** n
        for B in range(1, 20001):
            if math.gcd(B, b) != 1:
                continue
            A = icbrt(B ** 4 + bn)
            if A is not None:
                (hitsF if b in F else hitsOther).append((A, B, b, n))
print("solutions with b in F:", hitsF)
print("solutions with b outside F (first 20):", hitsOther[:20], "total", len(hitsOther))
