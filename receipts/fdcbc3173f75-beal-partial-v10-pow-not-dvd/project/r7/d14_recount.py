"""Corrected count of d14_L1.txt (lines: b s k L(E,1)); PARI prints small values as '9.88 E-40' (two tokens).

Version 9 parsed only the first token and so read 9.88 E-40 as 9.88.  Here the exponent is kept.
"""
from pathlib import Path

HERE = Path(__file__).resolve().parent
src = HERE / "d14_L1.txt"
if not src.exists():
    src = HERE.parent / "r6" / "d14_L1.txt"
vals = []
for line in open(src, encoding="utf-8"):
    f = line.split()
    s = " ".join(f[3:]).replace(" E", "e").replace("E", "e")
    vals.append((int(f[0]), int(f[1]), float(s)))
zero = [v for v in vals if abs(v[2]) < 1e-20]
nonzero = [v for v in vals if abs(v[2]) >= 1e-20]
print("curves:", len(vals))
print("L(E,1) below 1e-20 (analytic rank >= 2):", len(zero))
print("L(E,1) nonzero:", len(nonzero), " smallest:", min(abs(v[2]) for v in nonzero))
print("b, s with L(E,1) = 0:", [(b, s) for b, s, _ in zero])
