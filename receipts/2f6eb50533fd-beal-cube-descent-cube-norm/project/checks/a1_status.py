"""Status of {3,4,23} after Theorem A (paper on A^3 = B^4 + C^n, §4).

Inputs (from the series bundle, beal-partial-v10.zip): r5/t2_root23.txt (all 26,880 curves with 2-descent ranks),
r7/c1_L23.txt (certified L-values), r4/d11_cert23_all.txt, r6/d13_r1.txt, r6/d13_r2.txt (certified curves), and here
a1_F.txt (the family F) and d17_r1.txt (the Heegner run, if present).
"""
import sys
from pathlib import Path

H = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(".")
F = set(int(x) for x in (H / "a1_F.txt").read_text().strip().strip("[]").split(","))


def cert_lines(fn):
    out = set()
    p = H / fn
    if not p.exists():
        return out
    for line in open(p):
        f = line.split()
        if "solutions" in f and f[f.index("solutions") + 1] == "0":
            out.add((int(f[1]), int(f[2])))
    return out


ruled = set()
for line in open(H / "t2_root23.txt"):
    f = line.split()
    if f[4] == "0" and f[5] == "0":
        ruled.add((int(f[1]), int(f[2])))
for line in open(H / "c1_L23.txt"):
    f = line.split()
    if f[-1] == "certified":
        ruled.add((int(f[1]), int(f[2])))
for fn in ("d11_cert23_all.txt", "d13_r1.txt", "d13_r2.txt"):
    ruled |= cert_lines(fn)
heeg = cert_lines("d17_r1.txt") - ruled
allc = [(int(l.split()[1]), int(l.split()[2])) for l in open(H / "t2_root23.txt")]
openc = [c for c in allc if c not in ruled]
thmA = [c for c in openc if c[1] == -1 and c[0] in F]
rest = [c for c in openc if c not in heeg and not (c[1] == -1 and c[0] in F)]
print("curves", len(allc), "ruled out in version 10", len(ruled), "open", len(openc))
print("open with minus sign", sum(1 for c in openc if c[1] == -1), "; removed by Theorem A", len(thmA))
print("Heegner run, new", len(heeg), "; also covered by Theorem A", len(heeg & set(thmA)))
print("open after Theorem A and the Heegner run", len(rest), "; minus", sum(1 for c in rest if c[1] == -1),
      "; plus", sum(1 for c in rest if c[1] == 1))
