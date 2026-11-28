"""T2: root numbers of the Mordell curves E_k: Y^2 = X^3 + k, k = s*b^r, attached to (3,4,p) with p = 6m + r.

1. Parity: (-1)^rank against the root number for every curve whose rank interval [r_lo, r_hi] is known.
2. Closed formula (Theorem 12.4): w(E_k) = -W2(k) W3(k) prod_{p >= 5, p | k} w_p,
     w_p = (-1/p) if v_p(k) is odd, (-3/p) if v_p(k) = 2, 4 mod 6, 1 if v_p(k) = 0 mod 6,
   with W2, W3 the local root numbers at 2 and 3, which depend only on the class of k in Q_p^*/Q_p^*6
   (tables from PARI on 1728 representatives, t2_local.txt).  Checked against ellrootno on all curves.
3. Specialisation to b coprime to 6:  w = eta_{s,r}(b mod 72) * chi(b),
     chi(b) = prod_{p >= 5, v_p(b) = 2, 4 mod 6} (p/3).
4. Is rank 0 local?  Mutual information between the rank (0 or 2, among curves with w = +1) and b mod m, against a
   permutation baseline; then a logic network on local features with held-out b.
Single-threaded.
"""
import json
import math
import os
import sys
from collections import Counter, defaultdict
from pathlib import Path

os.environ.setdefault("OMP_NUM_THREADS", "1")
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from b1_logic import logic_fit  # noqa: E402


def vp(n, p):
    n = abs(n)
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def factor(n):
    f, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def leg(a, p):
    t = pow(a % p, (p - 1) // 2, p)
    return -1 if t == p - 1 else t


def cls2(k):
    v = vp(k, 2)
    return (v % 6, (k // 2 ** v) % 8)


def cls3(k):
    v = vp(k, 3)
    return (v % 6, (k // 3 ** v) % 9)


# ---- local tables at 2 and 3 -------------------------------------------------------------------------------
W2, W3, clash = {}, {}, 0
for line in open(HERE / "t2_local.txt"):
    k, w2, w3 = map(int, line.split())
    for T, key, val in ((W2, cls2(k), w2), (W3, cls3(k), w3)):
        if key in T and T[key] != val:
            clash += 1
        T[key] = val
print(f"local tables: {len(W2)} classes at 2, {len(W3)} classes at 3, inconsistencies {clash}")


def w_formula(k, fb, r):
    """root number from the closed formula; fb = factorisation of b, k = s*b^r."""
    w = -W2[cls2(k)] * W3[cls3(k)]
    for p, e in fb.items():
        if p < 5:
            continue
        a = (r * e) % 6
        if a % 2 == 1:
            w *= leg(-1, p)
        elif a in (2, 4):
            w *= leg(-3, p)
    return w


def chi(fb):
    c = 1
    for p, e in fb.items():
        if p >= 5 and e % 6 in (2, 4):
            c *= 1 if p % 3 == 1 else -1
    return c


def jac_m1(b0):
    return 1 if b0 % 4 == 1 else -1


# ---- load curves ---------------------------------------------------------------------------------------------
rows = []
for fn in ("t2_root31.txt", "t2_root29.txt", "t2_root23.txt"):
    for line in open(HERE / fn):
        p, b, s, k, lo, hi, w = map(int, line.split())
        rows.append(dict(p=p, b=b, s=s, k=k, lo=lo, hi=hi, w=w, r=p % 6))
print("curves:", len(rows))

# 1. parity
par = Counter()
for R in rows:
    if R["lo"] == R["hi"]:
        par["determined, agree" if (-1) ** R["lo"] == R["w"] else "determined, DISAGREE"] += 1
    else:
        par["interval, same parity as w" if (-1) ** R["lo"] == R["w"] and (R["hi"] - R["lo"]) % 2 == 0
            else "interval, DISAGREE"] += 1
print("parity:", dict(par))

# 2. closed formula
bad = 0
for R in rows:
    assert R["k"] == R["s"] * R["b"] ** R["r"]
    R["fb"] = factor(R["b"])
    if w_formula(R["k"], R["fb"], R["r"]) != R["w"]:
        bad += 1
print(f"closed formula vs ellrootno: {len(rows) - bad} agree, {bad} disagree")

# 3. eta table for b coprime to 6, and its minimal period
eta = {}
for s in (1, -1):
    for r in (1, 5):
        for b in range(1, 72):
            if math.gcd(b, 6) == 1:
                k = s * b ** r
                eta[(s, r, b)] = -W2[cls2(k)] * W3[cls3(k)] * jac_m1(b)
periods = {}
for s in (1, -1):
    for r in (1, 5):
        for d in sorted(x for x in range(1, 73) if 72 % x == 0):
            ok = all(eta[(s, r, b)] == eta[(s, r, b2)] for b in range(1, 72) for b2 in range(1, 72)
                     if math.gcd(b, 6) == 1 and math.gcd(b2, 6) == 1 and (b - b2) % d == 0)
            if ok:
                periods[(s, r)] = d
                break
        plus = [b for b in range(1, 72) if math.gcd(b, 6) == 1 and eta[(s, r, b)] == 1]
        d = periods[(s, r)]
        plus_d = sorted({b % d for b in plus})
        print(f"eta(s={s:+d}, r={r}): minimal period {d}; eta = +1 for b mod {d} in {plus_d}")
# check eta * chi on the data (b coprime to 6)
bad3 = sum(1 for R in rows if math.gcd(R["b"], 6) == 1
           and eta[(R["s"], R["r"], R["b"] % 72)] * chi(R["fb"]) != R["w"])
n3 = sum(1 for R in rows if math.gcd(R["b"], 6) == 1)
print(f"eta(b mod 72) * chi(b) on the {n3} curves with b coprime to 6: {n3 - bad3} agree")
# non-periodicity witness
for b1, b2 in ((289, 361), (25, 97 ** 2)):
    for s in (1, -1):
        k1, k2 = s * b1 ** 5, s * b2 ** 5
        print(f"  witness b={b1}, b={b2} (both = {b1 % 72} mod 72), s={s:+d}, r=5: "
              f"w = {w_formula(k1, factor(b1), 5)}, {w_formula(k2, factor(b2), 5)}")

# fraction of b <= 20000 with w = +1, by the formula, per (s, r)
frac = {}
for s in (1, -1):
    for r in (1, 5):
        frac[f"{s},{r}"] = sum(1 for b in range(2, 20001) if w_formula(s * b ** r, factor(b), r) == 1) / 19999
print("fraction of b <= 20000 with w = +1:", {k_: round(v, 4) for k_, v in frac.items()})


# 4. is rank 0 local?
def mi(pairs):
    n = len(pairs)
    joint = Counter(pairs)
    kx = Counter(a for a, _ in pairs)
    ky = Counter(y for _, y in pairs)
    return sum(c / n * math.log((c / n) / ((kx[a] / n) * (ky[y] / n))) for (a, y), c in joint.items())


def entropy(labels):
    n = len(labels)
    return -sum(c / n * math.log(c / n) for c in Counter(labels).values())


out = {"parity": dict(par), "formula_disagree": bad, "eta_periods": {f"{s},{r}": d for (s, r), d in periods.items()},
       "eta_plus": {f"{s},{r}": sorted({b % periods[(s, r)] for b in range(1, 72)
                                         if math.gcd(b, 6) == 1 and eta[(s, r, b)] == 1})
                    for s in (1, -1) for r in (1, 5)}}

fam = [R for R in rows if R["p"] == 23]
# (a) root number against local features
wl = [R["w"] for R in fam]
print(f"\np=23 family: H(w) = {entropy(wl):.4f} nats")
cop = [R for R in fam if math.gcd(R["b"], 6) == 1]
print(f"  b coprime to 6: H(w) = {entropy([R['w'] for R in cop]):.4f}, "
      f"MI(w; b mod 72, s) = {mi([((R['b'] % 72, R['s']), R['w']) for R in cop]):.4f}, "
      f"MI(w; b mod 72, s, chi) = {mi([((R['b'] % 72, R['s'], chi(R['fb'])), R['w']) for R in cop]):.4f}")
# (b) rank among w = +1, determined
lab = [R for R in fam if R["w"] == 1 and R["lo"] == R["hi"]]
y = [int(R["lo"] == 2) for R in lab]
print(f"  w = +1 with determined rank: {len(lab)} curves, rank 2 in {sum(y)}; H = {entropy(y):.5f} nats")
rng = np.random.default_rng(1)
feats = {"b mod 8": lambda R: R["b"] % 8, "b mod 9": lambda R: R["b"] % 9, "b mod 72": lambda R: R["b"] % 72,
         "chi": lambda R: chi(R["fb"]), "sign": lambda R: R["s"]}
for l in (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
    feats[f"b mod {l}"] = (lambda l: (lambda R: R["b"] % l))(l)
feats["omega(b)"] = lambda R: len(R["fb"])
feats["#p|b, p=1 mod 3"] = lambda R: sum(1 for p in R["fb"] if p % 3 == 1)
mi_rank = {}
for name, f in feats.items():
    a = [f(R) for R in lab]
    real = mi(list(zip(a, y)))
    null = []
    for _ in range(40):
        yy = rng.permutation(y)
        null.append(mi(list(zip(a, yy))))
    null = np.array(null)
    z = (real - null.mean()) / (null.std() + 1e-12)
    mi_rank[name] = dict(mi=real, null_mean=float(null.mean()), null_max=float(null.max()), z=float(z))
    print(f"    MI(rank; {name:18s}) = {real:.5f}  null mean {null.mean():.5f} max {null.max():.5f}  z = {z:5.1f}")
out["mi_rank"] = mi_rank

# the global features, for contrast: b a square or a cube (torsion on E_k)
for name, f in (("b square", lambda R: int(math.isqrt(R["b"]) ** 2 == R["b"])),
                ("b cube", lambda R: int(round(R["b"] ** (1 / 3)) ** 3 == R["b"]))):
    c = Counter((f(R), yy) for R, yy in zip(lab, y))
    print(f"    {name}: rank-2 rate {c[(1, 1)]}/{c[(1, 1)] + c[(1, 0)]} vs {c[(0, 1)]}/{c[(0, 1)] + c[(0, 0)]}")
    out[name] = {k_: v for k_, v in ((str(kk), vv) for kk, vv in c.items())}

# rank 0 and rank 2 inside each local class (s, b mod 72, chi), b coprime to 6
cells = defaultdict(lambda: [0, 0])
for R, yy in zip(lab, y):
    if math.gcd(R["b"], 6) == 1:
        cells[(R["s"], R["b"] % 72, chi(R["fb"]))][yy] += 1
both = sum(1 for v in cells.values() if v[0] and v[1])
print(f"  local classes (s, b mod 72, chi) with w = +1: {len(cells)}; containing both rank 0 and rank 2: {both}")
out["cells"] = dict(total=len(cells), both=both)


# (c) logic network on local features, held-out b
def lf(R):
    v = [int(R["b"] % 8 == i) for i in range(8)] + [int(R["b"] % 9 == i) for i in range(9)]
    for l in (5, 7, 13):
        v += [int(R["b"] % l == i) for i in range(l)]
    v += [int(chi(R["fb"]) == 1), int(R["s"] == 1)]
    return v


tr = [(lf(R), yy) for R, yy in zip(lab, y) if R["b"] <= 6720]
te = [(lf(R), yy) for R, yy in zip(lab, y) if R["b"] > 6720]
Xtr = np.array([a for a, _ in tr], dtype=np.float64)
ytr = np.array([b for _, b in tr], dtype=np.int64)
Xte = np.array([a for a, _ in te], dtype=np.float64)
yte = np.array([b for _, b in te], dtype=np.int64)
pos = np.nonzero(ytr == 1)[0]
reps = max(1, (len(ytr) - len(pos)) // max(1, len(pos)))
Xb = np.concatenate([Xtr] + [Xtr[pos]] * reps)
yb = np.concatenate([ytr] + [ytr[pos]] * reps)


def bal(pred, yv):
    tpr = (pred[yv == 1] == 1).mean() if (yv == 1).any() else float("nan")
    tnr = (pred[yv == 0] == 0).mean()
    return 0.5 * (tpr + tnr), tpr, tnr


net = []
for seed in range(5):
    predict, _ = logic_fit(Xb, yb, seed, L=4, W=96, steps=6000, batch=64)
    btr = bal(predict(Xtr), ytr)
    bte = bal(predict(Xte), yte)
    net.append(dict(seed=seed, train_bal=btr[0], test_bal=bte[0], test_tpr=bte[1], test_tnr=bte[2]))
    print(f"  logic net seed {seed}: balanced accuracy train {btr[0]:.3f}, test {bte[0]:.3f} "
          f"(rank-2 recall {bte[1]:.3f}, rank-0 recall {bte[2]:.3f})")
out["logic_net"] = net
json.dump(out, open(HERE / "t2_analysis.json", "w"), indent=1, default=str)
print("saved t2_analysis.json")
