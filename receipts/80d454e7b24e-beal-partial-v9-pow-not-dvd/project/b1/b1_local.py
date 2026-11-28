"""B1, part 1: local (Sophie Germain type) constraints on Beal counterexamples, and the TNM model.

D(l; x, y, z): no units a, b, c mod the prime l with a^x + b^y = c^z (mod l). By Fermat's little theorem
a^x mod l depends only on a and gcd(x, l - 1): the x-th powers of units form the subgroup H_g of size (l-1)/g,
g = gcd(x, l - 1). So D depends on (l, gx, gy, gz), and D true means every solution of A^x + B^y = C^z has l | ABC.

TNM model: lambda = |H_x| |H_y| |H_z| / l (expected number of unit solutions if the three power sets behaved like
independent random sets); logistic regression P(D) = sigmoid(a + b log lambda), fitted on l < 200, tested on
200 < l < 1000.

Extended scan (prediction P2): ordered signatures A^x + B^y = C^z with x <= y, exponents in {3, 4} and odd primes
up to 31, primes l < 10^4.

Usage: python b1_local.py   (writes b1_local.json next to this file)
"""
import json
import math
import time
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent


def primes_upto(n):
    s = np.ones(n + 1, dtype=bool)
    s[:2] = False
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = False
    return [int(p) for p in np.nonzero(s)[0]]


_mask_cache = {}


def subgroup_mask(l, g):
    key = (l, g)
    m = _mask_cache.get(key)
    if m is None:
        m = np.zeros(l, dtype=bool)
        for a in range(1, l):
            m[pow(a, g, l)] = True
        _mask_cache[key] = m
    return m


def D(l, gx, gy, gz):
    """True if no units a, b, c with a^gx-type + b^gy-type = c^gz-type, i.e. (H_gx + H_gy) ∩ H_gz = ∅."""
    if 1 in (gx, gy, gz) and l > 3:
        # a full unit group on one side: H + h covers every residue except h; never empty unless tiny cases
        pass
    Hx, Hy, Hz = subgroup_mask(l, gx), subgroup_mask(l, gy), subgroup_mask(l, gz)
    ys = np.nonzero(Hy)[0]
    for a in np.nonzero(Hx)[0]:
        if Hz[(a + ys) % l].any():
            return False
    return True


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def lam(l, gx, gy, gz):
    return ((l - 1) / gx) * ((l - 1) / gy) * ((l - 1) / gz) / l


def tnm_data(ps):
    rows = []
    for l in ps:
        if l < 5:
            continue
        ds = divisors(l - 1)
        for gx in ds:
            for gy in ds:
                if gy < gx:
                    continue                       # symmetric in x, y
                for gz in ds:
                    rows.append((l, gx, gy, gz, math.log(lam(l, gx, gy, gz)), D(l, gx, gy, gz)))
    return rows


def fit_logistic(xs, ys, iters=4000, lr=0.5):
    a, b = 0.0, 0.0
    x = np.array(xs)
    y = np.array(ys, dtype=float)
    w = np.where(y == 1, 0.5 / max(y.mean(), 1e-9), 0.5 / max(1 - y.mean(), 1e-9))   # balanced weights
    for _ in range(iters):
        p = 1 / (1 + np.exp(-(a + b * x)))
        g = w * (p - y)
        a -= lr * g.mean()
        b -= lr * (g * x).mean()
    return a, b


def evaluate(a, b, rows):
    x = np.array([r[4] for r in rows])
    y = np.array([r[5] for r in rows], dtype=bool)
    pred = (a + b * x) > 0
    tpr = (pred & y).sum() / max(y.sum(), 1)
    tnr = (~pred & ~y).sum() / max((~y).sum(), 1)
    order = np.argsort(-(a + b * x))
    ys = y[order]
    pos, neg = ys.sum(), (~ys).sum()
    auc = float(((~ys).cumsum()[ys] if pos else np.array([0])).sum()) if False else None
    # AUC by ranks
    ranks = np.empty(len(x))
    ranks[np.argsort(a + b * x)] = np.arange(1, len(x) + 1)
    auc = (ranks[y].sum() - pos * (pos + 1) / 2) / (pos * neg) if pos and neg else None
    return {"n": int(len(y)), "positives": int(y.sum()), "balanced_accuracy": float((tpr + tnr) / 2),
            "tpr": float(tpr), "tnr": float(tnr), "auc": None if auc is None else float(auc)}


def scan_signatures(exps, lmax):
    ps = [p for p in primes_upto(lmax) if p >= 3]
    out = []
    for i, x in enumerate(exps):
        for y in exps[i:]:
            for z in exps:
                hits = []
                for l in ps:
                    gx, gy, gz = math.gcd(x, l - 1), math.gcd(y, l - 1), math.gcd(z, l - 1)
                    if gz == 1 or (gx == 1 and gy == 1):
                        continue                       # H_z = all units, or both left sides full: never D
                    if D(l, gx, gy, gz):
                        hits.append(l)
                out.append({"sig": [x, y, z], "primes": hits})
    return out


def main():
    t0 = time.time()
    small = [p for p in primes_upto(200) if p >= 5]
    large = [p for p in primes_upto(1000) if p > 200]
    tr = tnm_data(small)
    te = tnm_data(large)
    a, b = fit_logistic([r[4] for r in tr], [r[5] for r in tr])
    res = {"tnm_model": {"a": a, "b": b, "threshold_lambda": math.exp(-a / b) if b else None,
                         "train": evaluate(a, b, tr), "test": evaluate(a, b, te)},
           "seconds_model": round(time.time() - t0, 1)}
    print(json.dumps(res, indent=1))
    t1 = time.time()
    exps = [3, 4, 5, 7, 11, 13, 17, 19, 23, 29, 31]
    scan = scan_signatures(exps, 10_000)
    res["scan"] = {"exponents": exps, "lmax": 10_000, "signatures": len(scan),
                   "with_constraint": [s for s in scan if s["primes"]],
                   "seconds": round(time.time() - t1, 1)}
    # check prediction P2: constraint only if x = y = z, or z = 4 and 4 in {x, y}
    bad = [s for s in scan if s["primes"] and not (s["sig"][0] == s["sig"][1] == s["sig"][2]
                                                    or (s["sig"][2] == 4 and 4 in s["sig"][:2]))]
    res["scan"]["P2_violations"] = bad
    (HERE / "b1_local.json").write_text(json.dumps(res, indent=1), encoding="utf-8")
    print(json.dumps({k: v for k, v in res["scan"].items() if k != "with_constraint"}, indent=1))
    for s in res["scan"]["with_constraint"]:
        print(s["sig"], s["primes"][:15], len(s["primes"]))


if __name__ == "__main__":
    main()
