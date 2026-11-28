"""B1, part 2: a logic network (Petersen et al. 2022 gates, as in E35/E36) learns the local rule D(l; x, y, z).

Inputs: for each exponent residue e in Z/(l-1) (x, y, z in turn) the bits [d | e] for every divisor d > 1 of l - 1
(e = 0 stands for exponents divisible by l - 1). Label: D(l; e_x, e_y, e_z) from b1_local.D. Two protocols:
"all" (train on every residue triple, check exactness everywhere) and "half" (random half, test on the other half).
Exact circuits are written to b1_circuits.json and turned into Lean by b1_lean.py.

The gate code (COEF, TT, scatter, op_bit_vec, logic_fit) is copied from tnm/experiments/e35_logic_net.py and
tnm/experiments/e36_problems.py (same algorithm, same hyperparameters: 4 layers of 64 gates, 3000 steps, Adam).

Usage: python b1_logic.py
"""
import json
import math
from pathlib import Path

import numpy as np

import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from b1_local import D

HERE = Path(__file__).resolve().parent

COEF = np.array([
    [0, 0, 0, 0], [0, 0, 0, 1], [0, 1, 0, -1], [0, 1, 0, 0],
    [0, 0, 1, -1], [0, 0, 1, 0], [0, 1, 1, -2], [0, 1, 1, -1],
    [1, -1, -1, 1], [1, -1, -1, 2], [1, 0, -1, 0], [1, 0, -1, 1],
    [1, -1, 0, 0], [1, -1, 0, 1], [1, 0, 0, -1], [1, 0, 0, 0]], dtype=np.float64)
TT = [sum(int(c[0] + c[1] * a + c[2] * b + c[3] * a * b) << (2 * a + b) for a in (0, 1) for b in (0, 1))
      for c in COEF]


def scatter(g, idx, width):
    order = np.argsort(idx, kind="stable")
    si = idx[order]
    starts = np.r_[0, np.nonzero(np.diff(si))[0] + 1]
    out = np.zeros((g.shape[0], width))
    out[:, si[starts]] = np.add.reduceat(g[:, order], starts, axis=1)
    return out


def op_bit_vec(ops, a, b):
    tt = np.array(TT, dtype=np.int64)[ops]
    return (tt[None, :] >> (2 * a + b)) & 1


def logic_fit(Xtr, ytr, seed, L=4, W=64, steps=3000, lr=0.05, tau=4.0, batch=64):
    rng = np.random.default_rng(seed)
    bits = Xtr.shape[1]
    widths = [bits] + [W] * L
    ia = [rng.integers(0, widths[i], W) for i in range(L)]
    ib = [rng.integers(0, widths[i], W) for i in range(L)]
    O = [rng.normal(0, 1, (W, 16)) for _ in range(L)]
    m = [np.zeros_like(o) for o in O]
    s = [np.zeros_like(o) for o in O]
    for t in range(1, steps + 1):
        idx = rng.choice(len(Xtr), min(batch, len(Xtr)), replace=False)
        x, y = Xtr[idx], ytr[idx]
        acts, cache = [x], []
        for i in range(L):
            e = np.exp(O[i] - O[i].max(axis=1, keepdims=True))
            sm = e / e.sum(axis=1, keepdims=True)
            C = sm @ COEF
            a, b = acts[-1][:, ia[i]], acts[-1][:, ib[i]]
            out = C[:, 0] + C[:, 1] * a + C[:, 2] * b + C[:, 3] * a * b
            cache.append((sm, C, a, b))
            acts.append(out)
        last = acts[-1]
        logit = (last[:, W // 2:].sum(1) - last[:, :W // 2].sum(1)) / tau
        pr = 1 / (1 + np.exp(-logit))
        g = (pr - y) / len(y) / tau
        gl = np.concatenate([-np.repeat(g[:, None], W // 2, 1), np.repeat(g[:, None], W - W // 2, 1)], 1)
        for i in reversed(range(L)):
            sm, C, a, b = cache[i]
            gC = np.stack([gl.sum(0), (gl * a).sum(0), (gl * b).sum(0), (gl * a * b).sum(0)], 1)
            gsm = gC @ COEF.T
            gO = sm * (gsm - (gsm * sm).sum(1, keepdims=True))
            ga = gl * (C[:, 1] + C[:, 3] * b)
            gb = gl * (C[:, 2] + C[:, 3] * a)
            gl = scatter(ga, ia[i], widths[i]) + scatter(gb, ib[i], widths[i])
            m[i] = 0.9 * m[i] + 0.1 * gO
            s[i] = 0.999 * s[i] + 0.001 * gO * gO
            O[i] -= lr * (m[i] / (1 - 0.9 ** t)) / (np.sqrt(s[i] / (1 - 0.999 ** t)) + 1e-8)
    ops = [o.argmax(1) for o in O]

    def predict(X):
        a = X.astype(np.int64)
        for i in range(L):
            a = op_bit_vec(ops[i], a[:, ia[i]], a[:, ib[i]])
        return ((a[:, W // 2:].sum(1) - a[:, :W // 2].sum(1)) > 0).astype(np.int64)

    circuit = {"L": L, "W": W, "ia": [v.tolist() for v in ia], "ib": [v.tolist() for v in ib],
               "ops": [v.tolist() for v in ops]}
    return predict, circuit


def features(l, e):
    return [1 if e % d == 0 else 0 for d in range(2, l) if (l - 1) % d == 0]


def dataset(l):
    triples, X, y = [], [], []
    n = l - 1
    for ex in range(n):
        for ey in range(n):
            for ez in range(n):
                triples.append((ex, ey, ez))
                X.append(features(l, ex) + features(l, ey) + features(l, ez))
                y.append(1 if D(l, math.gcd(ex, n), math.gcd(ey, n), math.gcd(ez, n)) else 0)
    return triples, np.array(X, dtype=np.float64), np.array(y, dtype=np.float64)


def main():
    out = {"TT": TT, "primes": {}}
    for l in (5, 7, 13):
        triples, X, y = dataset(l)
        rec = {"domain": len(triples), "positives": int(y.sum()), "bits": int(X.shape[1]), "all": [], "half": []}
        for sd in range(10):
            pred, circ = logic_fit(X, y, sd)
            exact = bool((pred(X) == y).all())
            rec["all"].append({"seed": sd, "exact": exact, "acc": float((pred(X) == y).mean()),
                               "circuit": circ if exact else None})
            rng = np.random.default_rng(1000 + sd)
            perm = rng.permutation(len(y))
            tr, te = perm[: len(y) // 2], perm[len(y) // 2:]
            p2, _ = logic_fit(X[tr], y[tr], 1000 + sd)
            rec["half"].append({"seed": 1000 + sd, "train_acc": float((p2(X[tr]) == y[tr]).mean()),
                                "test_acc": float((p2(X[te]) == y[te]).mean()),
                                "all_acc": float((p2(X) == y).mean())})
        rec["exact_seeds"] = sum(r["exact"] for r in rec["all"])
        rec["mean_test_acc_half"] = float(np.mean([r["test_acc"] for r in rec["half"]]))
        rec["positive_triples"] = [list(t) for t, v in zip(triples, y) if v == 1]
        out["primes"][str(l)] = rec
        print(l, "domain", len(triples), "positives", int(y.sum()), "exact", rec["exact_seeds"], "/10",
              "half test acc", round(rec["mean_test_acc_half"], 4))
    (HERE / "b1_circuits.json").write_text(json.dumps(out), encoding="utf-8")


if __name__ == "__main__":
    main()
