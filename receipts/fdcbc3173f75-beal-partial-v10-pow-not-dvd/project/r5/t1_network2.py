"""T1, part 2 (second attempt): feature selection by mutual information, then an exact logic network.

Step 1. For each prime l <= 43, the mutual information between the label and (b mod l, p, sign), on b <= 10000.
Step 2. A logic network on the selected inputs only (one-hot b mod l*, one-hot p, sign bit), trained on b <= 10000
        and tested on 10000 < b <= 20000.  The exact circuit is then turned into a truth table over its inputs.
Single-threaded numpy.
"""
import json
import math
import os
import sys
from collections import Counter
from pathlib import Path

os.environ.setdefault("OMP_NUM_THREADS", "1")
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from b1_logic import logic_fit  # noqa: E402
from t1_local import exceptional, primes  # noqa: E402

PS = [13, 17, 19, 23]
EXC = {(l, s): set(exceptional(l, s)) for l in primes(47) if l > 3 for s in (1, -1)}


def label(b, p, s):
    return int(any(pow(b, p, l) in EXC[(l, s)] for l in primes(47) if l > 3))


rows = [(b, p, s, label(b, p, s)) for b in range(2, 10001) for p in PS for s in (1, -1)]


def mi(key):
    n = len(rows)
    joint = Counter((key(r), r[3]) for r in rows)
    kx = Counter(key(r) for r in rows)
    ky = Counter(r[3] for r in rows)
    return sum(c / n * math.log((c / n) / ((kx[a] / n) * (ky[y] / n))) for (a, y), c in joint.items())


base = mi(lambda r: (r[1], r[2]))
print(f"MI(label; p, sign) = {base:.5f} nats")
scores = []
for l in primes(43):
    v = mi(lambda r, l=l: (r[0] % l, r[1], r[2])) - base
    scores.append((v, l))
    print(f"  extra MI from b mod {l:2d}: {v:.5f} nats")
best_l = max(scores)[1]
print("selected modulus:", best_l)


def feats(b, p, s):
    return [int(b % best_l == r) for r in range(best_l)] + [int(p == q) for q in PS] + [int(s == 1)]


def data(lo, hi):
    X, y = [], []
    for b in range(lo, hi + 1):
        for p in PS:
            for s in (1, -1):
                X.append(feats(b, p, s))
                y.append(label(b, p, s))
    return np.array(X, dtype=np.float64), np.array(y, dtype=np.int64)


Xtr, ytr = data(2, 10000)
Xte, yte = data(10001, 20000)
# the inputs take only 13*4*2 = 104 distinct values: train on those patterns, positives repeated to balance
uniq = {}
for x, yv in zip(Xtr, ytr):
    uniq[tuple(x)] = yv
U = np.array(list(uniq.keys()), dtype=np.float64)
Uy = np.array(list(uniq.values()), dtype=np.int64)
pos = np.nonzero(Uy == 1)[0]
reps = max(1, (len(Uy) - len(pos)) // max(1, len(pos)))
Xb = np.concatenate([U] + [U[pos]] * reps)
yb = np.concatenate([Uy] + [Uy[pos]] * reps)
print("distinct input patterns", len(Uy), "positive", len(pos))
result = None
for seed in range(40):
    predict, circuit = logic_fit(Xb, yb, seed, L=4, W=96, steps=6000, batch=64)
    a_tr, a_te = (predict(Xtr) == ytr).mean(), (predict(Xte) == yte).mean()
    print(f"seed {seed}: train {a_tr:.6f} test {a_te:.6f}")
    if a_tr == 1.0 and a_te == 1.0:
        result = (seed, predict, circuit)
        break
if result:
    seed, predict, circuit = result
    # truth table of the circuit over all (b mod l*, p, sign): which combinations are flagged
    flagged = []
    for r in range(best_l):
        for p in PS:
            for s in (1, -1):
                x = np.array([feats(r if r > 1 else r + best_l, p, s)], dtype=np.float64)
                if predict(x)[0] == 1:
                    flagged.append((p, "+" if s == 1 else "-", r))
    print("exact circuit found (seed", seed, "); it flags:", flagged)
    json.dump({"selected_modulus": best_l, "seed": seed, "flagged": flagged, "circuit": circuit,
               "mi": {str(l): v for v, l in scores}}, open(HERE / "t1_network2.json", "w"), indent=1)
else:
    print("no exact circuit in 40 seeds")
