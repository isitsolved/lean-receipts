"""After the test (not in the predictions): l = 13 with longer training (20000 steps) and wider layers."""
import json, sys
sys.path.insert(0, ".")
import numpy as np
from b1_logic import dataset, logic_fit
triples, X, y = dataset(13)
res = []
for W in (64, 128):
    for sd in range(4):
        pred, circ = logic_fit(X, y, 500 + sd, W=W, steps=20000)
        ok = bool((pred(X) == y).all())
        res.append({"W": W, "seed": 500 + sd, "exact": ok, "acc": float((pred(X) == y).mean()), "circuit": circ if ok else None})
        print(W, 500 + sd, ok, res[-1]["acc"], flush=True)
open("b1_logic13_long.json", "w").write(json.dumps(res))
