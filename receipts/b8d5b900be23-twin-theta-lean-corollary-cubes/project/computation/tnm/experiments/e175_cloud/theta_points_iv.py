"""E175 (D37): profil zapasu w arytmetyce przedzialowej: dla punktow x (log10 m) i par (a, b) liczy W_lo na waskim
przedziale [x, x (1 + d)] (rachunek jak theta_grid_iv: theta_iv + r7_big). Sluzy do wyboru par i szerokosci przedzialow.
Uzycie: E175_P=3 E175_Q=5 theta_points_iv.py r "x,x,..." "a:b,a:b,..." wynik.json [d]"""
import json, os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, "..", "e173_cloud"))
_A = list(sys.argv); sys.argv = ["x"]
import theta_iv as TH
import r7_big as B
sys.argv = _A
RI = TH.RI
r = int(_A[1]); xs = [float(v) for v in _A[2].split(",")]
pairs = [tuple(float(v) for v in s.split(":")) for s in _A[3].split(",")]
out = _A[4]; d = float(_A[5]) if len(_A) > 5 else 5e-4
res = []
for x in xs:
    row = {"x": x, "hi": x * (1 + d), "W": {}}; t0 = time.time()
    for (a, b) in pairs:
        try:
            c = RI.check_richert_iv(r, a, b, x, x * (1 + d))
            row["W"]["%g:%g" % (a, b)] = c.get("W_lo", c.get("why"))
        except Exception as e:
            row["W"]["%g:%g" % (a, b)] = "blad: %s" % e
    num = {k: v for k, v in row["W"].items() if isinstance(v, float)}
    best = max(num, key=num.get) if num else None
    row.update(best=best, W_best=num.get(best), sec=round(time.time() - t0, 1))
    res.append(row)
    print(x, "best", best, "W=%.6f" % num[best] if best else "-", " ".join("%s=%.4f" % (k, v) for k, v in sorted(num.items(), key=lambda kv: -kv[1])[:5]),
          "%.0fs" % row["sec"], flush=True)
    json.dump({"r": r, "theta": [TH.P, TH.Q], "d": d, "rows": res}, open(out, "w"), indent=1, default=float)
