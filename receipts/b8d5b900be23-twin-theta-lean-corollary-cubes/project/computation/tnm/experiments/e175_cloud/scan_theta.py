"""E175 (D37), krok 1 (float): najlepsze W = S - (U + E2)/Lam dla reguly r w oknach (m, m + m^theta] po siatce (a, b),
w kilku punktach log10 m. theta z E175_THETA (theta_win.py). Ustawienia tablic komorek jak w E134/E142:
E121_BMAX=720 E121_LG=3000 E121_TELE=1 E121_RC=1.01.
Uzycie: scan_theta.py r wynik.json log10m [log10m ...]"""
import json, math, os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
r, out, pts = int(sys.argv[1]), sys.argv[2], [float(x) for x in sys.argv[3:]]
import theta_win as TW
LN10 = math.log(10)
AS = [10.0, 12.0, 14.0, 16.0, 18.0, 20.0, 24.0, 28.0]
BS = [round(2.0 + 0.25 * i, 3) for i in range(17)]          # 2.0 .. 6.0
res = {"r": r, "theta": TW.THETA, "env": {k: os.environ.get(k) for k in ("E121_BMAX", "E121_LG", "E121_TELE", "E121_RC")},
       "punkty": []}
for lm in pts:
    t0 = time.time(); best = None; grid = []
    for a in AS:
        for b in BS:
            if r + 1 - b <= 0: continue
            try:
                c = TW.LW.richert(r, a, b, lm * LN10, (lm + 0.25) * LN10)
            except Exception as e:
                continue
            if c is None or not math.isfinite(c["W"]): continue
            grid.append([a, b, c["W"]])
            if best is None or c["W"] > best["W"]:
                best = {k: c[k] for k in ("W", "S", "U", "E2", "a", "b", "Lam", "lnz", "lny")}
    res["punkty"].append({"log10m": lm, "best": best, "grid": grid, "sec": round(time.time() - t0, 1)})
    print("r=%d theta=%.3f log10m=%g best W=%s a=%s b=%s %.0fs" % (r, TW.THETA, lm, "%.5f" % best["W"] if best else "-",
          best and best["a"], best and best["b"], time.time() - t0), flush=True)
    json.dump(res, open(out, "w"), indent=1, default=float)
