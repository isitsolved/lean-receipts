"""E175 (D37): regula r w oknach (m, m + m^theta], theta = E175_P/E175_Q, w arytmetyce przedzialowej na [lo0, hi_end]
(log10 m) przedzialami o ilorazie q (ostatni przyciety do hi_end). Rachunek: check_richert_iv z E145 (Richert, tryb 2)
z podmianami theta_iv (X >= m^theta/2 - 1 i L z oknem m^theta) oraz, dla z >= Q0 = 1e7, z czesciami e173_cloud/r7_big
(scisle komorki E172 dla q >= Q0, E2 <= 2/(z - 1)); dla z < Q0 r7_big niczego nie zmienia (cells_setup zwraca None,
e2_iv_any wola e2_iv z E145). Przedzial [lo, hi] sprawdzany w calosci (okno z dolnego konca, granice sita z gornego).
Pary (a, b): lista kandydatow; biore pierwsza, a gdy W_lo < prog (domyslnie 0.01), probuje kolejnych i zapisuje najlepsza.
Uzycie: E175_P=3 E175_Q=5 theta_grid_iv.py r lo0 hi_end q "a:b,a:b,..." wynik.json [czesc n] [prog]"""
import json, math, os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, "..", "e173_cloud"))
_A = list(sys.argv); sys.argv = ["x"]
import theta_iv as TH          # najpierw podmiany okna
import r7_big as B             # potem komorki q >= Q0 i E2 dla z >= Q0 (ten sam modul richert_iv)
sys.argv = _A
RI = TH.RI
assert B.RI is RI

r, lo0, hi_end, q = int(_A[1]), float(_A[2]), float(_A[3]), float(_A[4])
pairs = [tuple(float(v) for v in s.split(":")) for s in _A[5].split(",")]
out = _A[6]
part, npart = (int(_A[7]), int(_A[8])) if len(_A) > 8 else (0, 1)
thr = float(_A[9]) if len(_A) > 9 else 0.01

los = [lo0]
while los[-1] * q < hi_end * (1 - 1e-12):
    los.append(los[-1] * q)
edges = los + [hi_end]
ivs = list(zip(edges[:-1], edges[1:]))
assert ivs[0][0] == lo0 and ivs[-1][1] == hi_end and all(ivs[k][1] == ivs[k + 1][0] for k in range(len(ivs) - 1))

res = []; t0 = time.time()
for k in range(part, len(ivs), npart):
    lo, hi = ivs[k]; t1 = time.time(); best = None; tried = []
    for (a, b) in pairs:
        try:
            c = RI.check_richert_iv(r, a, b, lo, hi)
        except Exception as e:
            tried.append([a, b, "blad: %s" % e]); continue
        w = c.get("W_lo", -1e9) if c.get("ok") is not None else -1e9
        tried.append([a, b, w if "W_lo" in c else c.get("why")])
        if "W_lo" in c and (best is None or c["W_lo"] > best["W_lo"]):
            best = {"a": a, "b": b, **c}
        if best is not None and best["W_lo"] >= thr:
            break
    row = {"k": k, "log10m_lo": lo, "log10m_hi": hi, "tried": tried, "sec": round(time.time() - t1, 2)}
    row.update(best if best is not None else {"ok": False, "W_lo": -1e9})
    res.append(row)
    print(k, round(lo, 4), round(hi, 4), "W_lo=%.6f a=%s b=%s %.1fs" % (row["W_lo"], row.get("a"), row.get("b"), row["sec"]), flush=True)
    json.dump({"r": r, "theta": [TH.P, TH.Q], "q": q, "lo0": lo0, "hi_end": hi_end, "pairs": pairs, "n_przedzialow": len(ivs),
               "env": {k_: os.environ.get(k_) for k_ in ("E172_RC", "E172_BMAX", "E172_LG", "E173_LCACHE")}, "rows": res},
              open(out, "w"), indent=1, default=float)
print("razem %.0fs" % (time.time() - t0))
