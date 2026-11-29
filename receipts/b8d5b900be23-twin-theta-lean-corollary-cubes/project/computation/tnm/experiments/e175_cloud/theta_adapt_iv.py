"""E175 (D37): regula r w oknach (m, m + m^theta] w arytmetyce przedzialowej na [lo0, hi_end] (log10 m), przedzialy
dobierane adaptacyjnie. Rachunek jak theta_grid_iv.py (theta_iv + r7_big, check_richert_iv z E145); przedzial
[lo, hi] sprawdzany w calosci (okno z dolnego konca, granice sita z gornego), wiec kazdy zapisany wiersz z W_lo > 0
dowodzi reguly dla wszystkich m w [10^lo, 10^hi]. Adaptacja dotyczy tylko wyboru przedzialow i par (a, b).
Krok: hi = lo e^s. Para startowa (a0, b0), potem wspinaczka po siatce a +- da, b +- db (najwyzej NCLIMB krokow),
gdy W_lo < wmin, a co E175_NEXPLORE (6) przyjetych przedzialow takze przy W_lo >= wmin. Sukces (W_lo >= wmin): zapis, nastepne s = min(max(s/2, min(2s, 0.8 (W_lo + K s - wmin)/K)), s_max),
K = 1.5 (szacowany spadek W na jednostke s). Porazka: s/2 (ponizej s_min: zapis porazki i STOP).
Uzycie: E175_P=3 E175_Q=5 theta_adapt_iv.py r lo0 hi_end a0 b0 wynik.json [s0 s_max wmin s_min da db]"""
import json, math, os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, "..", "e173_cloud"))
_A = list(sys.argv); sys.argv = ["x"]
import theta_iv as TH          # najpierw podmiany okna
import r7_big as B             # potem komorki q >= Q0 i E2 dla z >= Q0
sys.argv = _A
RI = TH.RI
assert B.RI is RI

r, lo0, hi_end = int(_A[1]), float(_A[2]), float(_A[3])
a0, b0 = float(_A[4]), float(_A[5])
out = _A[6]
s0 = float(_A[7]) if len(_A) > 7 else 0.01
s_max = float(_A[8]) if len(_A) > 8 else 0.08
wmin = float(_A[9]) if len(_A) > 9 else 0.003
s_min = float(_A[10]) if len(_A) > 10 else 1e-4
da = float(_A[11]) if len(_A) > 11 else 1.0
db = float(_A[12]) if len(_A) > 12 else 0.125
K, NCLIMB = 1.5, 3
NEXPLORE = int(os.environ.get("E175_NEXPLORE", "6"))   # co tyle przyjetych przedzialow wspinaczka takze przy W_lo >= wmin
cache = {}


def evalp(a, b, lo, hi):
    key = (a, b, lo, hi)
    if key in cache: return cache[key]
    try:
        c = RI.check_richert_iv(r, a, b, lo, hi)
        v = c if "W_lo" in c else None
    except Exception as e:
        v = None
    cache[key] = v
    return v


def try_interval(lo, hi, a, b, force=False):
    tried = []; nev = 0
    c = evalp(a, b, lo, hi); nev += 1
    best = dict(c, a=a, b=b) if c else None
    tried.append([a, b, c["W_lo"] if c else None])
    for _ in range(NCLIMB):
        if best is not None and best["W_lo"] >= wmin and not force: break
        ca, cb = (best["a"], best["b"]) if best else (a, b)
        improved = False
        for (na, nb) in ((ca + da, cb), (ca - da, cb), (ca, cb + db), (ca, cb - db)):
            if na < 2 or nb <= 1.0 or nb >= r + 1: continue
            c = evalp(na, nb, lo, hi); nev += 1
            tried.append([na, nb, c["W_lo"] if c else None])
            if c and (best is None or c["W_lo"] > best["W_lo"]):
                best = dict(c, a=na, b=nb); improved = True
        if not improved: break
    return best, tried, nev


rows, fails = [], []
lo, s, a, b = lo0, s0, a0, b0
t0 = time.time(); nev_tot = 0
while lo < hi_end:
    hi = min(lo * math.exp(s), hi_end)
    if hi_end - hi < 1e-9 * hi_end: hi = hi_end
    t1 = time.time()
    best, tried, nev = try_interval(lo, hi, a, b, force=(len(rows) % NEXPLORE == 0)); nev_tot += nev
    if best is not None and best["W_lo"] >= wmin:
        rows.append({"k": len(rows), "log10m_lo": lo, "log10m_hi": hi, "s": s, "tried": tried, "sec": round(time.time() - t1, 2), **best})
        print(len(rows) - 1, round(lo, 5), round(hi, 5), "W_lo=%.6f a=%s b=%s s=%.5f ew=%d %.1fs" % (best["W_lo"], best["a"], best["b"], s, nev, time.time() - t1), flush=True)
        a, b = best["a"], best["b"]
        s_new = 0.8 * (best["W_lo"] + K * s - wmin) / K
        s = min(max(s / 2, min(2 * s, s_new)), s_max)
        lo = hi
    else:
        fails.append({"log10m_lo": lo, "log10m_hi": hi, "s": s, "tried": tried})
        print("odrzucone", round(lo, 5), round(hi, 5), "W_best=%s s=%.5f ew=%d" % (best["W_lo"] if best else None, s, nev), flush=True)
        if best is not None: a, b = best["a"], best["b"]
        s /= 2
        if s < s_min:
            print("STOP: s < s_min przy lo = %r" % lo, flush=True)
            break
    json.dump({"r": r, "theta": [TH.P, TH.Q], "lo0": lo0, "hi_end": hi_end, "start_ab": [a0, b0], "wmin": wmin, "s0": s0,
               "s_max": s_max, "s_min": s_min, "da": da, "db": db, "done": lo >= hi_end, "lo_reached": lo, "n_eval": nev_tot,
               "sec": round(time.time() - t0, 1), "env": {k_: os.environ.get(k_) for k_ in ("E172_RC", "E172_BMAX", "E172_LG", "E173_LCACHE")},
               "rows": rows, "odrzucone": fails}, open(out, "w"), indent=1, default=float)
print("koniec: lo=%r hi_end=%r przedzialy=%d odrzucone=%d ewaluacje=%d %.0fs" % (lo, hi_end, len(rows), len(fails), nev_tot, time.time() - t0), flush=True)
