"""E175 (D37): wyrazy nu >= 2 (E2) z wielkiego sita zamiast trywialnego |A_{p^nu}| (float, do skanu; po theta_win).

W regule Richerta E2 = sum_{z<=p<y} w_p sum_{nu>=2} S(A_{p^nu}, z)/(X' V(z)), A_{p^nu} = {n w A: p^nu | n(n+2)}.
Dotad (E119/E142, tryb 2 w E145): S(A_{p^nu}, z) <= |A_{p^nu}| <= 2X'/p^nu + 3, czyli wyraz (2/p^nu + 3/X)/V(z).
Przy malym z (male m) 1/V(z) jest duze i E2 dominuje (np. 0,43 przy 1e15 dla r = 6, okno m^0,6).
Teraz dla p < Q0: A_{p^nu} to dwie progresje mod 2p^nu (p nieparzyste, p >= z), w kazdej N <= X'/p^nu + 1 wyrazow, sito
liczbami q < z wyklucza 2 klasy mod q (2p^nu odwracalne mod q), wiec wielkie sito jak dla A_p w E126:
  S(A_{p^nu}, z)/(X' V(z)) <= (2/p^nu) c / (G_z(Q) V(z)),  Q^2 = max(eps X/p^nu, 1),  c = 1 + (p^nu Q^2 + p^nu + 1/2)/X,
i biore minimum z wyrazem trywialnym. p >= Q0 jak dotad (sumy wazone z ls_weighted.e2_exact)."""
import math, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import theta_win as TW
LW, LR, W, E = TW.LW, TW.LR, TW.W, TW.E
WG = LW.WG
INF = math.inf


def gv_float(lnxi, sg, Gr, Fz):
    lnT = np.min(-sg[:, None] * lnxi[None, :] + Gr[:, None], axis=0)
    gv = -np.expm1(np.minimum(lnT, 0.0))
    if Fz is not None: gv = np.maximum(gv, Fz(lnxi))
    return gv


def e2_ls(lnz, lny, lnX, lnVz_low, lnm_hi):
    lnN = W.Lwin(lnm_hi) / 2 + 1e-12
    invV = math.exp(-lnVz_low)
    tot = 0.0; triv_tot = 0.0
    if lnz < E.LQ0:
        sg, Gr, tau, Pi = W.rankin_sums(lnz)
        Fz = WG.Fz_fun(lnz)
        iz = int(np.searchsorted(E.qr, math.exp(lnz))); iy = int(np.searchsorted(E.qr, math.exp(min(lny, E.LQ0))))
        lp = E.lnq[iz:iy]; wv = np.maximum(1 - lp / lny, 0.0)
        nu = 2
        while iy > iz:
            lpn = nu * lp; ok = lpn <= lnN
            if not np.any(ok): break
            lq = lpn[ok]; w = wv[ok]
            triv = (2 * np.exp(-lq) + 3 * math.exp(-lnX)) * invV
            best = triv.copy()
            for eps in LR.EPS:
                lnQ2 = np.maximum(math.log(eps) + lnX - lq, 0.0)
                c = 1 + np.exp(lnQ2 + lq - lnX) + np.exp(lq - lnX) + 0.5 * math.exp(-lnX)
                gv = gv_float(0.5 * lnQ2, sg, Gr, Fz)
                with np.errstate(divide="ignore", over="ignore"):
                    best = np.minimum(best, np.where(gv > 0, 2 * np.exp(-lq) * c / np.maximum(gv, 1e-300), INF))
            tot += float(np.sum(w * best)); triv_tot += float(np.sum(w * triv))
            nu += 1
    big = 0.0
    if lny > E.LQ0:
        s = max(lnz, E.LQ0)
        if s > E.LQ0: s -= 1e-9
        cnt = 0.0; nu = 2
        while lnN / nu > s:
            lnY = min(lny, lnN / nu + 1e-9)
            if lnY > s: cnt += LW._cell_sum(s, lnY, lny, True)
            nu += 1
        big = (2 / (E.Q0 - 1) if lnz < E.LQ0 else 2 / math.expm1(min(lnz, 700))) * invV + 3 * cnt * math.exp(-lnX) * invV
    return tot + big, triv_tot + big


def richert_ls(r, a, b, lnm_lo, lnm_hi):
    lnz = (E.LN2 + lnm_hi) / a
    L = W.Lwin(lnm_hi)
    lny = L / b
    Lam = r + 1 - b
    if Lam <= 0 or lny <= lnz: return None
    S, lnX, lnVz = LW.lower(lnz, lnm_lo, lnm_hi)
    lp, t, cells = LW.upper_ls(lnz, lny, lnX)
    U = float(np.sum((1 - lp / lny) * t))
    if cells is not None:
        La, Lb, u, lo, up = cells
        U += LW.abel_upper((1 - La / lny) * u, lo, up)
    e2, e2_triv = e2_ls(lnz, lny, lnX, lnVz, lnm_hi)
    e2_old = LW.e2_terms(lnz, lny, lnX, lnVz, lnm_hi)
    return {"W": S - (U + e2) / Lam, "W_triv": S - (U + e2_triv) / Lam, "W_old": S - (U + e2_old) / Lam,
            "S": S, "U": U, "E2": e2, "E2_triv": e2_triv, "E2_old": e2_old, "r": r, "Lam": Lam, "a": a, "b": b,
            "lnz": lnz, "lny": lny}


if __name__ == "__main__":
    import json, time
    r, out, pts = int(sys.argv[1]), sys.argv[2], [float(x) for x in sys.argv[3:]]
    LN10 = math.log(10)
    AS = [4.0, 5.0, 6.0, 7.0, 8.0, 9.0, 10.0, 11.0, 12.0, 14.0, 16.0, 18.0]
    BS = [round(2.0 + 0.25 * i, 3) for i in range(21)]
    res = {"r": r, "theta": TW.THETA, "punkty": []}
    for lm in pts:
        t0 = time.time(); best = None; grid = []
        for a in AS:
            for b in BS:
                if r + 1 - b <= 0: continue
                try:
                    c = richert_ls(r, a, b, lm * LN10, (lm + 0.25) * LN10)
                except Exception as e:
                    continue
                if c is None or not math.isfinite(c["W"]): continue
                grid.append([a, b, c["W"], c["W_old"]])
                if best is None or c["W"] > best["W"]: best = c
        res["punkty"].append({"log10m": lm, "best": best, "grid": grid, "sec": round(time.time() - t0, 1)})
        print("r=%d theta=%.3f log10m=%g W=%.5f (E2 trywialne wazone %.5f, E2 stare %.5f) S=%.4f U=%.4f E2=%.4g/%.4g/%.4g a=%s b=%s %.0fs"
              % (r, TW.THETA, lm, best["W"], best["W_triv"], best["W_old"], best["S"], best["U"], best["E2"], best["E2_triv"],
                 best["E2_old"], best["a"], best["b"], time.time() - t0), flush=True)
        json.dump(res, open(out, "w"), indent=1, default=float)
