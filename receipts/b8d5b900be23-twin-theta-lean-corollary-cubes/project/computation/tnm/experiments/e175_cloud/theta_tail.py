"""E175 (D37): ogon dla okien (m, m + m^theta], theta = E175_P/E175_Q. Jedno oszacowanie dla wszystkich m >= m*.

Dwa warianty gornego U (S_dol, reszty i E2 jak E173 D1c: tail_rig_g, czyli tail_iv_r z E145 bez czesci float64, z rho dla
X >= m^theta/2 - 1 z theta_iv.load_tail):
  selberg  U z gornego sita Selberga na poziomie D = X^theta2 (tail_iv_r.U_tail_iv_r, jak dla r = 7);
  ls       U z arytmetycznego wielkiego sita (jak upper_ls_iv w E145 dla skonczonych przedzialow, E126):
           S(A_p, z) <= 2(N + Q^2)/G_z(Q), N <= X'/p + 1 wyrazow w kazdej z dwoch progresji mod 2p, X' = floor(l)/2 >= X,
           Q^2 = eps X/p, wiec S(A_p, z)/(X' V(z)) <= (2/p) c_p/(G_z(Q) V(z)), c_p = 1 + eps + (p + 1/2)/X.
           Dla wszystkich m >= m* (ln z = L >= L*, p = z^t, X = z^rho, rho rosnie z m, ln eps < 0):
             poziom ln(eps X)/ln z = rho + ln(eps)/L >= rho_lo + ln(eps)/L* = th_ls (G_z rosnie z poziomem),
             p/X = e^{(t - rho) L} <= e^{(t_j+1 - rho_lo) L*}, 1/(2X) <= e^{-rho_lo L*}/2,
           G_z(Q) V(z) z dolu: tail_rig_g.gv_dp_rig(t_j+1, th_ls) - MARG (te same tablice A/C co Selberg, w przedzialach);
           Q^2 >= 1 dla p < y wymaga th_ls > t_y (sprawdzane). Reszty Selberga dla U (rem z U_tail_iv_r) nie sa
           potrzebne i nie wchodza do W (zapisuje je tylko dla porownania); E2 z U_tail_iv_r i warunek rem_y (malenie
           e^{(t_y - rho) L}/V(z) w m, potrzebny dla E2) zostaja, rem_D tez sprawdzam (zawsze spelniony).
Iloraz komorek rozkladu C (tail_rig_g.build_C_rig, E173: 1.02) z E175_TRC; E175_TCONV=1: G V z dolu przez splot A i C
(gv_conv_rig) zamiast iloczynu P(A < u) P(C < L - u), w S i w U.
Uzycie: E175_P=3 E175_Q=5 [E175_TRC=1.005] theta_tail.py r a b log10m* wynik.json [selberg|ls]"""
import json, math, os, sys, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
r, a, b, lm, out = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4]), sys.argv[5]
mode = sys.argv[6] if len(sys.argv) > 6 else "ls"
_A = list(sys.argv); sys.argv = ["x"]
import theta_iv as TH
TR = TH.load_tail()
sys.argv = _A
import tail_rig_g as TRG                    # E175_TRC: iloraz komorek rozkladu C w ogonie (E173: 1.02)
TRG.RC = float(os.environ.get("E175_TRC", TRG.RC))
from iv import IV, iexp, ilog, ilog1p, isum, dn, up, INF
TGm, TI, R = TR.TGm, TR.TI, TR.R
CONV = os.environ.get("E175_TCONV", "0") == "1"


def gv_conv_rig(t_hi, thrho, tau, cdfs, NBt, Fc, tb):
    """E175_TCONV=1: P(A + C < L) przez splot zamiast iloczynu (tail_rig_g.gv_dp_rig bierze max_k P(A < u_k) P(C < L - u_k)).
    A, C niezalezne, A >= 0; c_k: dolne P(C < L - u_k) (te same tablice i indeksy co gv_dp_rig), poprawione na nierosnace;
    P(A + C < L) >= sum_k P(A in [u_{k-1}, u_k)) c_k = sum_{k=1..K} P(A < u_k)(c_k - c_{k+1}) (Abel, u_0 = 0, c_{K+1} = 0),
    wspolczynniki c_k - c_{k+1} >= 0, wiec P(A < u_k) mozna zastapic dolnym z Chernoffa (jak w gv_dp_rig). Wynik >= gv_dp_rig."""
    L = float(dn(dn(float(thrho) - float(t_hi)) * 0.5))
    if L <= 0: return 0.0
    i = int(np.searchsorted(tau, t_hi, side="left")) if t_hi > tb else 0
    i = min(i, len(tau) - 1)
    us = np.linspace(0, L, 401)[1:]
    cu_lo = dn(TRG.CC[:, None] * us[None, :])
    arg_hi = up(np.asarray(Fc, float)[:, None] - cu_lo)
    ex_hi = iexp(IV(np.minimum(arg_hi, 0.0))).hi
    pA_lo = np.maximum(dn(1.0 - np.min(ex_hi, axis=0)), 0.0)
    x = dn(L - us)
    k = np.ceil(x / TRG.HT * (1 - 1e-12)).astype(np.int64) - 1
    k = np.minimum(k, NBt - 1)
    pC = np.where(k < 0, 0.0, cdfs[i][np.maximum(k, 0)])
    pC = np.minimum.accumulate(pC)                                         # nierosnace w k (dolne oszacowania zostaja dolnymi)
    dc = IV(pC) - IV(np.concatenate([pC[1:], [0.0]]))
    dc_lo = np.maximum(dc.lo, 0.0)
    return float(max(isum(IV(pA_lo) * IV(dc_lo)).lo, 0.0))


if CONV:
    TGm.gv_dp = gv_conv_rig
LN2, LN10, ETA, MARG, LQ0f = TR.LN2, TR.LN10, TR.ETA, TR.MARG, TR.LQ0f
EPSS = (3e-4, 1e-3, 3e-3)
TH1S = (0.97, 0.98, 0.99, 0.995)
TH2_REM = 0.985


def rho_iv(Lstar):
    ell = IV(float(a)) * IV(Lstar) - LN2                                   # ln m przy ln z = L*
    lnX = IV(TH.THETA_LO) * ell - LN2 + ilog1p(IV(-2.0) * iexp(-(IV(TH.THETA_LO) * ell)))
    return IV(float(a)) * lnX / (LN2 + ell)


def U_tail_ls(eps, Lstar, ratio=1.002):
    rho = rho_iv(Lstar); rho_lo = float(rho.lo)
    ty = float(up(up((IV(2.0 * a) / IV(b)).hi)))                          # t_y >= 2a/b jak w U_tail_iv_r
    if not float((IV(2.0 * a) / IV(ty)).hi) <= b: return {"U": INF, "why": "regula r"}
    LI = IV(Lstar)
    th_ls = float((IV(rho_lo) + ilog(IV(eps)) / LI).lo)
    if th_ls <= ty: return {"U": INF, "why": "Q^2 < 1 dla p blisko y"}
    tb = LQ0f / Lstar
    Fc = np.array([TGm.chernoff_F(c, tb, Lstar) for c in TGm.CC]); Fc = Fc + 1e-9 * np.abs(Fc) + 1e-12
    tauC, cdfs, NBt = TGm.build_C(Lstar, tb, th_ls / 2 + 0.01)
    th_in = th_ls - 1e-9
    n = int(math.ceil(math.log(ty) / math.log(ratio)))
    t = ratio ** np.arange(n + 1); t[-1] = ty; t = np.minimum(t, ty)
    lnt = ilog(IV(t))
    half_over_X = IV(0.5) * iexp(-(IV(rho_lo) * LI))
    U = IV(0.0); gmin = 1.0; cmax = 0.0
    for j in range(n):
        g = TGm.gv_dp(float(t[j + 1]), th_in, tauC, cdfs, NBt, Fc, tb) - MARG
        if g <= 0: return {"U": INF, "why": "brak G przy t = %.4f" % t[j + 1]}
        gmin = min(gmin, g)
        c = IV(1.0) + IV(eps) + iexp((IV(float(t[j + 1])) - IV(rho_lo)) * LI) + half_over_X
        c = IV(float(c.hi)); cmax = max(cmax, float(c.hi))
        wR = max(float((IV(1.0) - IV(float(t[j])) / IV(ty)).hi), 0.0)
        w = IV(wR) * IV(2.0) * c / IV(g)
        La = IV(float(t[j])) * LI; Lb = IV(float(t[j + 1])) * LI
        dl = IV(float(lnt.hi[j + 1])) - IV(float(lnt.lo[j]))
        e = IV(ETA) / (La * La * La) + IV(ETA) / (Lb * Lb * Lb) + IV(ETA) * (IV(1.0) + IV(1.0) / La) * dl / (La * La)
        U = U + IV(float((w * (dl + e)).hi))
    return {"U": float(U.hi), "eps": eps, "th_ls": th_ls, "rho_lo": rho_lo, "ty": ty, "g_min": gmin, "c_max": cmax, "cells": n}


def cv(x):
    if isinstance(x, dict): return {str(k): cv(v) for k, v in x.items()}
    if isinstance(x, (list, tuple)): return [cv(v) for v in x]
    if isinstance(x, np.ndarray): return x.tolist()
    if isinstance(x, (np.floating, np.integer, np.bool_)): return x.item()
    return x


t0 = time.time()
if mode == "selberg":
    res = cv(TR.tail_iv_r(r, a, b, lm))
else:
    Lstar = float(((IV(lm) * LN10 + LN2) / IV(float(a))).lo)               # jak tail_iv_r
    Lam = r + 1 - b
    lows = {}
    best_low = None
    for th1 in TH1S:
        lo = TI.tail(a - 1, th1, lm)
        lows[th1] = lo.get("val_lo") if lo.get("ok") else lo.get("why")
        if lo.get("ok") and (best_low is None or lo["val_lo"] > best_low[0]): best_low = (lo["val_lo"], th1)
    sel = TR.U_tail_iv_r(a, b, TH2_REM, Lstar)                              # rem, E2 i warunki monotonicznosci
    ups = {}; best = None
    for eps in EPSS:
        u = U_tail_ls(eps, Lstar)
        ups[eps] = u.get("U")
        if best_low is None or not math.isfinite(u["U"]) or not all(sel["mono"].values()): continue
        # wielkie sito nie ma reszt, wiec rem (reszty Selberga dla U) pomijam; E2 i jego monotonicznosc (rem_y) zostaja
        Wl = float((IV(best_low[0]) - (IV(u["U"]) + IV(sel["E2"])) / IV(float(Lam))).lo)
        if best is None or Wl > best["W_lo"]:
            best = {"W_lo": Wl, "S_low": best_low[0], "theta1": best_low[1], **u}
    res = {"ok": False, "why": "nic nie przechodzi"} if best is None else dict(best, ok=bool(best["W_lo"] > 0))
    res.update(r=r, a=a, b=b, Lam=Lam, log10m_star=lm, Lstar=Lstar, lows=lows, ups=ups, U_selberg=sel.get("U"),
               rem=sel.get("rem"), E2=sel.get("E2"), mono=sel.get("mono"), theta2_rem=TH2_REM)
    res = cv(res)
res.update(mode=mode, theta=[TH.P, TH.Q], theta_lo=TH.THETA_LO, theta_hi=TH.THETA_HI, tail_RC=TRG.RC, tail_conv=CONV, sec=round(time.time() - t0, 1))
print(json.dumps({k: v for k, v in res.items() if k not in ("lows", "ups")}, indent=1), flush=True)
json.dump(res, open(out, "w"), indent=1)
