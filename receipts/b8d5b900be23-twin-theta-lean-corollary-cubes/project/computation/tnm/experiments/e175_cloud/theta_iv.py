"""E175 (D37): okna (m, m + m^theta], theta = P/Q, w rachunku przedzialowym E145/E173 (check_richert_iv, ogon tail_iv_r).

Rachunek dla okna sqrt(m)/4 zalezy od dlugosci okna tylko przez
  X  (liczba nieparzystych n w oknie, z dolu): weighted_iv.lower_iv, a w ogonie rho = ln X / ln z w tail_iv_g.tail,
     tail_iv_w.U_tail_iv_w, tail_iv_r.U_tail_iv_r (i e117 tail_iv.tail);
  L  = ln((m + l)(m + l + 2)) z gory: weighted_iv.Lwin_hi (y = e^(L/b), liczba poteg w E2). Ogon uzywa
     ln(n(n+2)) < 2 ln(2m), co dziala dla kazdego l <= m - 2.
Tu X >= m^theta/2 - 1 (co najmniej tyle nieparzystych n w (m, m + l], l = m^theta >= 2), czyli
  ln X >= theta_lo ln m - ln 2 + ln(1 - 2 exp(-theta_lo ln m)),
  L    <= 2 ln m + 2 ln(1 + exp((theta_hi - 1) ln m) + 2 exp(-ln m)),
gdzie theta_lo <= P/Q <= theta_hi to sasiednie liczby float. Funkcje podmieniam przez kopie ich kodu ze zmienionym
wzorem (sprawdzam, ze stary wzor wystepuje dokladnie raz). Zmienne: E175_P, E175_Q (domyslnie 3/5).
Import PRZED innymi modulami rachunku: import theta_iv as TH; potem TH.RI.check_richert_iv(...) albo TH.tail_r(...)."""
import inspect, math, os, sys
from fractions import Fraction
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
P, Q = int(os.environ.get("E175_P", "3")), int(os.environ.get("E175_Q", "5"))
TH = Fraction(P, Q)
_f = float(TH)
THETA_LO = _f if Fraction(_f) <= TH else float(np.nextafter(_f, 0.0))
THETA_HI = _f if Fraction(_f) >= TH else float(np.nextafter(_f, 1.0))
assert Fraction(THETA_LO) <= TH <= Fraction(THETA_HI) and THETA_HI - THETA_LO <= 2.3e-16

sys.path.insert(0, os.path.join(HERE, "..", "e145_cloud"))
_A = list(sys.argv); sys.argv = ["x"]
import richert_iv as RI
sys.argv = _A
WI = RI.WI
from iv import IV, iexp, ilog, ilog1p

LN2 = WI.LN2


def Lwin_hi_theta(lnm_hi):
    m = IV(lnm_hi)
    return float((IV(2.0) * m + IV(2.0) * ilog1p(iexp(IV(THETA_HI - 1.0) * m) + IV(2.0) * iexp(-m))).hi)


def _patch(mod, fname, old, new):
    src = inspect.getsource(getattr(mod, fname))
    assert src.count(old) == 1, (mod.__name__, fname, src.count(old))
    exec(compile(src.replace(old, new), mod.__file__, "exec"), mod.__dict__)


WI.THETA_LO, WI.THETA_HI = THETA_LO, THETA_HI
_patch(WI, "lower_iv", "lnX = (IV(0.5) * lnm_lo - LN8 + ilog1p(IV(-4.0) * iexp(IV(-0.5) * lnm_lo))).lo",
       "lnX = (IV(THETA_LO) * lnm_lo - LN2 + ilog1p(IV(-2.0) * iexp(-(IV(THETA_LO) * lnm_lo)))).lo")
WI.Lwin_hi = Lwin_hi_theta

_RHO_OLD = "(IV(0.5) * ell - LN8 + ilog1p(IV(-4.0) * iexp(IV(-0.5) * ell)))"
_RHO_NEW = "(IV(THETA_LO) * ell - LN2 + ilog1p(IV(-2.0) * iexp(-(IV(THETA_LO) * ell))))"
_TAIL_READY = False


def load_tail():
    """Ogon jak E173 D1c: e173_cloud/tail_rig_g (tail_iv_r z E145, chernoff_F/build_C/gv_dp w przedzialach), z rho dla
    okna m^theta w tail_iv_r.U_tail_iv_r i tail_iv_g.tail (jedyne funkcje ogona, ktore licza rho). Zwraca tail_iv_r."""
    global _TAIL_READY
    if not _TAIL_READY:
        sys.path.insert(0, os.path.join(HERE, "..", "e173_cloud"))
        _B = list(sys.argv); sys.argv = ["x"]
        import tail_rig_g
        sys.argv = _B
        TR = tail_rig_g.TR7
        for mod, fn in ((TR, "U_tail_iv_r"), (TR.TI, "tail")):
            mod.THETA_LO = THETA_LO
            _patch(mod, fn, _RHO_OLD, _RHO_NEW)
        _TAIL_READY = True
    import tail_iv_r as TR
    return TR
