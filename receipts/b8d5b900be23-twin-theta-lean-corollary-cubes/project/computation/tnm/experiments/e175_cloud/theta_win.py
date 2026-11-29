"""E175 (D37): okna (m, m + m^theta] w rachunku float E126/E134 (ls_weighted.richert: Selberg z DP / wielkie sito w S,
wielkie sito w U, wagi Richerta, E2).

Rachunek dla okna sqrt(m)/4 zalezy od dlugosci okna tylko przez
  X   = liczba nieparzystych n w oknie (ls_rule.evaluate_ls: lnX = 0.5 ln m - ln 8 + ln(1 - 4/sqrt m)),
  L   = ln((m + l)(m + l + 2)) z gory (weighted_rig.Lwin), od ktorego zalezy y = e^(L/b) i liczba poteg w E2.
Tu: X >= m^theta/2 - 1, wiec lnX = theta ln m - ln 2 + ln(1 - 2 m^-theta); L = 2 ln m + 2 ln(1 + m^(theta-1) + 2/m).
evaluate_ls podmieniam przez kopie jej kodu z jedna zmieniona linia (lnX), Lwin przez wersje z theta; reszta bez zmian.
theta z E175_THETA (domyslnie 0.6). Import: import theta_win as TW; TW.LW.richert(r, a, b, lnm_lo, lnm_hi)."""
import inspect, math, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
THETA = float(os.environ.get("E175_THETA", "0.6"))
sys.path.insert(0, os.path.join(HERE, "..", "e126_cloud"))
_A = list(sys.argv); sys.argv = ["x"]
import ls_weighted as LW
sys.argv = _A
LR, W, E = LW.LR, LW.W, LW.E


def lnX_theta(lnm_lo):
    """ln X z dolu: co najmniej m^theta/2 - 1 nieparzystych n w (m, m + m^theta]."""
    return THETA * lnm_lo - E.LN2 + math.log1p(-2 * math.exp(-THETA * lnm_lo))


def Lwin_theta(lnm_hi):
    """ln((m + l)(m + l + 2)) z gory, l = m^theta."""
    return 2 * lnm_hi + 2 * math.log1p(math.exp((THETA - 1) * lnm_hi) + 2 * math.exp(-lnm_hi))


_OLD = "lnX = 0.5 * lnm_lo - E.LN8 + math.log1p(-4 * math.exp(-0.5 * lnm_lo))"
_src = inspect.getsource(LR.evaluate_ls)
assert _src.count(_OLD) == 1
LR._LNX_THETA = lnX_theta
exec(compile(_src.replace(_OLD, "lnX = _LNX_THETA(lnm_lo)"), LR.__file__, "exec"), LR.__dict__)
W.Lwin = Lwin_theta
LW._LOW.clear()
