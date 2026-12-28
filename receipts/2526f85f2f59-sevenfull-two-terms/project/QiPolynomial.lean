import QiArc

/-!
# Algebraic bound for the arctangent curvature

Here m=2n+1 and b=x²/(1+x²). The parameter b lies in (0,1/2]
on the interval in the seventh conjecture.
-/
noncomputable section
namespace QiArc
set_option maxHeartbeats 4800000

def Q (m : ℝ) := (m+2)*(m+4)*(m+6)*(m+8)
def V (m b : ℝ) := (m+4)*(m+6)*(m+8)+4*b*(m^2+17*m+96)

theorem polynomial_bound {m b : ℝ} (hm : 0 < m) (hb : 0 < b) (hb' : b ≤ 1/2) :
    0 < Q m ^ 2 - (m+1-2*b) * V m b * Q m - 2*b*(V m b)^2 := by
  have hx : 0 ≤ 1-2*b := by linarith
  have he : Q m ^ 2 - (m+1-2*b) * V m b * Q m - 2*b*(V m b)^2 =
      (1-2*b)^3*(m^7+38*m^6+604*m^5+5192*m^4+25984*m^3+75392*m^2+116736*m+73728) +
      b*(1-2*b)^2*(4*m^7+150*m^6+2308*m^5+19368*m^4+98320*m^3+305472*m^2+526848*m+368640) +
      b^2*(1-2*b)*(4*m^7+152*m^6+2264*m^5+19216*m^4+110976*m^3+423168*m^2+854016*m+589824) +
      b^3*(8*m^6+128*m^5+2464*m^4+35456*m^3+212192*m^2+430080*m) := by
    unfold Q V
    ring
  rw [he]
  positivity

theorem curvature_bound {m b u : ℝ} (hm : 0 < m) (hb : 0 < b) (hb' : b ≤ 1/2)
    (hu : 0 ≤ u) (hupper : u ≤ 2*b*V m b / Q m) :
    0 < 2*b - (m+1-2*b)*u-u^2 := by
  have hq : 0 < Q m := by unfold Q; positivity
  have hh := polynomial_bound hm hb hb'
  have h : 0 < 2*b - (m+1-2*b)*(2*b*V m b/Q m) - (2*b*V m b/Q m)^2 := by
    field_simp
    linarith [mul_pos hb hh]
  have hi := mul_le_mul_of_nonneg_left hupper (show 0 ≤ m+1-2*b by linarith)
  linarith [pow_le_pow_left₀ hu hupper 2]

theorem rational_bound {x t : ℝ} (hx : x^2 ≤ 1) (ht : t^2 ≤ 1) :
    let b := x^2/(1+x^2)
    (1+x^2)/(1+x^2*t^2) ≤
      1+b*(1+2*b+(-11*b/2-1)*t^2+(11*b/2)*t^4+(-5*b/2)*t^6+(b/2)*t^8) := by
  dsimp only
  have h := mul_nonneg (show 0 ≤ x^4*(1-t^2)^3 by
    exact mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr ht) _))
    (show 0 ≤ (1-x^2)*(t^4-3*t^2+4) + (1+x^2)*t^2*(1-t^2) by
      have hp : 0 ≤ t^4-3*t^2+4 := by nlinarith [sq_nonneg (t^2)]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hx) hp)
        (mul_nonneg (by positivity) (sub_nonneg.mpr ht)))
  field_simp
  nlinarith

end QiArc

