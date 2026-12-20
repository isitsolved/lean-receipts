import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic

/-!
# The comparison matrix after balancing two longest Bloch vectors

The variables are x = √3 c/2 and y = √(3 - 3a² + x²), where the
ordered lengths are a,a,c. z is three times the other discriminant root.
The comparison matrix in 'quadratic' is scaled by 3√3.
-/
namespace E19.Balanced
private def gap (x y : ℝ) :=
  (5+2*x^2-2*x-2*y)^2 - (9-9*x^2-(3-4*x^2)*y^2)

theorem support {x y : ℝ} (h : 3*x^2+y^2 ≤ 3) : x+y ≤ 2 := by
  nlinarith [sq_nonneg (3*x-y), sq_nonneg (x+y-2)]

private theorem gap_nonneg {x y : ℝ} (hx : 0 ≤ x) (h : 3*x^2+y^2 ≤ 3) :
    0 ≤ gap x y := by
  have hk : 0 < 7-4*x^2 := by nlinarith [sq_nonneg y]
  by_cases hlo : 2*x ≤ 1
  · have hr : 0 ≤ 2*x^3-x^2+12*x+12 := by
      nlinarith [pow_nonneg hx 3, sq_nonneg y]
    have hn : 0 ≤ 1-2*x := by linarith
    have hid : (7-4*x^2) * gap x y =
        ((7-4*x^2)*y-(4*x^2-4*x+10))^2 +
        (1-2*x)^3*(2*x^3-x^2+12*x+12) := by unfold gap; ring
    apply nonneg_of_mul_nonneg_right _ hk
    rw [hid]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg hn _) hr)
  · have hp : 0 ≤ 2*x-1 := by linarith
    have hu : 0 ≤ 2-x-y := by linarith [support h]
    have hd : 0 ≤ 4+5*x-2*x^2 := by nlinarith [sq_nonneg y]
    have hid : gap x y = 4*(x+1)*(2*x-1)^2 +
        2*(2*x-1)*(4+5*x-2*x^2)*(2-x-y) + (7-4*x^2)*(2-x-y)^2 := by
      unfold gap
      ring
    rw [hid]
    exact add_nonneg (add_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp) hd) hu))
      (mul_nonneg hk.le (sq_nonneg _))

theorem root_bound {x y z : ℝ} (hx : 0 ≤ x) (h : 3*x^2+y^2 ≤ 3)
    (hz : z^2 = 9-9*x^2-(3-4*x^2)*y^2) :
    z ≤ 5+2*x^2-2*x-2*y := by
  have hp : 0 ≤ 5+2*x^2-2*x-2*y := by nlinarith [support h, sq_nonneg x]
  have hg := gap_nonneg hx h
  unfold gap at hg
  rw [← hz] at hg
  by_contra! hbad
  nlinarith [mul_pos (sub_pos.mpr hbad) (add_pos_of_pos_of_nonneg
    (lt_of_le_of_lt hp hbad) hp)]

theorem quadratic {x y z A : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 3*x^2+y^2 ≤ 3)
    (hz : z^2 = 9-9*x^2-(3-4*x^2)*y^2)
    (ha : A^2 = 3-2*x^2+z) (r s t : ℝ) :
    2*((x+y)*r*s + A*(r+s)*t) ≤ 4*(r^2+s^2+t^2) := by
  have hb : 0 ≤ 4-(x+y)-A^2/2 := by linarith [root_bound hx h hz]
  have hf := mul_nonneg hb (add_nonneg (sq_nonneg r) (sq_nonneg s))
  have hg := mul_nonneg (add_nonneg (add_nonneg hx hy)
    (div_nonneg (sq_nonneg A) (show (0:ℝ) ≤ 4 by norm_num))) (sq_nonneg (r-s))
  linarith only [hf, hg, sq_nonneg (2*t-A/2*(r+s))]

end E19.Balanced
