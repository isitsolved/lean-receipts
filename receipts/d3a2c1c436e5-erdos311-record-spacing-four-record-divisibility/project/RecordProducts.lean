import Mathlib.Tactic
import RecordBounds

namespace ReciprocalRecords

noncomputable section

def pairProduct (x y : ℝ) : ℝ := |x| * |y| * |x-y|

def fourProduct (x y z u : ℝ) : ℝ :=
  |x| * |y| * |z| * |u| * |x-y| * |x-z| * |x-u| * |y-z| * |y-u| * |z-u|

theorem gap_bound {x y : ℝ} (h : |y| ≤ |x|) : |x - y| ≤ 2 * |x| := by
  calc |x-y| ≤ |x| + |y| := abs_sub _ _
       _ ≤ 2 * |x| := by linarith

theorem pairProduct_le {x y : ℝ} (h : |y| ≤ |x|) :
    pairProduct x y ≤ 2 * |x|^2 * |y| := by
  calc
    _ ≤ |x| * |y| * (2 * |x|) := by
      unfold pairProduct
      exact mul_le_mul_of_nonneg_left (gap_bound h) (by positivity)
    _ = _ := by ring

theorem fourProduct_le {x y z u : ℝ} (hxy : |y| ≤ |x|) (hyz : |z| ≤ |y|) (hzu : |u| ≤ |z|) :
    fourProduct x y z u ≤ 64 * |x|^4 * |y|^3 * |z|^2 * |u| := by
  calc
    _ ≤ |x| * |y| * |z| * |u| * (2*|x|) * (2*|x|) * (2*|x|) *
        (2*|y|) * (2*|y|) * (2*|z|) := by
      unfold fourProduct
      gcongr
      · exact gap_bound hxy
      · exact gap_bound (hyz.trans hxy)
      · exact gap_bound (hzu.trans (hyz.trans hxy))
      · exact gap_bound hyz
      · exact gap_bound (hzu.trans hyz)
      · exact gap_bound hzu
    _ = _ := by ring

/-- If a common denominator rules out a good approximation at the left endpoint,
    equal minima at both endpoints are inconsistent with the proposed right bound. -/
theorem interval_drop {d₀ d₁ L c y : ℝ} (hL : 0 < L)
    (h₀ : 1 / L ≤ d₀) (h₁ : d₁ ≤ Real.exp (-c*y))
    (hlog : Real.log L < c*y) : d₁ < d₀ := by
  apply lt_of_le_of_lt h₁
  apply lt_of_lt_of_le _ h₀
  rw [neg_mul, Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos _) hL]
  rwa [← Real.log_lt_log_iff hL (Real.exp_pos _), Real.log_exp]

/-- Every good index supplies an interval of good earlier indices for a larger exponent. -/
theorem density_interval {f : ℕ → ℝ} (hf : Antitone f) {m n : ℕ} (hmn : m ≤ n)
    {c c' : ℝ} (hgood : Real.exp (-c * n) < f n) (hcut : c*n ≤ c'*m) :
    Real.exp (-c'*m) < f m := by
  apply lt_of_le_of_lt _ (lt_of_lt_of_le hgood (hf hmn))
  apply Real.exp_le_exp.mpr
  linarith

end
end ReciprocalRecords
