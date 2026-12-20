import E19.PPTOrbit

/-!
# Sharp endpoints and rational examples for the two-weight theorem
-/
noncomputable section
namespace E19
open Matrix Frames Factors
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

open Certificate
variable {x y : Sites → ℂ} {s t : ℝ}

theorem curved_test (h : s^2+t^2+K*(s-t)^2 ≤ 4) : threshold s t ≤ 2 := by
  unfold threshold
  split
  · have hn := mul_nonneg constant.1.le (sq_nonneg (s-3*Real.sqrt 2/2*t))
    nlinarith only [h, tangent s t, hn, sq_nonneg (s+slope*t-2)]
  · exact (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [h]⟩)

theorem equal_equivalence (h : OrthoPair x y) (ht : 0 ≤ t) :
    APPT (state x y t t) ↔ ASep (state x y t t) := by
  refine ⟨fun ha => absolute_separable h ht le_rfl (curved_test ?_), necessary⟩
  simpa using (appt_iff h ht ht).mp ha

theorem equal_endpoint (h : OrthoPair x y) (ht : 0 ≤ t) :
    ASep (state x y t t) ↔ t ≤ Real.sqrt 2 := by
  rw [← equal_equivalence h ht, appt_iff h ht ht,
    Real.le_sqrt ht (by norm_num : (0 : ℝ) ≤ 2)]
  constructor <;> intro he <;> linarith

theorem single_endpoint (h : OrthoPair x y) (hs : 0 ≤ s) :
    ASep (state x y s 0) ↔ s ≤ 2 := by
  constructor
  · intro hsep
    have hr := (appt_iff h hs le_rfl).mp (necessary hsep)
    nlinarith
  · intro hle
    apply absolute_separable h le_rfl hs
    simpa [threshold, mul_nonneg (Real.sqrt_nonneg 2) hs] using hle

namespace Examples

theorem line : threshold (9/5) (3/5) < 2 := by
  have hr : 1 ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  unfold threshold
  rw [if_pos (by linarith only [hr])]
  linarith only [improvement.2.2]

theorem curve : threshold (8/5) (59/50) < 2 := by
  have hr : Real.sqrt 2 ≤ 10/7 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  unfold threshold
  rw [if_neg (by linarith only [hr])]
  apply (Real.sqrt_lt' (by norm_num : (0:ℝ) < 2)).mpr
  unfold K
  linarith only [hr]

theorem boundary : 2 < threshold (8/5) (6/5) := by
  have hr : Real.sqrt 2 ≤ 10/7 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  unfold threshold
  rw [if_neg (by linarith only [hr])]
  apply (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 2)).mpr
  linarith only [constant.1]

theorem certified (h : OrthoPair x y) :
    ASep (state x y (9/5) (3/5)) ∧ ASep (state x y (8/5) (59/50)) ∧
    APPT (state x y (8/5) (6/5)) ∧ 2 < threshold (8/5) (6/5) := by
  refine ⟨absolute_separable h (by norm_num) (by norm_num) line.le,
    absolute_separable h (by norm_num) (by norm_num) curve.le,
    (appt_iff h (by norm_num) (by norm_num)).mpr (by norm_num), boundary⟩

end Examples
end E19
