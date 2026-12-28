import Gao.Estimates
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr

/-!
# Differentiating the Euler–Maclaurin remainder

For q ≥ 1 the differentiated integrands have a uniform majorant on the
open parameter interval s > −1. For s ≥ 0 a sharper majorant gives the
two explicit constants in Section 2. These results concern the given
integral itself, independently of the Euler–Maclaurin identity for ζ.
-/

open Set Filter Topology MeasureTheory Real

noncomputable section
namespace Gao

/-- Signed integrand for the j-th derivative of the Bernoulli integral. -/
def emKernel (q : ℝ) (j : ℕ) (s x : ℝ) : ℝ :=
  bernoulliThree (Int.fract (x - q)) * (-log x) ^ j * x ^ (-(s + 3))

def emMoment (q : ℝ) (j : ℕ) (s : ℝ) : ℝ :=
  ∫ x in Ioi q, emKernel q j s x

def emP (s : ℝ) := s * (s + 1) * (s + 2) / 6

def emRemainder (q s : ℝ) := -(emP s * emMoment q 0 s)

theorem emRemainder_def (q s : ℝ) :
    emRemainder q s = -(s * (s + 1) * (s + 2) / 6) *
      ∫ x in Ioi q, bernoulliThree (Int.fract (x - q)) * x ^ (-(s + 3)) := by
  simp [emRemainder, emP, emMoment, emKernel]

variable {q s : ℝ}

private theorem emKernel_measurable (q : ℝ) (j : ℕ) (s : ℝ) :
    Measurable (emKernel q j s) := by
  unfold emKernel bernoulliThree
  fun_prop

private theorem emKernel_bound (q : ℝ) (j k : ℕ) {x : ℝ} (hx : 1 ≤ x)
    (hs : (k : ℝ) ≤ s + 3) :
    ‖emKernel q j s x‖ ≤ (log x ^ j / x ^ k) / 20 := by
  have hp := zero_le_one.trans hx
  have hl := log_nonneg hx
  have hr : x ^ (-(s + 3)) ≤ (x ^ k)⁻¹ := by
    have h := Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg hs)
    rwa [Real.rpow_neg hp (k : ℝ), Real.rpow_natCast] at h
  rw [Real.norm_eq_abs, emKernel, abs_mul, abs_mul, abs_pow, abs_neg, abs_of_nonneg hl,
    abs_of_nonneg (Real.rpow_nonneg hp _)]
  calc
    _ ≤ 1 / 20 * log x ^ j * (x ^ k)⁻¹ :=
      mul_le_mul (mul_le_mul_of_nonneg_right (bernoulliThree_fract_bound _).le
        (pow_nonneg hl j)) hr (Real.rpow_nonneg hp _) (by positivity)
    _ = _ := by ring

private theorem emKernel_hasDerivAt (q : ℝ) (j : ℕ) (s : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => emKernel q j t x) (emKernel q (j + 1) s x) s := by
  have h := ((((hasDerivAt_id' s).add_const 3).neg).const_rpow hx).const_mul
    (bernoulliThree (Int.fract (x - q)) * (-log x) ^ j)
  unfold emKernel
  convert h using 1
  simp only [pow_succ, Pi.neg_apply]
  ring

/-- Integrability for an open neighborhood of the entire unit interval. -/
theorem emKernel_integrable (hq : 1 ≤ q) (j : ℕ) (hs : -1 < s) :
    IntegrableOn (emKernel q j s) (Ioi q) := by
  have h := (log_pow_div_integrable 0 j).mono_set (Ioi_subset_Ioi hq)
  refine (Integrable.div_const h 20).mono' (emKernel_measurable q j s).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact emKernel_bound q j 2 (hq.trans (mem_Ioi.mp hx).le) (by push_cast; linarith)

/-- Every derivative of the integral is another signed logarithmic moment. -/
theorem emMoment_hasDerivAt (hq : 1 ≤ q) (j : ℕ) (hs : -1 < s) :
    HasDerivAt (emMoment q j) (emMoment q (j + 1) s) s := by
  have h := (log_pow_div_integrable 0 (j + 1)).mono_set (Ioi_subset_Ioi hq)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi q)) (F := emKernel q j) (F' := emKernel q (j + 1))
    (Ioi_mem_nhds hs)
    (Eventually.of_forall fun t => (emKernel_measurable q j t).aestronglyMeasurable)
    (emKernel_integrable hq j hs)
    (emKernel_measurable q (j + 1) s).aestronglyMeasurable ?_ (Integrable.div_const h 20) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx t ht
    exact emKernel_bound q (j + 1) 2 (hq.trans (mem_Ioi.mp hx).le)
      (by push_cast; linarith only [mem_Ioi.mp ht])
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx t _
    exact emKernel_hasDerivAt q j t (zero_lt_one.trans (hq.trans_lt (mem_Ioi.mp hx)))

/-- The sharper bound for s ≥ 0 uses the exact Iⱼ values. -/
theorem emMoment_bound (hq : 1 ≤ q) (j : ℕ) (hs : 0 ≤ s) :
    |emMoment q j s| ≤ (j.factorial : ℝ) / 2 ^ (j + 1) / 20 := by
  have hi := logWeight_integrable j
  have hq' := hi.mono_set (Ioi_subset_Ioi hq)
  calc
    _ ≤ ∫ x in Ioi q, logWeight j x / 20 := by
      rw [emMoment, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (Integrable.div_const hq' 20) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact emKernel_bound q j 3 (hq.trans (mem_Ioi.mp hx).le) (by push_cast; linarith)
    _ = (∫ x in Ioi q, logWeight j x) / 20 := integral_div _ _
    _ ≤ (∫ x in Ioi (1 : ℝ), logWeight j x) / 20 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      refine setIntegral_mono_set hi ?_ (Eventually.of_forall (Ioi_subset_Ioi hq))
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact div_nonneg (pow_nonneg (log_nonneg (mem_Ioi.mp hx).le) j)
        (pow_nonneg (zero_le_one.trans (mem_Ioi.mp hx).le) _)
    _ = _ := by rw [logWeight_integral]


private def p1 (s : ℝ) := s ^ 2 / 2 + s + 1 / 3
private def p2 (s : ℝ) := s + 1

private theorem emP_hasDerivAt (s : ℝ) : HasDerivAt emP (p1 s) s := by
  have h := hasDerivAt_id' s
  convert ((h.mul (h.add_const 1)).mul (h.add_const 2)).div_const 6 using 1
  simp only [p1, Pi.mul_apply]
  ring

private theorem p1_hasDerivAt (s : ℝ) : HasDerivAt p1 (p2 s) s := by
  have h := hasDerivAt_id' s
  convert ((((hasDerivAt_pow 2 s).div_const 2).add h).add_const (1 / 3)) using 1
  unfold p2
  ring

private theorem p2_hasDerivAt (s : ℝ) : HasDerivAt p2 1 s :=
  (hasDerivAt_id' s).add_const 1

private def r1 (q s : ℝ) :=
  -(p1 s * emMoment q 0 s + emP s * emMoment q 1 s)

private def r2 (q s : ℝ) :=
  -(p2 s * emMoment q 0 s + 2 * p1 s * emMoment q 1 s + emP s * emMoment q 2 s)

private def r3 (q s : ℝ) :=
  -(emMoment q 0 s + 3 * p2 s * emMoment q 1 s +
    3 * p1 s * emMoment q 2 s + emP s * emMoment q 3 s)

private theorem remainder_deriv (hq : 1 ≤ q) (hs : -1 < s) :
    HasDerivAt (emRemainder q) (r1 q s) s :=
  ((emP_hasDerivAt s).mul (emMoment_hasDerivAt hq 0 hs)).neg

private theorem remainder_deriv2 (hq : 1 ≤ q) (hs : -1 < s) :
    HasDerivAt (deriv (emRemainder q)) (r2 q s) s := by
  have h : HasDerivAt (r1 q) (r2 q s) s := by
    convert (((p1_hasDerivAt s).mul (emMoment_hasDerivAt hq 0 hs)).add
      ((emP_hasDerivAt s).mul (emMoment_hasDerivAt hq 1 hs))).neg using 1
    unfold r2
    ring
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hs] with t ht
  exact (remainder_deriv hq ht).deriv

private theorem remainder_deriv3 (hq : 1 ≤ q) (hs : -1 < s) :
    HasDerivAt (deriv (deriv (emRemainder q))) (r3 q s) s := by
  have h : HasDerivAt (r2 q) (r3 q s) s := by
    convert ((((p2_hasDerivAt s).mul (emMoment_hasDerivAt hq 0 hs)).add
      (((p1_hasDerivAt s).const_mul 2).mul (emMoment_hasDerivAt hq 1 hs))).add
      ((emP_hasDerivAt s).mul (emMoment_hasDerivAt hq 2 hs))).neg using 1
    unfold r3
    ring
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hs] with t ht
  exact (remainder_deriv2 hq ht).deriv

/-- The derivatives here are ordinary derivatives on ℝ, even at 0 and 1. -/
theorem emRemainder_regular (hq : 1 ≤ q) (hs : -1 < s) :
    DifferentiableAt ℝ (emRemainder q) s ∧ DifferentiableAt ℝ (deriv (emRemainder q)) s ∧
      DifferentiableAt ℝ (deriv (deriv (emRemainder q))) s :=
  ⟨(remainder_deriv hq hs).differentiableAt, (remainder_deriv2 hq hs).differentiableAt,
    (remainder_deriv3 hq hs).differentiableAt⟩

theorem emRemainder_deriv_zero (hq : 1 ≤ q) :
    deriv (emRemainder q) 0 = -(1 / 3) * emMoment q 0 0 := by
  rw [(remainder_deriv hq (by norm_num : (-1 : ℝ) < 0)).deriv]
  simp only [r1, p1, emP]
  ring

theorem emRemainder_deriv2_eq (hq : 1 ≤ q) :
    deriv (deriv (emRemainder q)) 0 = -(emMoment q 0 0 + (2 / 3) * emMoment q 1 0) := by
  rw [(remainder_deriv2 hq (by norm_num : (-1 : ℝ) < 0)).deriv]
  simp only [r2, p1, p2, emP]
  ring

theorem emRemainder_deriv2_bound (hq : 1 ≤ q) :
    |deriv (deriv (emRemainder q)) 0| ≤ 1 / 30 := by
  have h0 := abs_le.mp (emMoment_bound hq 0 (le_refl (0 : ℝ)))
  have h1 := abs_le.mp (emMoment_bound hq 1 (le_refl (0 : ℝ)))
  rw [(remainder_deriv2 hq (by norm_num : (-1 : ℝ) < 0)).deriv]
  norm_num [r2, p1, p2, emP, Nat.factorial] at h0 h1 ⊢
  apply abs_le.mpr
  constructor <;> linarith only [h0.1, h0.2, h1.1, h1.2]

theorem emRemainder_deriv3_bound (hq : 1 ≤ q) (hs : s ∈ Icc 0 1) :
    |deriv (deriv (deriv (emRemainder q))) s| ≤ 3 / 16 := by
  have hp : |emP s| ≤ 1 := by
    have h := hs.1
    rw [abs_of_nonneg (show 0 ≤ emP s by unfold emP; positivity), emP]
    calc
      _ ≤ (1 : ℝ) * (1 + 1) * (1 + 2) / 6 := by gcongr <;> exact hs.2
      _ = 1 := by norm_num
  have hp1 : |p1 s| ≤ 11 / 6 := by
    have h := hs.1
    rw [abs_of_nonneg (show 0 ≤ p1 s by unfold p1; positivity), p1]
    linarith only [hs.2, pow_le_pow_left₀ h hs.2 2]
  have hp2 : |p2 s| ≤ 2 := by
    unfold p2
    rw [abs_of_nonneg (by linarith only [hs.1] : 0 ≤ s + 1)]
    linarith only [hs.2]
  rw [(remainder_deriv3 hq (neg_one_lt_zero.trans_le hs.1)).deriv, r3, abs_neg]
  calc
    _ ≤ |emMoment q 0 s + 3 * p2 s * emMoment q 1 s + 3 * p1 s * emMoment q 2 s|
          + |emP s * emMoment q 3 s| := abs_add_le _ _
    _ ≤ |emMoment q 0 s + 3 * p2 s * emMoment q 1 s| + |3 * p1 s * emMoment q 2 s|
          + |emP s * emMoment q 3 s| := add_le_add_left (abs_add_le _ _) _
    _ ≤ |emMoment q 0 s| + |3 * p2 s * emMoment q 1 s| + |3 * p1 s * emMoment q 2 s|
          + |emP s * emMoment q 3 s| := by gcongr; exact abs_add_le _ _
    _ ≤ 1 / 40 + 3 * 2 * (1 / 80) + 3 * (11 / 6) * (1 / 80) + 1 * (3 / 160) := by
      have h0 := emMoment_bound hq 0 hs.1
      have h1 := emMoment_bound hq 1 hs.1
      have h2 := emMoment_bound hq 2 hs.1
      have h3 := emMoment_bound hq 3 hs.1
      norm_num [Nat.factorial] at h0 h1 h2 h3
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      gcongr
    _ = _ := by norm_num

end Gao

