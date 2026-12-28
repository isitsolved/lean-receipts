import Gao.Psi
import Gao.Remainder

/-!
# The Euler–Maclaurin expression from Section 2

This file proves the curvature signs for the explicit right-hand side of
the expansion, including the differentiations of the finite integral.
The identification with the analytic continuation of Hurwitz zeta is
logically separate.
-/

open Set Filter Topology Real MeasureTheory

noncomputable section
namespace Gao

private def powerKernel (j : ℕ) (s x : ℝ) := (-log x) ^ j * x ^ (-s)

private def powerMoment (q : ℝ) (j : ℕ) (s : ℝ) :=
  ∫ x in Ioc 1 q, powerKernel j s x

/-- The explicit pole-cancelled expression on the right-hand side of Section 2. -/
def emModel (q s : ℝ) :=
  -psi (2 - s) - (∫ x in Ioc 1 q, x ^ (-s)) + q ^ (-s) / 2 +
    s * q ^ (-s - 1) / 12 + emRemainder q s

theorem emModel_def {q : ℝ} (hq : 1 ≤ q) (s : ℝ) :
    emModel q s = -psi (2 - s) - (∫ x in (1 : ℝ)..q, x ^ (-s)) + q ^ (-s) / 2 +
      s * q ^ (-s - 1) / 12 - (s * (s + 1) * (s + 2) / 6) *
      (∫ x in Ioi q, bernoulliThree (Int.fract (x - q)) * x ^ (-(s + 3))) := by
  rw [intervalIntegral.integral_of_le hq, emModel, emRemainder_def, neg_mul]
  ring

variable {q s : ℝ}

private theorem powerKernel_measurable (j : ℕ) (s : ℝ) :
    Measurable (powerKernel j s) := by
  unfold powerKernel
  fun_prop

private theorem powerKernel_bound (j : ℕ) {x : ℝ} (hx : 1 ≤ x) (hs : -1 < s) :
    ‖powerKernel j s x‖ ≤ log x ^ j * x := by
  have hp := zero_le_one.trans hx
  rw [Real.norm_eq_abs, powerKernel, abs_mul, abs_pow, abs_neg,
    abs_of_nonneg (log_nonneg hx), abs_of_nonneg (Real.rpow_nonneg hp _)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (log_nonneg hx) j)
  simpa using Real.rpow_le_rpow_of_exponent_le hx (show -s ≤ 1 by linarith)

private theorem powerKernel_majorant (q : ℝ) (j : ℕ) :
    IntegrableOn (fun x => log x ^ j * x) (Ioc 1 q) := by
  have h : ContinuousOn (fun x => log x ^ j * x) (Icc 1 q) := by
    intro x hx
    exact (((Real.continuousAt_log (zero_lt_one.trans_le hx.1).ne').pow j).mul
      continuousAt_id).continuousWithinAt
  exact (h.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

private theorem powerMoment_hasDerivAt (q : ℝ) (j : ℕ) (hs : -1 < s) :
    HasDerivAt (powerMoment q j) (powerMoment q (j + 1) s) s := by
  have hi : IntegrableOn (powerKernel j s) (Ioc 1 q) := by
    refine Integrable.mono' (powerKernel_majorant q j)
      (powerKernel_measurable j s).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact powerKernel_bound j hx.1.le hs
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc 1 q)) (F := powerKernel j) (F' := powerKernel (j + 1))
    (Ioi_mem_nhds hs)
    (Eventually.of_forall fun t => (powerKernel_measurable j t).aestronglyMeasurable) hi
    (powerKernel_measurable (j + 1) s).aestronglyMeasurable ?_
    (powerKernel_majorant q (j + 1)) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx t ht
    exact powerKernel_bound (j + 1) hx.1.le ht
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx t _
    have hh := (((hasDerivAt_id' t).neg).const_rpow (zero_lt_one.trans hx.1)).const_mul
      ((-log x) ^ j)
    unfold powerKernel
    convert hh using 1
    simp only [pow_succ, Pi.neg_apply]
    ring

private theorem powerMoment_three_nonpos (q s : ℝ) : powerMoment q 3 s ≤ 0 := by
  apply integral_nonpos_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hl := log_nonneg hx.1.le
  have hp := Real.rpow_nonneg (zero_le_one.trans hx.1.le) (-s)
  unfold powerKernel
  rw [show (-log x) ^ 3 = -(log x ^ 3) by ring, neg_mul]
  exact neg_nonpos.mpr (mul_nonneg (pow_nonneg hl _) hp)

private def modelD1 (q s : ℝ) :=
  deriv psi (2 - s) - powerMoment q 1 s + (-log q) * q ^ (-s) / 2 +
    (1 - s * log q) * q ^ (-s - 1) / 12 + deriv (emRemainder q) s

private def modelD2 (q s : ℝ) :=
  -deriv (deriv psi) (2 - s) - powerMoment q 2 s + log q ^ 2 * q ^ (-s) / 2 +
    (-2 * log q + s * log q ^ 2) * q ^ (-s - 1) / 12 + deriv (deriv (emRemainder q)) s

private def modelD3 (q s : ℝ) :=
  deriv (deriv (deriv psi)) (2 - s) - powerMoment q 3 s - log q ^ 3 * q ^ (-s) / 2 +
    (3 - s * log q) * log q ^ 2 * q ^ (-s - 1) / 12 +
    deriv (deriv (deriv (emRemainder q))) s


private theorem emModel_diff1 (hq : 1 ≤ q) (hs : s ∈ Ioo (-1 : ℝ) 2) :
    HasDerivAt (emModel q) (modelD1 q s) s := by
  have hp := zero_lt_one.trans_le hq
  have h := hasDerivAt_id' s
  have hu := ((analyticAt_psi (sub_pos.mpr hs.2)).differentiableAt.hasDerivAt.comp s
    (h.const_sub 2)).neg
  have hv : HasDerivAt (fun t => ∫ x in Ioc 1 q, x ^ (-t)) (powerMoment q 1 s) s := by
    have he : (fun t : ℝ => ∫ x in Ioc 1 q, x ^ (-t)) = powerMoment q 0 := by
      funext t
      simp [powerMoment, powerKernel]
    rw [he]
    exact powerMoment_hasDerivAt q 0 hs.1
  have hr := (emRemainder_regular hq hs.1).1.hasDerivAt
  convert ((((hu.sub hv).add ((h.neg.const_rpow hp).div_const 2)).add
    ((h.mul ((h.neg.sub_const 1).const_rpow hp)).div_const 12)).add hr) using 1
  simp only [modelD1, Pi.neg_apply]
  ring

private theorem emModel_diff2 (hq : 1 ≤ q) (hs : s ∈ Ioo (-1 : ℝ) 2) :
    HasDerivAt (deriv (emModel q)) (modelD2 q s) s := by
  have h₂ : HasDerivAt (modelD1 q) (modelD2 q s) s := by
    have hp := zero_lt_one.trans_le hq
    have h := hasDerivAt_id' s
    have hu := (analyticAt_psi (sub_pos.mpr hs.2)).deriv.differentiableAt.hasDerivAt.comp s
      (h.const_sub 2)
    have hv := powerMoment_hasDerivAt q 1 hs.1
    have hw := ((h.neg.const_rpow hp).const_mul (-log q)).div_const 2
    have hz := ((((h.mul_const (log q)).const_sub 1).mul
      ((h.neg.sub_const 1).const_rpow hp))).div_const 12
    have hr := (emRemainder_regular hq hs.1).2.1.hasDerivAt
    convert ((((hu.sub hv).add hw).add hz).add hr) using 1
    simp only [modelD2, Pi.neg_apply]
    ring
  apply h₂.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
  exact (emModel_diff1 hq ht).deriv

private theorem emModel_diff3 (hq : 1 ≤ q) (hs : s ∈ Ioo (-1 : ℝ) 2) :
    HasDerivAt (deriv (deriv (emModel q))) (modelD3 q s) s := by
  have h₃ : HasDerivAt (modelD2 q) (modelD3 q s) s := by
    have hp := zero_lt_one.trans_le hq
    have h := hasDerivAt_id' s
    have hu := ((analyticAt_psi (sub_pos.mpr hs.2)).deriv.deriv.differentiableAt.hasDerivAt.comp s
      (h.const_sub 2)).neg
    have hv := powerMoment_hasDerivAt q 2 hs.1
    have hw := ((h.neg.const_rpow hp).const_mul (log q ^ 2)).div_const 2
    have hz := ((((h.mul_const (log q ^ 2)).const_add (-2 * log q)).mul
      ((h.neg.sub_const 1).const_rpow hp))).div_const 12
    have hr := (emRemainder_regular hq hs.1).2.2.hasDerivAt
    convert ((((hu.sub hv).add hw).add hz).add hr) using 1
    simp only [modelD3, Pi.neg_apply]
    ring
  apply h₃.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
  exact (emModel_diff2 hq ht).deriv

theorem emModel_regular (hq : 1 ≤ q) (hs : s ∈ Ioo (-1 : ℝ) 2) :
    DifferentiableAt ℝ (emModel q) s ∧ DifferentiableAt ℝ (deriv (emModel q)) s ∧
      DifferentiableAt ℝ (deriv (deriv (emModel q))) s :=
  ⟨(emModel_diff1 hq hs).differentiableAt, (emModel_diff2 hq hs).differentiableAt,
    (emModel_diff3 hq hs).differentiableAt⟩

theorem emModel_deriv3_pos (hq : q ∈ Icc (1 : ℝ) 2) (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < deriv (deriv (deriv (emModel q))) s := by
  have hs' : s ∈ Ioo (-1 : ℝ) 2 := ⟨neg_one_lt_zero.trans_le hs.1, hs.2.trans_lt one_lt_two⟩
  have hp := zero_lt_one.trans_le hq.1
  have hl := log_nonneg hq.1
  have hl' := Real.log_le_log hp hq.2
  have hpow : q ^ (-s) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hq.1 (neg_nonpos.mpr hs.1)
  have hslog : s * log q ≤ log 2 := by
    simpa using mul_le_mul hs.2 hl' hl zero_le_one
  have hc : 0 ≤ (3 - s * log q) * log q ^ 2 * q ^ (-s - 1) / 12 := by
    have : 0 ≤ 3 - s * log q := by linarith only [hslog, log_two_lt_d9]
    positivity
  have hcube : log q ^ 3 * q ^ (-s) ≤ log 2 ^ 3 := by
    simpa using mul_le_mul (pow_le_pow_left₀ hl hl' 3) hpow (rpow_nonneg hp.le _)
      (pow_nonneg (hl.trans hl') 3)
  rw [(emModel_diff3 hq.1 hs').deriv, modelD3]
  linarith only [third_derivative_margin, hc, hcube, powerMoment_three_nonpos q s,
    (abs_le.mp (emRemainder_deriv3_bound hq.1 hs)).1, deriv3_psi_two_sub_ge hs]

private theorem powerMoment_one_zero (hq : 1 ≤ q) :
    powerMoment q 1 0 = q - q * log q - 1 := by
  have hp : ∀ x ∈ Icc 1 q, 0 < x := fun _ hx => zero_lt_one.trans_le hx.1
  have hi : ContinuousOn (fun x => -log x) (Icc 1 q) :=
    fun x hx => (Real.continuousAt_log (hp x hx).ne').neg.continuousWithinAt
  have hd : ∀ x ∈ uIcc 1 q, HasDerivAt (fun y => y - y * log y) (-log x) x := by
    rw [uIcc_of_le hq]
    intro x hx
    have h := hasDerivAt_id' x
    have hu := hp x hx
    convert h.sub (h.mul (Real.hasDerivAt_log hu.ne')) using 1
    field_simp
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun x => -log x) hd
    (hi.intervalIntegrable_of_Icc hq)
  simpa [powerMoment, powerKernel, intervalIntegral.integral_of_le hq] using he

theorem emModel_deriv_zero (hq : 1 ≤ q) :
    deriv (emModel q) 0 = (q - 1 / 2) * log q - q + Real.pi ^ 2 / 6 +
      1 / (12 * q) + deriv (emRemainder q) 0 := by
  have hz : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by constructor <;> norm_num
  have h := deriv_psi_add_one zero_lt_one
  rw [deriv_psi_one, one_add_one_eq_two] at h
  rw [(emModel_diff1 hq hz).deriv, modelD1, powerMoment_one_zero hq, sub_zero, h]
  simp only [neg_zero, zero_sub, Real.rpow_zero, Real.rpow_neg_one]
  ring

theorem emModel_deriv2_zero (hq : 1 ≤ q) :
    deriv (deriv (emModel q)) 0 =
    -deriv (deriv psi) 2 + curvatureT q - log q / (6 * q) +
      deriv (deriv (emRemainder q)) 0 := by
  have hz : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by constructor <;> norm_num
  have he : powerMoment q 2 0 = ∫ x in (1 : ℝ)..q, log x ^ 2 := by
    simp [powerMoment, powerKernel, intervalIntegral.integral_of_le hq]
  rw [(emModel_diff2 hq hz).deriv, modelD2, he, curvatureT]
  simp only [neg_zero, sub_zero, Real.rpow_zero, zero_sub, Real.rpow_neg_one]
  ring

theorem emModel_deriv2_pos (hq : q ∈ Icc (1 : ℝ) (exp 1)) :
    0 < deriv (deriv (emModel q)) 0 := by
  rw [emModel_deriv2_zero hq.1]
  linarith only [neg_deriv2_psi_two_bounds.1, curvatureT_lower hq, exp_one_lt_d9,
    log_div_six_mul_lt (zero_lt_one.trans_le hq.1), (abs_le.mp (emRemainder_deriv2_bound hq.1)).1]

theorem emModel_deriv2_one_gt : 1 / 3 < deriv (deriv (emModel 1)) 0 := by
  rw [emModel_deriv2_zero le_rfl, curvatureT_eq le_rfl, log_one]
  linarith only [neg_deriv2_psi_two_bounds.1, (abs_le.mp (emRemainder_deriv2_bound le_rfl)).1]

theorem emModel_deriv2_three_neg : deriv (deriv (emModel 3)) 0 < 0 := by
  have h : (1 : ℝ) ≤ 3 := by norm_num
  rw [emModel_deriv2_zero h, curvatureT_three]
  linarith only [neg_deriv2_psi_two_bounds.2, log_three_gt,
    (abs_le.mp (emRemainder_deriv2_bound h)).2, sq_nonneg (log 3 - 1.2)]

end Gao

