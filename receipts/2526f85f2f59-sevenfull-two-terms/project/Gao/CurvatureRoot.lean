import Gao.EMModel
import Mathlib.Topology.Order.IntermediateValue

/-!
# Uniqueness and location of the curvature threshold for the EM expression

Here we avoid differentiating zeta with respect to both variables. Translating
the integration variable makes the periodic factor independent of q. A
mean-value estimate then gives a uniform Lipschitz bound for the remainder
in q. The explicit part decreases strictly faster than that bound on [e,∞).
-/

open Set Real Filter MeasureTheory
open scoped NNReal

noncomputable section
namespace Gao

/-- Second derivative in s at the left endpoint. -/
def emCurvature (q : ℝ) := deriv (deriv (emModel q)) 0

private def err (q : ℝ) := deriv (deriv (emRemainder q)) 0
private def density (x : ℝ) := (2 / 3 * log x - 1) / x ^ 3
private def translated (q x : ℝ) :=
  bernoulliThree (Int.fract (x - 1)) * density (x + (q - 1))

variable {q r x : ℝ}

private theorem translated_formula (hq : 1 ≤ q) :
    IntegrableOn (translated q) (Ioi 1) ∧
      err q = ∫ x in Ioi (1 : ℝ), translated q x := by
  let f := fun y => -(emKernel q 0 0 y + (2 / 3) * emKernel q 1 0 y)
  have h0 := emKernel_integrable hq 0 (show (-1 : ℝ) < 0 by norm_num)
  have h1 := emKernel_integrable hq 1 (show (-1 : ℝ) < 0 by norm_num)
  have hi : IntegrableOn f (Ioi q) :=
    (Integrable.add h0 (Integrable.const_mul h1 (2 / 3))).neg
  have he : err q = ∫ y in Ioi q, f y := by
    rw [err, emRemainder_deriv2_eq hq, emMoment, emMoment]
    unfold f
    rw [integral_neg, integral_add h0 (Integrable.const_mul h1 (2 / 3)), integral_const_mul]
  have emb : MeasurableEmbedding (fun y : ℝ => y + (q - 1)) :=
    (Homeomorph.addRight (q - 1)).isClosedEmbedding.measurableEmbedding
  have hm := (measurePreserving_add_right volume (q - 1)).restrict_preimage_emb emb (Ioi q)
  have hp : (fun y => y + (q - 1)) ⁻¹' Ioi q = Ioi 1 := by
    ext y
    simp only [mem_preimage, mem_Ioi]
    constructor <;> intro <;> linarith
  rw [hp] at hm
  have hc : translated q = f ∘ (fun y => y + (q - 1)) := by
    funext y
    simp only [translated, density, Function.comp_apply, f, emKernel, pow_zero, pow_one,
      zero_add, show y + (q - 1) - q = y - 1 by ring]
    have hpow (z : ℝ) : z ^ (-(3 : ℝ)) = (z ^ (3 : ℕ))⁻¹ := by
      rw [Real.rpow_neg_ofNat, zpow_neg, zpow_ofNat]
    simp only [hpow, div_eq_mul_inv]
    ring
  rw [hc, he]
  exact ⟨hm.integrable_comp_of_integrable hi, (hm.integral_comp emb f).symm⟩

private theorem density_deriv (hx : 1 ≤ x) :
    HasDerivAt density ((11 / 3 - 2 * log x) / x ^ 4) x := by
  have hp := zero_lt_one.trans_le hx
  have h := (((Real.hasDerivAt_log hp.ne').const_mul (2 / 3)).sub_const 1).fun_div
    (hasDerivAt_pow 3 x) (by positivity)
  convert h using 1
  norm_num
  field_simp
  ring

private theorem density_bound {y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) :
    ‖(11 / 3 - 2 * log y) / y ^ 4‖ ≤ 4 / x ^ 3 := by
  have hp := zero_lt_one.trans_le hx
  have hpy := hp.trans_le hy
  have h : |11 / 3 - 2 * log y| ≤ 4 * y := by
    apply abs_le.mpr
    constructor <;> linarith only [log_nonneg (hx.trans hy), log_le_sub_one_of_pos hpy, hx, hy]
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < y ^ 4)]
  calc
    _ ≤ 4 * y / y ^ 4 := div_le_div_of_nonneg_right h (by positivity)
    _ = 4 / y ^ 3 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ hp.le hy 3)

private theorem translated_diff (hq : 1 ≤ q) (hr : 1 ≤ r) (hx : 1 ≤ x) :
    ‖translated q x - translated r x‖ ≤ logWeight 0 x / 5 * ‖q - r‖ := by
  have hp := zero_lt_one.trans_le hx
  have h := (convex_Ici x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := density) (f' := fun y => (11 / 3 - 2 * log y) / y ^ 4)
    (fun _ hy => (density_deriv (hx.trans hy)).hasDerivWithinAt)
    (fun _ hy => density_bound hx hy)
    (show x + (r - 1) ∈ Ici x from le_add_of_nonneg_right (sub_nonneg.mpr hr))
    (show x + (q - 1) ∈ Ici x from le_add_of_nonneg_right (sub_nonneg.mpr hq))
  rw [show x + (q - 1) - (x + (r - 1)) = q - r by ring] at h
  rw [translated, translated, ← mul_sub, norm_mul, Real.norm_eq_abs]
  calc
    _ ≤ 1 / 20 * (4 / x ^ 3 * ‖q - r‖) :=
      mul_le_mul (bernoulliThree_fract_bound _).le h (norm_nonneg _) (by norm_num)
    _ = _ := by unfold logWeight; ring

private theorem err_diff (hq : 1 ≤ q) (hr : 1 ≤ r) :
    ‖err q - err r‖ ≤ 1 / 10 * ‖q - r‖ := by
  obtain ⟨hi, he⟩ := translated_formula hq
  obtain ⟨hi', he'⟩ := translated_formula hr
  rw [he, he', ← integral_sub hi hi']
  calc
    _ ≤ ∫ x in Ioi (1 : ℝ), logWeight 0 x / 5 * ‖q - r‖ := by
      refine norm_integral_le_of_norm_le
        ((Integrable.div_const (logWeight_integrable 0) 5).mul_const ‖q - r‖) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact translated_diff hq hr (mem_Ioi.mp hx).le
    _ = _ := by
      rw [integral_mul_const, integral_div, logWeight_integral]
      norm_num


private def explicitD (q : ℝ) :=
  -deriv (deriv psi) 2 + (log q ^ 2 / 2 - q * ((log q - 1) ^ 2 + 1) + 2) -
    log q / (6 * q)

private theorem curvature_decomp (hq : 1 ≤ q) : emCurvature q = explicitD q + err q := by
  rw [emCurvature, emModel_deriv2_zero hq, curvatureT_eq hq]
  rfl

private theorem explicitD_diff (hq : 0 < q) :
    HasDerivAt explicitD (log q / q - log q ^ 2 + (log q - 1) / (6 * q ^ 2)) q := by
  have hl := Real.hasDerivAt_log hq.ne'
  have h := hasDerivAt_id' q
  have h1 := ((hl.fun_pow 2).div_const 2).sub
    (h.mul (((hl.sub_const 1).fun_pow 2).add_const 1))
  have h2 := hl.fun_div (h.const_mul 6) (by positivity)
  convert (((h1.add_const 2).const_add (-deriv (deriv psi) 2)).sub h2) using 1
  norm_num
  field_simp
  ring

private theorem explicitD_deriv_lt (hq : exp 1 ≤ q) : deriv explicitD q < -(1 / 10) := by
  have hp := (exp_pos 1).trans_le hq
  have hl := (le_log_iff_exp_le hp).mpr hq
  have hq' := exp_one_gt_two.trans_le hq
  have h1 := div_lt_div_of_pos_left (zero_lt_one.trans_le hl) (by norm_num) hq'
  have h2 : (log q - 1) / (6 * q ^ 2) ≤ (log q - 1) / 24 := by
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr hl) (by norm_num)
      (by nlinarith only [hq'])
  rw [(explicitD_diff hp).deriv]
  nlinarith only [h1, h2, hl]

theorem emCurvature_continuousOn : ContinuousOn emCurvature (Ici 1) := by
  have hc : ContinuousOn explicitD (Ici 1) :=
    fun _ hq => (explicitD_diff (zero_lt_one.trans_le hq)).continuousAt.continuousWithinAt
  have he : LipschitzOnWith (1 / 10 : ℝ≥0) err (Ici 1) := by
    apply lipschitzOnWith_iff_norm_sub_le.mpr
    intro q hq r hr
    simpa using err_diff hq hr
  exact (hc.add he.continuousOn).congr (fun _ hq => curvature_decomp hq)

theorem emCurvature_strictAntiOn : StrictAntiOn emCurvature (Ici (exp 1)) := by
  intro q hq r hr hqr
  have hq' := one_lt_two.le.trans (exp_one_gt_two.le.trans hq)
  have hr' := hq'.trans hqr.le
  have hd : ∀ t ∈ Ici (exp 1), DifferentiableAt ℝ explicitD t :=
    fun _ ht => (explicitD_diff ((exp_pos 1).trans_le ht)).differentiableAt
  have he := (convex_Ici (exp 1)).image_sub_lt_mul_sub_of_deriv_lt
    (f := explicitD) (C := -(1 / 10)) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableWithinAt)
    (fun _ ht => explicitD_deriv_lt (interior_subset ht)) q hq r hr hqr
  have h := err_diff hr' hq'
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hqr)] at h
  rw [curvature_decomp hq', curvature_decomp hr']
  linarith only [he, (abs_le.mp h).2]

/-- The root is unique for q ≥ 1. The extension to 0 < q < 1 uses the shift
law of the actual special function and is not needed for the EM formula. -/
theorem emCurvature_threshold :
    ∃ Q ∈ Ioo (exp 1) 3, emCurvature Q = 0 ∧
      (∀ q, 1 ≤ q → (emCurvature q = 0 ↔ q = Q)) ∧
      (∀ q, 1 ≤ q → (0 ≤ emCurvature q ↔ q ≤ Q)) := by
  have he : 1 < exp 1 := one_lt_two.trans exp_one_gt_two
  have hp : 0 < emCurvature (exp 1) := emModel_deriv2_pos ⟨he.le, le_rfl⟩
  have hn : emCurvature 3 < 0 := emModel_deriv2_three_neg
  have hc : ContinuousOn emCurvature (Icc (exp 1) 3) :=
    emCurvature_continuousOn.mono (fun _ h => he.le.trans h.1)
  obtain ⟨Q, hQ, hz⟩ := intermediate_value_Icc' exp_one_lt_three.le hc
    (show (0 : ℝ) ∈ Icc (emCurvature 3) (emCurvature (exp 1)) from ⟨hn.le, hp.le⟩)
  have h1 : exp 1 < Q := hQ.1.lt_of_ne (fun h => hp.ne' (by rw [h, hz]))
  have h2 : Q < 3 := hQ.2.lt_of_ne (fun h => hn.ne (h ▸ hz))
  refine ⟨Q, ⟨h1, h2⟩, hz, ?_, ?_⟩
  · intro q hq
    constructor
    · intro hz'
      rcases le_total q (exp 1) with h | h
      · exact ((show 0 < emCurvature q from emModel_deriv2_pos ⟨hq, h⟩).ne' hz').elim
      · exact emCurvature_strictAntiOn.injOn h h1.le (hz'.trans hz.symm)
    · rintro rfl
      exact hz
  · intro q hq
    rcases le_total q (exp 1) with h | h
    · exact iff_of_true (emModel_deriv2_pos ⟨hq, h⟩).le (h.trans h1.le)
    · rw [← hz]
      exact emCurvature_strictAntiOn.le_iff_ge h1.le h

end Gao

