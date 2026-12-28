import Gao.Chord
import Gao.Psi
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# The upper threshold for the explicit digamma–log Gamma expression

The zero and sign classification below are unconditional for the explicit A(q).
We prove A(q) > 0 for 0 < q ≤ 3 using integer shifts, convexity of log Γ and
concavity of ψ. This does not need a convexity threshold for the zeta family.
The application to a family is kept separate, with its precise input identities.
-/

open Real Set Filter

noncomputable section
namespace Gao

/-- Explicit expression A(q) in Section 4. -/
def upperGap (q : ℝ) : ℝ :=
  q - 1/2 - psi q - log (Gamma q) + 1/2 * log (2 * π) - π^2 / 6

/-- Rough rigorous bounds suffice for sign and existence. -/
theorem endpointConstant_bounds :
    -(4/5 : ℝ) < 1/2 * log (2 * π) - π^2 / 6 ∧
    1/2 * log (2 * π) - π^2 / 6 < -(2/3 : ℝ) := by
  have hlog : log (2 * π) = log 2 + log 2 + log (π / 2) := by
    rw [show 2 * π = 2 * 2 * (π / 2) by ring,
      Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by norm_num)]
  have hl : (1/3 : ℝ) ≤ log (π/2) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < ((3/2 : ℝ)⁻¹) by norm_num)
    rw [Real.log_inv] at h
    exact le_trans (by norm_num at h; linarith : (1/3 : ℝ) ≤ log (3/2))
      (Real.log_le_log (by norm_num) (by linarith [Real.pi_gt_three]))
  have hu : log (π/2) < (51/100 : ℝ) := by
    rw [show π / 2 = 5 / 4 * (2 * π / 5) by ring,
      Real.log_mul (by norm_num) (by positivity)]
    have ha := Real.log_le_sub_one_of_pos (show 0 < (5/4 : ℝ) by norm_num)
    have hb := Real.log_le_sub_one_of_pos (show 0 < 2 * π / 5 by positivity)
    linarith only [Real.pi_lt_d2, ha, hb]
  have hup := mul_pos (sub_pos.mpr Real.pi_lt_d2) (show 0 < 3.15 + π by positivity)
  have hlo := mul_pos (sub_pos.mpr Real.pi_gt_d2) (show 0 < π + 3.14 by positivity)
  constructor
  · linarith only [hlog, hl, Real.log_two_gt_d9, hup]
  · linarith only [hlog, hu, Real.log_two_lt_d9, hlo]

theorem endpointSlope_bounds {q : ℝ} (hq : q ∈ Icc (1 : ℝ) 2) :
    0 < log (Gamma q) - 1/2 * log (2 * π) + π^2 / 6 ∧
    log (Gamma q) - 1/2 * log (2 * π) + π^2 / 6 < 1 := by
  obtain ⟨h1, h2⟩ := hq
  have hlow : -(2/3 : ℝ) ≤ log (Gamma q) := by
    rcases h1.eq_or_lt with he | h
    · rw [← he, Real.Gamma_one, Real.log_one]; norm_num
    have hs := Real.convexOn_log_Gamma.le_slope_of_hasDerivAt
      (show (0 : ℝ) < 1 by norm_num) (show 0 < q by linarith) h
      (hasDerivAt_log_Gamma zero_lt_one)
    rw [psi_one, slope_def_field, Function.comp_apply, Function.comp_apply,
      Real.Gamma_one, Real.log_one, le_div_iff₀ (sub_pos.mpr h)] at hs
    have hh := mul_le_mul_of_nonneg_right Real.eulerMascheroniConstant_lt_two_thirds.le
      (sub_nonneg.mpr h.le)
    linarith only [hs, hh, h2]
  have hupp : log (Gamma q) ≤ 0 := by
    have h := Real.convexOn_log_Gamma.2 (show (0 : ℝ) < 1 by norm_num)
      (show (0 : ℝ) < 2 by norm_num) (sub_nonneg.mpr h2) (sub_nonneg.mpr h1) (by ring)
    simp only [smul_eq_mul, Function.comp_apply, Real.Gamma_one, Real.Gamma_two, Real.log_one,
      mul_zero, add_zero] at h
    rwa [show (2-q) * 1 + (q-1) * 2 = q by ring] at h
  constructor <;> linarith only [hlow, hupp, endpointConstant_bounds.1, endpointConstant_bounds.2]

theorem hasDerivAt_upperGap {q : ℝ} (hq : 0 < q) :
    HasDerivAt upperGap (1 - deriv psi q - psi q) q :=
  (((((hasDerivAt_id' q).sub_const (1/2)).sub (differentiableAt_psi hq).hasDerivAt).sub
    (hasDerivAt_log_Gamma hq)).add_const (1/2 * log (2 * π))).sub_const (π^2 / 6)

theorem upperGap_deriv_lt {q : ℝ} (hq : 0 < q) :
    deriv upperGap q < 1 - log q := by
  rw [(hasDerivAt_upperGap hq).deriv]
  linarith only [log_lt_psi_add_deriv hq]

theorem strictAntiOn_upperGap : StrictAntiOn upperGap (Ici (exp 1)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _)
    (fun q hq => (hasDerivAt_upperGap ((exp_pos 1).trans_le hq)).continuousAt.continuousWithinAt) ?_
  intro q hq
  have he : exp 1 ≤ q := interior_subset hq
  have hq0 := (exp_pos 1).trans_le he
  exact (upperGap_deriv_lt hq0).trans_le (sub_nonpos.mpr ((le_log_iff_exp_le hq0).mpr he))

theorem tendsto_upperGap_atBot : Tendsto upperGap atTop atBot := by
  refine tendsto_atBot.2 fun c => ?_
  filter_upwards [eventually_gt_atTop (exp 2), eventually_ge_atTop (upperGap (exp 2) + exp 2 - c)]
    with q hq hb
  have hdiff : ∀ x ∈ Icc (exp 2) q, DifferentiableAt ℝ upperGap x :=
    fun x hx => (hasDerivAt_upperGap ((exp_pos 2).trans_le hx.1)).differentiableAt
  obtain ⟨x, hx, h⟩ := exists_deriv_eq_slope upperGap hq
    (fun x hx => (hdiff x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hdiff x (Ioo_subset_Icc_self hx)).differentiableWithinAt)
  have hx0 := (exp_pos 2).trans hx.1
  have hl : (2 : ℝ) ≤ log x := (le_log_iff_exp_le hx0).mpr hx.1.le
  have hh : (upperGap q - upperGap (exp 2)) / (q - exp 2) < -1 := by
    linarith only [h, hl, upperGap_deriv_lt hx0]
  rw [div_lt_iff₀ (sub_pos.mpr hq)] at hh
  linarith only [hb, hh]

theorem upperGap_shift_le {q : ℝ} (hq : 0 < q) : upperGap (q + 1) ≤ upperGap q := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
  rw [Real.log_inv, ← one_div] at h
  unfold upperGap
  rw [psi_add_one hq, Real.Gamma_add_one hq.ne',
    Real.log_mul hq.ne' (Real.Gamma_pos_of_pos hq).ne']
  linarith only [h]

private theorem psi_three_eval : psi 3 = 3/2 - Real.eulerMascheroniConstant := by
  rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, psi_add_one (by norm_num : (0 : ℝ) < 1 + 1),
    psi_add_one zero_lt_one, psi_one]
  ring

private theorem logGamma_three : log (Gamma 3) = log 2 := by
  rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num : (2 : ℝ) ≠ 0),
    Real.Gamma_two, mul_one]

private theorem psi_le_on_two_three {q : ℝ} (hq : q ∈ Icc (2 : ℝ) 3) :
    psi q < 1 - (3 - q) / 3 := by
  have hb : psi 3 < 1 := by
    rw [psi_three_eval]
    linarith only [Real.one_half_lt_eulerMascheroniConstant]
  obtain ⟨h2, h3⟩ := hq
  rcases h3.eq_or_lt with he | h
  · rw [he]; linarith
  have hs := strictConcaveOn_psi.slope_anti_adjacent (show 0 < q by linarith)
    (show (0 : ℝ) < 3 + 1 by norm_num) h (by norm_num)
  rw [psi_add_one (by norm_num : (0 : ℝ) < 3), add_sub_cancel_left, add_sub_cancel_left,
    div_one, lt_div_iff₀ (sub_pos.mpr h)] at hs
  linarith only [hb, hs]

private theorem logGamma_le_on_two_three {q : ℝ} (hq : q ∈ Icc (2 : ℝ) 3) :
    log (Gamma q) ≤ (q - 2) * (7/10) := by
  have h := Real.convexOn_log_Gamma.2 (show (0 : ℝ) < 2 by norm_num)
    (show (0 : ℝ) < 3 by norm_num) (sub_nonneg.mpr hq.2) (sub_nonneg.mpr hq.1) (by ring)
  simp only [smul_eq_mul, Function.comp_apply, Real.Gamma_two, Real.log_one,
    mul_zero, zero_add, logGamma_three] at h
  rw [show (3 - q) * 2 + (q - 2) * 3 = q by ring] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [Real.log_two_lt_d9])
    (sub_nonneg.mpr hq.1))

private theorem upperGap_pos_on_two_three {q : ℝ} (hq : q ∈ Icc (2 : ℝ) 3) :
    0 < upperGap q := by
  unfold upperGap
  linarith only [hq.2, psi_le_on_two_three hq, logGamma_le_on_two_three hq,
    endpointConstant_bounds.1]

theorem upperGap_pos_of_le_three {q : ℝ} (hq : 0 < q) (h3 : q ≤ 3) : 0 < upperGap q := by
  rcases le_total 2 q with h | h
  · exact upperGap_pos_on_two_three ⟨h, h3⟩
  apply lt_of_lt_of_le _ (upperGap_shift_le hq)
  rcases le_total 1 q with h1 | h1
  · exact upperGap_pos_on_two_three ⟨by linarith, by linarith⟩
  apply lt_of_lt_of_le _ (upperGap_shift_le (show 0 < q + 1 by linarith))
  exact upperGap_pos_on_two_three ⟨by linarith, by linarith⟩

theorem upperGap_four_neg : upperGap 4 < 0 := by
  have h3 : (1 : ℝ) ≤ log 3 := (le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le
  unfold upperGap
  rw [show (4 : ℝ) = 3 + 1 by norm_num, psi_add_one (by norm_num : (0 : ℝ) < 3),
    psi_three_eval, Real.Gamma_add_one (by norm_num : (3 : ℝ) ≠ 0),
    Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (Real.Gamma_pos_of_pos (by norm_num)).ne',
    logGamma_three]
  linarith only [h3, Real.eulerMascheroniConstant_lt_two_thirds, Real.log_two_gt_d9,
    endpointConstant_bounds.2]

/-- A unique positive root in (3,4), with the correct weak inequality at the root. -/
theorem upperGap_threshold :
    ∃ U ∈ Ioo (3 : ℝ) 4, ∀ q > 0, (upperGap q = 0 ↔ q = U) ∧ (0 ≤ upperGap q ↔ q ≤ U) := by
  have hp : 0 < upperGap 3 := upperGap_pos_of_le_three (by norm_num) le_rfl
  have hn := upperGap_four_neg
  have hc : ContinuousOn upperGap (Icc 3 4) :=
    fun x hx => (hasDerivAt_upperGap (lt_of_lt_of_le (by norm_num) hx.1)).continuousAt.continuousWithinAt
  obtain ⟨U, hU, he⟩ := intermediate_value_Icc' (by norm_num) hc ⟨hn.le, hp.le⟩
  have hl : 3 < U := hU.1.lt_of_ne (by intro h; rw [h, he] at hp; exact lt_irrefl _ hp)
  have hr : U < 4 := hU.2.lt_of_ne (by intro h; rw [← h, he] at hn; exact lt_irrefl _ hn)
  have hu : U ∈ Ici (exp 1) := (Real.exp_one_lt_three.trans hl).le
  refine ⟨U, ⟨hl, hr⟩, ?_⟩
  intro q hq
  rcases lt_trichotomy q U with h | h | h
  · have hpos : 0 < upperGap q := by
      rcases le_total q 3 with h3 | h3
      · exact upperGap_pos_of_le_three hq h3
      · rw [← he]
        exact strictAntiOn_upperGap (Real.exp_one_lt_three.le.trans h3) hu h
    exact ⟨iff_of_false hpos.ne' h.ne, iff_of_true hpos.le h.le⟩
  · subst q
    exact ⟨iff_of_true he rfl, iff_of_true he.ge le_rfl⟩
  · have hneg : upperGap q < 0 := by
      rw [← he]
      exact strictAntiOn_upperGap hu (show exp 1 ≤ q from le_trans hu h.le) h
    exact ⟨iff_of_false hneg.ne h.ne', iff_of_false (not_le.mpr hneg) (not_le.mpr h)⟩

/-- Evaluation of the endpoint difference from the three special values. -/
theorem upperGap_eq_endpointGap {f : ℝ → ℝ} {q : ℝ}
    (h0 : f 0 = Real.eulerMascheroniConstant + 1/2 - q)
    (h1 : f 1 = Real.eulerMascheroniConstant - psi q)
    (hd : deriv f 0 = log (Gamma q) - 1/2 * log (2 * π) + π^2 / 6) :
    upperGap q = f 1 - f 0 - deriv f 0 := by
  rw [upperGap, h0, h1, hd]
  ring

/-- Consequences for a family with these endpoint data. The hypotheses are
spelled out separately from the unconditional zero theorem above. -/
theorem upper_family_threshold {F : ℝ → ℝ → ℝ}
    (hd : ∀ q > 0, ∀ x ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (F q) x)
    (hcv : ∀ q > 0, StrictConvexOn ℝ (Icc 0 1) (deriv (F q)))
    (hgap : ∀ q > 0, upperGap q = F q 1 - F q 0 - deriv (F q) 0) :
    ∃ U ∈ Ioo (3 : ℝ) 4, ∀ q > 0,
      (F q 1 - F q 0 = deriv (F q) 0 ↔ q = U) ∧
      ((∀ s ∈ Ioo (0 : ℝ) 1, F q s < chord (F q) s) ↔ q ≤ U) ∧
      (∀ g, IsLeastAffineMajorant (F q) g ↔ g = chord (F q) ∧ q ≤ U) ∧
      ((¬ ∃ g, IsLeastAffineMajorant (F q) g) ↔ U < q) := by
  obtain ⟨U, hU, h⟩ := upperGap_threshold
  refine ⟨U, hU, ?_⟩
  intro q hq
  obtain ⟨he, hn⟩ := h q hq
  rw [hgap q hq, sub_eq_zero] at he
  rw [hgap q hq, sub_nonneg] at hn
  refine ⟨he, (chord_iff (hd q hq) (hcv q hq)).trans hn, ?_, ?_⟩
  · intro g
    rw [leastAffineMajorant_iff (hd q hq) (hcv q hq), hn]
  · rw [not_exists_leastAffineMajorant_iff (hd q hq) (hcv q hq), ← not_le, hn, not_le]


/-- The manuscript's logarithm enclosure. The rational arguments 0.222 and
2/9 lie on opposite sides of (π - 2)/(π + 2). -/
theorem log_two_pi_bounds : (1.837 : ℝ) < log (2 * π) ∧ log (2 * π) < 1.839 := by
  have he : log (2 * π) = log 2 + log 2 + log (π / 2) := by
    rw [show 2 * π = 2 * 2 * (π / 2) by ring,
      Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by norm_num)]
  have hl := Real.sum_range_le_log_div (show (0 : ℝ) ≤ 0.222 by norm_num) (by norm_num) 2
  have hu := Real.log_div_le_sum_range_add (show (0 : ℝ) ≤ 2/9 by norm_num) (by norm_num) 3
  have hm := Real.log_le_log (show 0 < (1 + (0.222 : ℝ)) / (1 - 0.222) by norm_num)
    (show (1 + (0.222 : ℝ)) / (1 - 0.222) ≤ π / 2 by linarith [Real.pi_gt_d4])
  have hn := Real.log_le_log (show 0 < π / 2 by positivity)
    (show π / 2 ≤ (1 + (2/9 : ℝ)) / (1 - 2/9) by linarith [Real.pi_lt_d4])
  norm_num [Finset.sum_range_succ] at hl hu hm hn
  constructor
  · linarith only [he, hl, hm, Real.log_two_gt_d9]
  · linarith only [he, hu, hn, Real.log_two_lt_d9]


/-- The coefficient produced by differentiating the reflection formula at 1/2. -/
def reflectionCoefficient : ℝ :=
  1/2 * (log (2 * π) + Real.eulerMascheroniConstant + 2 * log 2 + π / 2)

theorem reflectionCoefficient_bounds :
    (2.68 : ℝ) < reflectionCoefficient ∧ reflectionCoefficient < 2.69 := by
  unfold reflectionCoefficient
  constructor
  · linarith only [log_two_pi_bounds.1, euler_gamma_bounds.1, Real.log_two_gt_d9, Real.pi_gt_d4]
  · linarith only [log_two_pi_bounds.2, euler_gamma_bounds.2, Real.log_two_lt_d9, Real.pi_lt_d4]


end Gao
