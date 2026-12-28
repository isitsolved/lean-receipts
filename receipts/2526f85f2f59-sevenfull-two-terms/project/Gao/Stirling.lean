import Gao.Function
import Gao.EMModel
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Stirling's formula on the positive real axis and the left endpoint slope

The digamma estimates imply that the corrected log-Gamma is decreasing.
Thus the integer Stirling limit determines the real limit, which in turn
fixes the constant in the endpoint slope by the unit shift.
-/

open Set Filter Real MeasureTheory
open scoped Topology

noncomputable section
namespace Gao

def stirlingError (x : ℝ) := log (Gamma x) - (x - 1/2) * log x + x

theorem stirlingError_hasDeriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt stirlingError (psi x - log x + (1/x)/2) x := by
  have hid := hasDerivAt_id' x
  apply (((hasDerivAt_log_Gamma hx).sub
    ((hid.sub_const (1/2)).mul (Real.hasDerivAt_log hx.ne'))).add hid).congr_deriv
  field_simp
  ring

theorem strictAntiOn_stirlingError : StrictAntiOn stirlingError (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · exact fun _ hx => (stirlingError_hasDeriv hx).continuousAt.continuousWithinAt
  · intro x hx
    have hp : 0 < x := interior_subset hx
    have h := (psi_unit_bounds hp).2
    rw [psi_add_one hp] at h
    rw [(stirlingError_hasDeriv hp).deriv]
    linarith

theorem tendsto_stirlingError_nat :
    Tendsto (fun n : ℕ => stirlingError n) atTop (𝓝 (log (2*π)/2)) := by
  have h := (Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)).add_const (log 2/2)
  rw [Real.log_sqrt Real.pi_pos.le,
    show log π / 2 + log 2 / 2 = log (2*π) / 2 by
      rw [Real.log_mul (by norm_num) Real.pi_pos.ne']; ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hg := log_Gamma_add_one hp
  rw [Function.comp_apply, Function.comp_apply, Real.Gamma_nat_eq_factorial] at hg
  rw [Stirling.log_stirlingSeq_formula, Real.log_mul (by norm_num) hp.ne',
    Real.log_div hp.ne' (Real.exp_pos _).ne', Real.log_exp, hg, stirlingError]
  ring

/-- Real Stirling formula with the exact constant. -/
theorem tendsto_stirlingError :
    Tendsto stirlingError atTop (𝓝 (log (2*π)/2)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_stirlingError_nat.comp tendsto_nat_ceil_atTop)
    (tendsto_stirlingError_nat.comp tendsto_nat_floor_atTop) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact strictAntiOn_stirlingError.antitoneOn hx (hx.trans_le (Nat.le_ceil x)) (Nat.le_ceil x)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hp := zero_lt_one.trans_le hx
    have hn : 0 < (⌊x⌋₊:ℝ) := Nat.cast_pos.mpr (Nat.floor_pos.mpr hx)
    exact strictAntiOn_stirlingError.antitoneOn hn hp (Nat.floor_le hp.le)

theorem emMoment_zero_decay {q : ℝ} (hq : 0 < q) :
    |emMoment q 0 0| ≤ q^(-(2:ℝ)) / 40 := by
  have he : (-3:ℝ) < -1 := by norm_num
  calc
    _ ≤ ∫ x in Ioi q, x^(-3:ℝ) / 20 := by
      rw [emMoment, ← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt he hq).div_const 20)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hp := hq.trans (mem_Ioi.mp hx)
      rw [emKernel, pow_zero, mul_one, zero_add, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg hp.le _)]
      exact (mul_le_mul_of_nonneg_right (bernoulliThree_fract_bound _).le
        (Real.rpow_nonneg hp.le _)).trans_eq (by ring)
    _ = _ := by
      rw [integral_div, integral_Ioi_rpow_of_lt he hq, show (-3:ℝ)+1 = -2 by norm_num]
      ring

theorem tendsto_emRemainder_deriv_zero :
    Tendsto (fun q => deriv (emRemainder q) 0) atTop (𝓝 0) := by
  have hu : Tendsto (fun q : ℝ => q^(-(2:ℝ)) / 40) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (show (0:ℝ) < 2 by norm_num)).div_const 40
  have h : Tendsto (fun q => emMoment q 0 0) atTop (𝓝 0) := by
    have hl := hu.neg
    rw [neg_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
      exact (abs_le.mp (emMoment_zero_decay hq)).1
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
      exact (abs_le.mp (emMoment_zero_decay hq)).2
  have ht := h.const_mul (-(1/3))
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with q hq using (emRemainder_deriv_zero hq).symm

/-- A function invariant under the unit shift is determined by its limit at infinity. -/
theorem eq_of_shift_limit {g : ℝ → ℝ} {c q : ℝ}
    (hs : ∀ x > 0, g (x+1) = g x) (hl : Tendsto g atTop (𝓝 c)) (hq : 0 < q) :
    g q = c := by
  have hn (n : ℕ) : g (q+n) = g q := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc, hs _ (by positivity), ih]
  have ht : Tendsto (fun n : ℕ => q+n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have h : Tendsto (fun _ : ℕ => g q) atTop (𝓝 c) :=
    (hl.comp ht).congr' (Eventually.of_forall hn)
  exact tendsto_nhds_unique tendsto_const_nhds h

/-- Identifying the function and the Bernoulli-integral expression near
zero suffices for the endpoint slope. The exact constant is obtained here
without an assumed zeta derivative formula. -/
theorem deriv_F_zero_of_em
    (hem : ∀ q : ℝ, 1 ≤ q → F q =ᶠ[𝓝 0] emModel q) {q : ℝ} (hq : 0 < q) :
    deriv (F q) 0 = log (Gamma q) - 1/2 * log (2*π) + π^2/6 := by
  let g := fun x => deriv (F x) 0 - log (Gamma x)
  have hs (x : ℝ) (hx : 0 < x) : g (x+1) = g x := by
    have h := log_Gamma_add_one hx
    simp only [Function.comp_apply] at h
    dsimp only [g]
    rw [deriv_F_shift hx (by norm_num), neg_zero, Real.rpow_zero, h]
    ring
  have hpow : Tendsto (fun x : ℝ => 1 / (12*x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
  have hl : Tendsto g atTop (𝓝 (π^2/6 - log (2*π)/2)) := by
    have ht := (((tendsto_const_nhds (x := π^2/6)).sub tendsto_stirlingError).add hpow).add
      tendsto_emRemainder_deriv_zero
    rw [add_zero, add_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    dsimp only [g, stirlingError]
    rw [(hem x hx).deriv_eq, emModel_deriv_zero hx]
    ring
  have h := eq_of_shift_limit hs hl hq
  dsimp only [g] at h
  linarith

end Gao
