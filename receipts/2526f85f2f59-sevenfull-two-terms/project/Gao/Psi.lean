import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Real digamma function on the positive axis

We use the logarithmic derivative of Mathlib's Gamma. Starting from
Bohr–Mollerup convexity and the recurrence, we prove strict concavity
by translating a Jensen difference by natural numbers.
-/

open Real Set Filter
open scoped Topology

namespace Gao

noncomputable def psi (q : ℝ) : ℝ := deriv Real.Gamma q / Real.Gamma q

variable {x y : ℝ}

theorem analyticAt_Gamma_pos (hx : 0 < x) : AnalyticAt ℝ Real.Gamma x := by
  have h : AnalyticAt ℂ Complex.Gamma (x : ℂ) := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    have hr : 0 < (x : ℂ).re := hx
    filter_upwards [Complex.continuous_re.continuousAt.eventually (eventually_gt_nhds hr)]
      with z hz
    apply Complex.differentiableAt_Gamma
    intro n hn
    rw [hn, Complex.neg_re, Complex.natCast_re] at hz
    exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg n))) hz
  exact h.contDiffAt.real_of_complex.analyticAt

theorem analyticAt_psi (hx : 0 < x) : AnalyticAt ℝ psi x := by
  have h := analyticAt_Gamma_pos hx
  exact h.deriv.div h (Real.Gamma_pos_of_pos hx).ne'

theorem differentiableAt_psi (hx : 0 < x) : DifferentiableAt ℝ psi x :=
  (analyticAt_psi hx).differentiableAt

theorem hasDerivAt_log_Gamma (hx : 0 < x) :
    HasDerivAt (Real.log ∘ Real.Gamma) (psi x) x :=
  (analyticAt_Gamma_pos hx).differentiableAt.hasDerivAt.log (Real.Gamma_pos_of_pos hx).ne'

theorem psi_one : psi 1 = -Real.eulerMascheroniConstant := by
  rw [psi, Real.hasDerivAt_Gamma_one.deriv, Real.Gamma_one, div_one]

theorem psi_half : psi (1/2) = -Real.eulerMascheroniConstant - 2 * Real.log 2 := by
  rw [psi, Real.hasDerivAt_Gamma_one_half.deriv, Real.Gamma_one_half_eq]
  have h : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [div_eq_iff h.ne']
  ring

theorem log_Gamma_add_one (hx : 0 < x) :
    (Real.log ∘ Real.Gamma) (x+1) = (Real.log ∘ Real.Gamma) x + Real.log x := by
  simp only [Function.comp_apply, Real.Gamma_add_one hx.ne',
    Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne', add_comm]

theorem psi_add_one (hx : 0 < x) : psi (x+1) = psi x + 1/x := by
  have hx' : 0 < x + 1 := by linarith
  have h : (fun t => (Real.log ∘ Real.Gamma) (t + 1)) =ᶠ[𝓝 x]
      (fun t => (Real.log ∘ Real.Gamma) t + Real.log t) := by
    filter_upwards [eventually_gt_nhds hx] with t ht using log_Gamma_add_one ht
  have e := h.deriv_eq
  rw [deriv_comp_add_const, (hasDerivAt_log_Gamma hx').deriv,
    deriv_fun_add (hasDerivAt_log_Gamma hx).differentiableAt (Real.differentiableAt_log hx.ne'),
    (hasDerivAt_log_Gamma hx).deriv, Real.deriv_log, ← one_div] at e
  exact e

theorem monotoneOn_psi : MonotoneOn psi (Ioi 0) := by
  intro x hx y hy hxy
  rw [← (hasDerivAt_log_Gamma hx).deriv, ← (hasDerivAt_log_Gamma hy).deriv]
  exact Real.convexOn_log_Gamma.monotoneOn_deriv
    (fun _ ht => (hasDerivAt_log_Gamma ht).differentiableAt) hx hy hxy

theorem strictMonoOn_psi : StrictMonoOn psi (Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  have hm := monotoneOn_psi (show (0 : ℝ) < x + 1 by linarith)
    (show (0 : ℝ) < y + 1 by linarith) (by linarith)
  rw [psi_add_one hx, psi_add_one hy] at hm
  linarith [one_div_lt_one_div_of_lt hx hxy]

theorem strictConvexOn_log_Gamma : StrictConvexOn ℝ (Ioi 0) (Real.log ∘ Real.Gamma) := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0)
  · exact fun _ hx => (hasDerivAt_log_Gamma hx).continuousAt.continuousWithinAt
  · intro x hx y hy hxy
    have hx' := interior_subset hx
    have hy' := interior_subset hy
    rw [(hasDerivAt_log_Gamma hx').deriv, (hasDerivAt_log_Gamma hy').deriv]
    exact strictMonoOn_psi hx' hy' hxy

private theorem log_Gamma_slope (hx : 0 < x) :
    slope (Real.log ∘ Real.Gamma) x (x + 1) = Real.log x := by
  rw [slope_def_field, log_Gamma_add_one hx, add_sub_cancel_left, add_sub_cancel_left, div_one]

theorem psi_lt_log (hx : 0 < x) : psi x < Real.log x := by
  have h := strictConvexOn_log_Gamma.deriv_lt_slope hx
    (show 0 < x + 1 by linarith) (by linarith) (hasDerivAt_log_Gamma hx).differentiableAt
  rwa [(hasDerivAt_log_Gamma hx).deriv, log_Gamma_slope hx] at h

theorem log_lt_psi_add_one (hx : 0 < x) : Real.log x < psi (x + 1) := by
  have hx' : 0 < x + 1 := by linarith
  have h := strictConvexOn_log_Gamma.slope_lt_deriv hx hx' (by linarith)
    (hasDerivAt_log_Gamma hx').differentiableAt
  rwa [(hasDerivAt_log_Gamma hx').deriv, log_Gamma_slope hx] at h

/-- A recurrence criterion for strict concavity. After translation the
Jensen difference is strictly increasing and has upper bounds tending to zero. -/
private theorem concave_by_translation {f g h : ℝ → ℝ}
    (hrec : ∀ u > 0, f (u + 1) = f u + h u)
    (hh : StrictConvexOn ℝ (Ioi 0) h) (hg : ConcaveOn ℝ (Ioi 0) g)
    (hupper : ∀ u > 0, f u ≤ g u)
    (hlower : ∀ u > 0, g (u+1) ≤ f (u+1) + 1/u) :
    StrictConcaveOn ℝ (Ioi 0) f := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  change 0 < x at hx
  change 0 < y at hy
  simp only [smul_eq_mul]
  let z := a * x + b * y
  have hz : 0 < z := add_pos (mul_pos ha hx) (mul_pos hb hy)
  have hcomb (u : ℝ) : a * (x + u) + b * (y + u) = z + u := by
    dsimp [z]
    linear_combination u * hab
  let J : ℕ → ℝ := fun n => a * f (x+n) + b * f (y+n) - f (z+n)
  have hmono : StrictMono J := by
    apply strictMono_nat_of_lt_succ
    intro n
    have hxn : 0 < x + n := by positivity
    have hyn : 0 < y + n := by positivity
    have hzn : 0 < z + n := by positivity
    have hj := hh.2 hxn hyn (fun e => hxy (add_right_cancel e)) ha hb hab
    simp only [smul_eq_mul, hcomb] at hj
    dsimp [J]
    rw [Nat.cast_succ, ← add_assoc x, ← add_assoc y, ← add_assoc z,
      hrec _ hxn, hrec _ hyn, hrec _ hzn]
    linarith
  have hbound (n : ℕ) : J (n+1) ≤ 1 / (z + n) := by
    let u : ℝ := (n : ℝ) + 1
    have hu : 0 < u := by dsimp [u]; positivity
    have hx' : 0 < x + u := add_pos hx hu
    have hy' : 0 < y + u := add_pos hy hu
    have hj := hg.2 hx' hy' ha.le hb.le hab
    simp only [smul_eq_mul, hcomb] at hj
    have hl : g (z + u) ≤ f (z + u) + 1 / (z + n) := by
      dsimp [u]
      rw [← add_assoc z]
      exact hlower _ (by positivity)
    dsimp [J]
    rw [Nat.cast_succ]
    change a * f (x + u) + b * f (y + u) - f (z + u) ≤ _
    linarith [mul_le_mul_of_nonneg_left (hupper _ hx') ha.le,
      mul_le_mul_of_nonneg_left (hupper _ hy') hb.le]
  suffices J 0 < 0 by simpa [J, z, sub_neg] using this
  by_contra! h0
  have h1 : 0 < J 1 := h0.trans_lt (hmono Nat.zero_lt_one)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt h1
  have hle : J 1 ≤ J ((n+1)+1) := hmono.monotone (by omega)
  have hu : 1 / (z + ((n+1 : ℕ) : ℝ)) ≤ 1 / ((n : ℝ) + 1) := by
    rw [Nat.cast_succ]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  exact hn.not_ge (hle.trans ((hbound (n+1)).trans hu))

theorem strictConcaveOn_psi : StrictConcaveOn ℝ (Ioi 0) psi := by
  apply concave_by_translation (g := Real.log) (h := fun x => 1 / x)
    (fun _ hu => psi_add_one hu) _ strictConcaveOn_log_Ioi.concaveOn
    (fun _ hu => (psi_lt_log hu).le)
  · intro u hu
    have hu' : 0 < u + 1 := by linarith
    have h := log_lt_psi_add_one hu'
    rw [psi_add_one hu'] at h
    exact h.le.trans (add_le_add_right (one_div_le_one_div_of_le hu (by linarith)) _)
  · simpa only [one_div, zpow_neg_one] using
      (strictConvexOn_zpow (m := -1) (by decide) (by decide))

theorem inv_lt_deriv_psi (hx : 0 < x) : 1/x < deriv psi x := by
  have h := strictConcaveOn_psi.slope_lt_deriv hx (show 0 < x + 1 by linarith)
    (by linarith) (differentiableAt_psi hx)
  rwa [slope_def_field, psi_add_one hx, add_sub_cancel_left, add_sub_cancel_left, div_one] at h

theorem deriv_psi_add_one_lt (hx : 0 < x) : deriv psi (x+1) < 1/x := by
  have hx' : 0 < x + 1 := by linarith
  have h := strictConcaveOn_psi.deriv_lt_slope hx hx' (by linarith) (differentiableAt_psi hx')
  rwa [slope_def_field, psi_add_one hx, add_sub_cancel_left, add_sub_cancel_left, div_one] at h

theorem log_lt_psi_add_deriv (hx : 0 < x) : Real.log x < psi x + deriv psi x := by
  have h := log_lt_psi_add_one hx
  rw [psi_add_one hx] at h
  linarith [inv_lt_deriv_psi hx]

private theorem differentiate_recurrence {f : ℝ → ℝ} (n : ℕ) (c : ℝ)
    (hrec : ∀ u > 0, f (u+1) = f u + c / u^(n+1))
    (hf : DifferentiableAt ℝ f x) (hx : 0 < x) :
    deriv f (x+1) = deriv f x + (-((n:ℝ)+1)*c) / x^(n+2) := by
  have he : (fun u => f (u+1)) =ᶠ[𝓝 x] (fun u => f u + c / u^(n+1)) := by
    filter_upwards [eventually_gt_nhds hx] with u hu using hrec u hu
  have hd := (hasDerivAt_const x c).fun_div (hasDerivAt_pow (n+1) x)
    (pow_ne_zero (n+1) hx.ne')
  rw [← deriv_comp_add_const, he.deriv_eq, (hf.hasDerivAt.fun_add hd).deriv]
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ, zero_mul, zero_sub]
  have hn := pow_ne_zero n hx.ne'
  field_simp

theorem deriv_psi_add_one (hx : 0 < x) :
    deriv psi (x+1) = deriv psi x - 1/x^2 := by
  have h := differentiate_recurrence (f := psi) 0 1
    (fun _ ht => by simpa only [zero_add, pow_one] using psi_add_one ht)
    (differentiableAt_psi hx) hx
  norm_num [sub_eq_add_neg, neg_div] at h ⊢
  exact h

theorem deriv2_psi_add_one (hx : 0 < x) :
    deriv (deriv psi) (x+1) = deriv (deriv psi) x + 2/x^3 := by
  have h := differentiate_recurrence (f := deriv psi) 1 (-1)
    (fun _ ht => by simpa only [neg_div, sub_eq_add_neg] using deriv_psi_add_one ht)
    (analyticAt_psi hx).deriv.differentiableAt hx
  norm_num at h
  exact h

theorem deriv3_psi_add_one (hx : 0 < x) :
    deriv (deriv (deriv psi)) (x+1) = deriv (deriv (deriv psi)) x - 6/x^4 := by
  have h := differentiate_recurrence (f := deriv (deriv psi)) 2 2
    (fun _ ht => deriv2_psi_add_one ht) (analyticAt_psi hx).deriv.deriv.differentiableAt hx
  norm_num [sub_eq_add_neg, neg_div] at h ⊢
  exact h

theorem strictConvexOn_deriv_psi : StrictConvexOn ℝ (Ioi 0) (deriv psi) := by
  apply neg_strictConcaveOn_iff.mp
  refine concave_by_translation (g := fun _ => 0) (h := fun x => 1 / x^2)
    ?_ ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Pi.neg_apply, deriv_psi_add_one hu]
    ring
  · have h := strictConvexOn_zpow (m := -((2:ℕ) : ℤ)) (by decide) (by decide)
    simpa only [zpow_neg, zpow_natCast, one_div] using h
  · exact concaveOn_const _ (convex_Ioi 0)
  · intro u hu
    exact neg_nonpos.mpr ((one_div_pos.mpr hu).trans (inv_lt_deriv_psi hu)).le
  · intro u hu
    simp only [Pi.neg_apply]
    linarith [deriv_psi_add_one_lt hu]

theorem strictMonoOn_deriv2_psi : StrictMonoOn (deriv (deriv psi)) (Ioi 0) :=
  strictConvexOn_deriv_psi.strictMonoOn_deriv
    (fun _ hx => (analyticAt_psi hx).deriv.differentiableAt)

/-- A lower bound from the first term of the third polygamma function.
This proof uses convexity instead of differentiating an infinite series. -/
theorem deriv3_psi_ge (hx : 0 < x) : 6/x^4 ≤ deriv (deriv (deriv psi)) x := by
  have hx' : 0 < x + 1 := by linarith
  have h : 0 ≤ deriv (deriv (deriv psi)) (x+1) := by
    rw [← derivWithin_of_isOpen isOpen_Ioi hx']
    exact strictMonoOn_deriv2_psi.monotoneOn.derivWithin_nonneg
  rw [deriv3_psi_add_one hx] at h
  exact sub_nonneg.mp h

theorem deriv3_psi_two_sub_ge (hs : x ∈ Icc (0 : ℝ) 1) :
    6/16 ≤ deriv (deriv (deriv psi)) (2-x) := by
  have hu : 0 < 2 - x := by linarith [hs.2]
  have hp : (2-x)^4 ≤ (2:ℝ)^4 :=
    pow_le_pow_left₀ hu.le (by linarith [hs.1]) 4
  have hv : (2-x)^4 ≤ 16 := by norm_num at hp; exact hp
  exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) hv).trans (deriv3_psi_ge hu)

/-- The constant corresponding to `2 (ζ(3) - 1)` in the curvature estimate. -/
theorem neg_deriv2_psi_two_bounds :
    38/100 < -deriv (deriv psi) 2 ∧ -deriv (deriv psi) 2 < 42/100 := by
  have hl := strictConvexOn_deriv_psi.slope_lt_deriv
    (show (0 : ℝ) < 4 by norm_num) (show (0 : ℝ) < 5 by norm_num) (by norm_num)
    (analyticAt_psi (by norm_num : (0 : ℝ) < 5)).deriv.differentiableAt
  have hu := strictConvexOn_deriv_psi.deriv_lt_slope
    (show (0 : ℝ) < 5 by norm_num) (show (0 : ℝ) < 6 by norm_num) (by norm_num)
    (analyticAt_psi (by norm_num : (0 : ℝ) < 5)).deriv.differentiableAt
  rw [slope_def_field] at hl hu
  have h2 := deriv2_psi_add_one (show (0 : ℝ) < 2 by norm_num)
  have h3 := deriv2_psi_add_one (show (0 : ℝ) < 3 by norm_num)
  have h4 := deriv2_psi_add_one (show (0 : ℝ) < 4 by norm_num)
  have h45 := deriv_psi_add_one (show (0 : ℝ) < 4 by norm_num)
  have h56 := deriv_psi_add_one (show (0 : ℝ) < 5 by norm_num)
  norm_num at h2 h3 h4 h45 h56 hl hu
  constructor <;> linarith

theorem log_Gamma_neg (hx : x ∈ Ioo (1 : ℝ) 2) : Real.log (Real.Gamma x) < 0 := by
  have h := strictConvexOn_log_Gamma.2 (show (0 : ℝ) < 1 by norm_num)
    (show (0 : ℝ) < 2 by norm_num) (by norm_num) (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)
    (by ring)
  simp only [smul_eq_mul, Function.comp_apply, Real.Gamma_one, Real.Gamma_two,
    Real.log_one, mul_zero, add_zero] at h
  rwa [show (2-x)*1+(x-1)*2 = x by ring] at h

theorem gamma_sub_psi_gt_one (hx : 1 < x) (hb : x ≤ Real.eulerMascheroniConstant + 1/2) :
    1 < Real.eulerMascheroniConstant - psi x := by
  have hder : deriv psi 1 < 2 := by
    have h := deriv_psi_add_one_lt (show (0 : ℝ) < 1 by norm_num)
    rw [deriv_psi_add_one zero_lt_one] at h
    linarith
  have hs := strictConcaveOn_psi.slope_lt_deriv (show (0 : ℝ) < 1 from zero_lt_one)
    (zero_lt_one.trans hx) hx
    (differentiableAt_psi zero_lt_one)
  rw [slope_def_field, psi_one] at hs
  have h := (div_lt_iff₀ (sub_pos.mpr hx)).mp (hs.trans hder)
  linarith

theorem gamma_half_mem : Real.eulerMascheroniConstant + 1/2 ∈ Ioo (1 : ℝ) 2 :=
  ⟨by linarith [Real.one_half_lt_eulerMascheroniConstant],
   by linarith [Real.eulerMascheroniConstant_lt_two_thirds]⟩

/-- Telescope the recurrence and control the tail by the adjacent secant. -/
theorem hasSum_trigamma (hx : 0 < x) :
    HasSum (fun n : ℕ => 1 / (x + n)^2) (deriv psi x) := by
  have htail : Tendsto (fun n : ℕ => deriv psi (x + n)) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_atTop_nhds_zero_nat ?_ ?_
    · filter_upwards with n
      exact le_trans (by positivity : 0 ≤ 1/(x + ((n+1:ℕ) : ℝ)))
        (inv_lt_deriv_psi (by positivity)).le
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
      exact (deriv_psi_add_one_lt (show 0 < x + n by positivity)).le.trans
        (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hfin (n : ℕ) :
      ∑ i ∈ Finset.range n, 1 / (x + i)^2 = deriv psi x - deriv psi (x + n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ, ← add_assoc,
        deriv_psi_add_one (show 0 < x + n by positivity)]
      ring
  rw [hasSum_iff_tendsto_nat_of_nonneg (by intro n; positivity)]
  simp_rw [hfin]
  simpa only [sub_zero] using (tendsto_const_nhds (x := deriv psi x)).sub htail

theorem deriv_psi_one : deriv psi 1 = Real.pi^2 / 6 := by
  apply (hasSum_trigamma (show (0 : ℝ) < 1 by norm_num)).unique
  simpa [add_comm] using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two

theorem deriv_psi_half : deriv psi (1/2) = Real.pi^2 / 2 := by
  have h : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ)^2)
      (Real.pi^2 / 6 / 4 + deriv psi (1/2) / 4) := by
    apply HasSum.even_add_odd
    · refine (hasSum_zeta_two.div_const 4).congr_fun ?_
      intro n
      push_cast
      rw [div_div]
      congr 1
      ring
    · refine ((hasSum_trigamma (show (0 : ℝ) < 1/2 by norm_num)).div_const 4).congr_fun ?_
      intro n
      push_cast
      rw [div_div]
      congr 1
      ring
  linarith [h.unique hasSum_zeta_two]

/-- Apply the mean value theorem to log Γ after subtracting a quadratic. -/
private theorem log_Gamma_quadratic_mvt (hx : 0 < x) (k : ℝ) :
    ∃ t ∈ Ioo x (x+1), psi t - k*(t-x) = Real.log x - k/2 := by
  let f := fun t => (Real.log ∘ Real.Gamma) t - k/2*(t-x)^2
  let df := fun t => psi t - k*(t-x)
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt f (df t) t := by
    have h := ((((hasDerivAt_id' t).sub_const x).pow 2).const_mul (k/2))
    apply ((hasDerivAt_log_Gamma ht).sub h).congr_deriv
    dsimp [df]
    ring
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f df (show x < x+1 by linarith)
    (fun t ht => (hd t (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => hd t (hx.trans ht.1))
  refine ⟨t, ht, he.trans ?_⟩
  dsimp only [f]
  rw [log_Gamma_add_one hx, add_sub_cancel_left, div_one]
  ring

theorem psi_unit_bounds (hx : 0 < x) :
    Real.log x + (1/(x+1))/2 < psi (x+1) ∧ psi (x+1) < Real.log x + (1/x)/2 := by
  have hx' : 0 < x + 1 := by linarith
  constructor
  · obtain ⟨t, ht, he⟩ := log_Gamma_quadratic_mvt hx (1/(x+1))
    have h := strictConcaveOn_psi.deriv_lt_slope (hx.trans ht.1) hx' ht.2
      (differentiableAt_psi hx')
    rw [slope_def_field] at h
    have hs := (lt_div_iff₀ (sub_pos.mpr ht.2)).mp ((inv_lt_deriv_psi hx').trans h)
    linarith
  · obtain ⟨t, ht, he⟩ := log_Gamma_quadratic_mvt hx (1/x)
    have h := strictConcaveOn_psi.secant_strict_mono hx (hx.trans ht.1) hx' ht.1.ne'
      (by linarith) ht.2
    rw [psi_add_one hx, add_sub_cancel_left, add_sub_cancel_left, div_one] at h
    have hs := (lt_div_iff₀ (sub_pos.mpr ht.1)).mp h
    rw [psi_add_one hx]
    linarith

theorem psi_nat_add_one (n : ℕ) :
    psi (n+1) = -Real.eulerMascheroniConstant + harmonic n := by
  rw [psi, Real.deriv_Gamma_nat, Real.Gamma_nat_eq_factorial]
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [mul_comm, mul_div_cancel_right₀ _ hn]

theorem euler_gamma_bounds :
    577/1000 < Real.eulerMascheroniConstant ∧ Real.eulerMascheroniConstant < 578/1000 := by
  have h := psi_unit_bounds (show (0 : ℝ) < (32 : ℕ) by norm_num)
  have he : Real.log (32:ℕ) = 5 * Real.log 2 := by
    rw [show ((32:ℕ):ℝ) = (2:ℝ)^5 by norm_num, Real.log_pow]
    norm_num
  rw [psi_nat_add_one, he] at h
  norm_num at h
  constructor <;> linarith [h.1, h.2, Real.log_two_gt_d9, Real.log_two_lt_d9]

end Gao
