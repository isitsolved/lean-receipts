import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gao's convexity test and quadratic lower estimate

All endpoint derivatives below are derivatives of functions on ℝ. The hypotheses
explicitly require differentiability where a degenerate value of `deriv` might matter.
No continuity of the second derivative is needed for the necessity direction.
-/

open Set Filter Topology

namespace Gao

variable {f : ℝ → ℝ}

/-- Positivity of the third derivative on the interior makes the second
derivative strictly increasing up to the endpoints. -/
theorem strictMonoOn_deriv2_of_third
    (hc : ContinuousOn (deriv (deriv f)) (Icc 0 1))
    (h3 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < deriv (deriv (deriv f)) x) :
    StrictMonoOn (deriv (deriv f)) (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
  rwa [interior_Icc]

/-- Strict convexity persists in the boundary case `f''(0) = 0`. -/
theorem strictConvexOn_unit_of_deriv2_zero_nonneg
    (hf : ∀ x ∈ Icc 0 1, DifferentiableAt ℝ f x)
    (hm : StrictMonoOn (deriv (deriv f)) (Icc 0 1))
    (h0 : 0 ≤ deriv (deriv f) 0) :
    StrictConvexOn ℝ (Icc 0 1) f := by
  refine strictConvexOn_of_deriv2_pos (convex_Icc _ _)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt) ?_
  rw [interior_Icc]
  intro x hx
  exact h0.trans_lt (hm (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hx) hx.1)

/-- Necessity even if convexity is assumed only on the open interval.
Apply the derivative sign theorem at an accumulation point of the open interval. -/
theorem deriv2_zero_nonneg_of_convexOn_unit
    (hf : ∀ x ∈ Ioo 0 1, DifferentiableAt ℝ f x)
    (hd : DifferentiableAt ℝ (deriv f) 0)
    (hc : ConvexOn ℝ (Ioo 0 1) f) :
    0 ≤ deriv (deriv f) 0 := by
  apply hd.hasDerivAt.hasDerivWithinAt.nonneg_of_monotoneOn _ (hc.monotoneOn_deriv hf)
  apply accPt_principal_iff_nhdsWithin.mpr
  have hdiff : Ioo (0 : ℝ) 1 \ {0} = Ioo 0 1 := by
    exact Subset.antisymm diff_subset (fun x hx => ⟨hx, hx.1.ne'⟩)
  rw [hdiff, nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
  infer_instance

/-- The exact open-interval convexity criterion of Section 3. -/
theorem strictConvexOn_unit_iff
    (hf : ∀ x ∈ Icc 0 1, DifferentiableAt ℝ f x)
    (hf' : ∀ x ∈ Icc 0 1, DifferentiableAt ℝ (deriv f) x)
    (hm : StrictMonoOn (deriv (deriv f)) (Icc 0 1)) :
    StrictConvexOn ℝ (Ioo 0 1) f ↔ 0 ≤ deriv (deriv f) 0 := by
  constructor
  · intro hc
    exact deriv2_zero_nonneg_of_convexOn_unit (fun x hx => hf x (Ioo_subset_Icc_self hx))
      (hf' 0 (left_mem_Icc.mpr zero_le_one)) hc.convexOn
  · intro h0
    exact (strictConvexOn_unit_of_deriv2_zero_nonneg hf hm h0).subset
      Ioo_subset_Icc_self (convex_Ioo _ _)

/-- The increase argument on the base parameter interval. -/
theorem deriv_pos_of_strictConvexOn_unit
    (hf : ∀ x ∈ Icc 0 1, DifferentiableAt ℝ f x)
    (hc : StrictConvexOn ℝ (Icc 0 1) f)
    (h0 : 0 < deriv f 0) :
    ∀ x ∈ Icc 0 1, 0 < deriv f x := by
  intro x hx
  exact h0.trans_le ((hc.strictMonoOn_deriv hf).monotoneOn
    (left_mem_Icc.mpr zero_le_one) hx hx.1)

/-- Second-order support inequality with a constant lower curvature bound.
Subtract a quadratic and use the two supporting-slope inequalities for a
convex differentiable function. -/
theorem quadratic_support {c : ℝ}
    (hf : ∀ x ∈ Icc 0 1, DifferentiableAt ℝ f x)
    (hf' : ∀ x ∈ Icc 0 1, DifferentiableAt ℝ (deriv f) x)
    (hc : ∀ x ∈ Ioo 0 1, c ≤ deriv (deriv f) x)
    {a x : ℝ} (ha : a ∈ Icc 0 1) (hx : x ∈ Icc 0 1) :
    f a + (x - a) * deriv f a + c / 2 * (x - a) ^ 2 ≤ f x := by
  let g := fun t => f t - c / 2 * (t - a) ^ 2
  let g' := fun t => deriv f t - c * (t - a)
  let g'' := fun t => deriv (deriv f) t - c
  have hg : ∀ t ∈ Icc 0 1, HasDerivAt g (g' t) t := by
    intro t ht
    have hquad : HasDerivAt (fun z => c / 2 * (z - a) ^ 2) (c * (t - a)) t := by
      convert (((hasDerivAt_id' t).sub_const a).fun_pow 2).const_mul (c / 2) using 1
      ring
    exact (hf t ht).hasDerivAt.sub hquad
  have hg' : ∀ t ∈ Icc 0 1, HasDerivAt g' (g'' t) t := by
    intro t ht
    have hlin : HasDerivAt (fun z => c * (z - a)) c t := by
      simpa using ((hasDerivAt_id' t).sub_const a).const_mul c
    exact (hf' t ht).hasDerivAt.sub hlin
  have hconv : ConvexOn ℝ (Icc 0 1) g := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (f' := g') (f'' := g'') (convex_Icc _ _)
      (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => (hg' t (interior_subset ht)).hasDerivWithinAt) ?_
    rw [interior_Icc]
    exact fun t ht => sub_nonneg.mpr (hc t ht)
  rcases lt_trichotomy x a with h | h | h
  · have hs := hconv.slope_le_of_hasDerivAt hx ha h (hg a ha)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs
    dsimp [g, g'] at hs
    linarith only [hs]
  · subst x
    simp
  · have hs := hconv.le_slope_of_hasDerivAt ha hx h (hg a ha)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
    dsimp [g, g'] at hs
    linarith only [hs]

/-- A single midpoint estimate gives a uniform margin above any line of
slope `m` through the origin. The numerical bound is 0.002 − 1.5·0.025². -/
theorem midpoint_margin {m : ℝ}
    (hf : ∀ x ∈ Icc 0 1, DifferentiableAt ℝ f x)
    (hf' : ∀ x ∈ Icc 0 1, DifferentiableAt ℝ (deriv f) x)
    (hc : ∀ x ∈ Ioo 0 1, 1 / 3 ≤ deriv (deriv f) x)
    (hv : 1 / 500 < f (1 / 2) - m / 2)
    (hd : |deriv f (1 / 2) - m| < 1 / 40)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    17 / 16000 < f x - m * x := by
  have hs := quadratic_support hf hf' hc (show (1 / 2 : ℝ) ∈ Icc 0 1 by
    constructor <;> norm_num) hx
  have hsq := mul_pos (sub_pos.mpr (abs_lt.mp hd).2)
    (sub_pos.mpr (abs_lt.mp hd).1)
  linarith only [hs, hv, hsq, sq_nonneg (x - 1 / 2 + 3 * (deriv f (1 / 2) - m))]

/-- The last step of Lemma 3, applied to `G₁`. -/
theorem positive_of_midpoint
    (hf : ∀ x ∈ Icc 0 1, DifferentiableAt ℝ f x)
    (hf' : ∀ x ∈ Icc 0 1, DifferentiableAt ℝ (deriv f) x)
    (hc : ∀ x ∈ Ioo 0 1, 1 / 3 ≤ deriv (deriv f) x)
    (hv : 1 / 500 < f (1 / 2))
    (hd : |deriv f (1 / 2)| < 1 / 40) :
    ∀ x ∈ Icc 0 1, 0 < f x := by
  intro x hx
  have h := midpoint_margin (m := 0) hf hf' hc (by simpa using hv) (by simpa using hd) hx
  linarith only [h]

/-- The same estimate directly for `F₁` without differentiating a difference. -/
theorem above_diagonal_of_midpoint
    (hf : ∀ x ∈ Icc 0 1, DifferentiableAt ℝ f x)
    (hf' : ∀ x ∈ Icc 0 1, DifferentiableAt ℝ (deriv f) x)
    (hc : ∀ x ∈ Ioo 0 1, 1 / 3 ≤ deriv (deriv f) x)
    (hv : 1 / 500 < f (1 / 2) - 1 / 2)
    (hd : |deriv f (1 / 2) - 1| < 1 / 40) :
    ∀ x ∈ Icc 0 1, x < f x := by
  intro x hx
  have h := midpoint_margin (m := 1) hf hf' hc hv hd hx
  linarith only [h]

end Gao

