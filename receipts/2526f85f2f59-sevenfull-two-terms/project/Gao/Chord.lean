import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Endpoint chord and least affine majorants

The comparison domain in every definition is the *open* interval. Endpoint
inequalities are proved by continuity. A two-interval mean value argument
replaces the differentiation of the integral defining the secant slope.
-/

open Set Filter
open scoped Topology

noncomputable section
namespace Gao

/-- The line joining the two endpoint values, extended to all real arguments. -/
def chord (f : ℝ → ℝ) (s : ℝ) : ℝ := (1 - s) * f 0 + s * f 1

/-- An affine function on the real line, specified by intercept and slope. -/
def IsAffineLine (g : ℝ → ℝ) : Prop := ∃ a b : ℝ, ∀ s, g s = a + b * s

def IsAffineMajorant (f g : ℝ → ℝ) : Prop :=
  IsAffineLine g ∧ ∀ s ∈ Ioo (0 : ℝ) 1, f s ≤ g s

/-- Pointwise least among all affine majorants on the open interval. -/
def IsLeastAffineMajorant (f g : ℝ → ℝ) : Prop :=
  IsAffineMajorant f g ∧
  ∀ k : ℝ → ℝ, IsAffineMajorant f k → ∀ s ∈ Ioo (0 : ℝ) 1, g s ≤ k s

variable {f g : ℝ → ℝ}

@[simp] theorem chord_zero (f : ℝ → ℝ) : chord f 0 = f 0 := by simp [chord]
@[simp] theorem chord_one (f : ℝ → ℝ) : chord f 1 = f 1 := by simp [chord]

theorem chord_affine (f : ℝ → ℝ) : IsAffineLine (chord f) := by
  refine ⟨f 0, f 1 - f 0, fun s => ?_⟩
  unfold chord
  ring

theorem IsAffineLine.continuous (h : IsAffineLine g) : Continuous g := by
  obtain ⟨a, b, h⟩ := h
  rw [show g = fun s => a + b * s from funext h]
  exact continuous_const.add (continuous_const.mul continuous_id)

theorem IsAffineLine.chord_eq (h : IsAffineLine g) : chord g = g := by
  obtain ⟨a, b, h⟩ := h
  funext s
  rw [chord, h 0, h 1, h s]
  ring

/-! ## Derivative test for strict comparison with the chord -/

theorem strictConvexOn_deriv_of_third
    (hc : ContinuousOn (deriv f) (Icc 0 1))
    (h3 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < deriv (deriv (deriv f)) x) :
    StrictConvexOn ℝ (Icc 0 1) (deriv f) := by
  apply strictConvexOn_of_deriv2_pos (convex_Icc _ _) hc
  rw [interior_Icc]
  exact h3

theorem deriv_zero_lt_sub_of_strictConvexOn (hcv : StrictConvexOn ℝ (Icc 0 1) f)
    (hd : DifferentiableAt ℝ f 0) : deriv f 0 < f 1 - f 0 := by
  have h := hcv.deriv_lt_slope (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one hd
  simpa only [slope_def_field, sub_zero, div_one] using h

/-- Necessity only requires a non-strict upper bound and differentiability at zero. -/
theorem deriv_zero_le_of_le_chord (hd : DifferentiableAt ℝ f 0)
    (h : ∀ s ∈ Ioo (0 : ℝ) 1, f s ≤ chord f s) : deriv f 0 ≤ f 1 - f 0 := by
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd.hasDerivAt).2
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with s hs
  rw [slope_def_field, sub_zero, div_le_iff₀ hs.1]
  have he := h s hs
  unfold chord at he
  linarith

/-- Two applications of the mean value theorem give ordered points u < v.
Failure of the strict chord bound would force f'(0) ≤ f'(u) and f'(v) ≤ f'(u),
contradicting strict increase of adjacent secant slopes of the convex derivative. -/
theorem lt_chord_of_deriv_zero_le
    (hc : ContinuousOn f (Icc 0 1)) (hd : DifferentiableOn ℝ f (Ioo 0 1))
    (hcv : StrictConvexOn ℝ (Icc 0 1) (deriv f))
    (h : deriv f 0 ≤ f 1 - f 0) : ∀ s ∈ Ioo (0 : ℝ) 1, f s < chord f s := by
  intro s hs
  by_contra! hbad
  unfold chord at hbad
  obtain ⟨u, hu, eu⟩ := exists_deriv_eq_slope f hs.1
    (hc.mono (Icc_subset_Icc le_rfl hs.2.le)) (hd.mono (Ioo_subset_Ioo le_rfl hs.2.le))
  obtain ⟨v, hv, ev⟩ := exists_deriv_eq_slope f hs.2
    (hc.mono (Icc_subset_Icc hs.1.le le_rfl)) (hd.mono (Ioo_subset_Ioo hs.1.le le_rfl))
  have hleft : f 1 - f 0 ≤ deriv f u := by
    rw [eu, sub_zero, le_div_iff₀ hs.1]
    linarith
  have hright : deriv f v ≤ f 1 - f 0 := by
    rw [ev, div_le_iff₀ (sub_pos.mpr hs.2)]
    linarith
  have huv := hu.2.trans hv.1
  have hsl := hcv.slope_strict_mono_adjacent (left_mem_Icc.mpr zero_le_one)
    (show v ∈ Icc (0 : ℝ) 1 from ⟨(hs.1.trans hv.1).le, hv.2.le⟩) hu.1 huv
  have hnonneg : 0 ≤ (deriv f u - deriv f 0) / (u - 0) :=
    div_nonneg (sub_nonneg.mpr (h.trans hleft)) (sub_nonneg.mpr hu.1.le)
  have hnonpos : (deriv f v - deriv f u) / (v - u) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hright.trans hleft))
      (sub_nonneg.mpr huv.le)
  exact (not_lt_of_ge (hnonpos.trans hnonneg)) hsl

theorem chord_iff
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f x)
    (hcv : StrictConvexOn ℝ (Icc 0 1) (deriv f)) :
    (∀ s ∈ Ioo (0 : ℝ) 1, f s < chord f s) ↔ deriv f 0 ≤ f 1 - f 0 := by
  constructor
  · exact fun h => deriv_zero_le_of_le_chord (hd 0 (left_mem_Icc.mpr zero_le_one))
      (fun s hs => (h s hs).le)
  · exact lt_chord_of_deriv_zero_le (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (Ioo_subset_Icc_self hx)).differentiableWithinAt) hcv

theorem chord_iff_of_third
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f x)
    (hc : ContinuousOn (deriv f) (Icc 0 1))
    (h3 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < deriv (deriv (deriv f)) x) :
    (∀ s ∈ Ioo (0 : ℝ) 1, f s < chord f s) ↔ deriv f 0 ≤ f 1 - f 0 :=
  chord_iff hd (strictConvexOn_deriv_of_third hc h3)

/-! ## Strict convexity of the continuous secant-slope function -/

/-- For fixed x, this starts at zero and ends at the secant slope H(x). -/
private def radial (f : ℝ → ℝ) (x t : ℝ) :=
  if x = 0 then t * deriv f 0 else (f (t * x) - f 0) / x

private theorem radial_zero (f : ℝ → ℝ) (x : ℝ) : radial f x 0 = 0 := by
  by_cases h : x = 0 <;> simp [radial, h]

private theorem radial_one (f : ℝ → ℝ) (x : ℝ) : radial f x 1 = dslope f 0 x := by
  by_cases h : x = 0
  · simp [h, radial]
  · simp [h, radial, dslope_of_ne _ h, slope_def_field]

private theorem mul_mem_unit {t x : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    t * x ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg ht.1 hx.1, (mul_le_of_le_one_left hx.1 ht.2).trans hx.2⟩

private theorem radial_deriv (hd : ∀ x ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f x)
    {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (radial f x) (deriv f (t * x)) t := by
  delta radial
  by_cases h : x = 0
  · subst x
    simpa using (hasDerivAt_id' t).mul_const (deriv f 0)
  · have hdtx := hd (t * x) (mul_mem_unit ht hx)
    have hp := hdtx.hasDerivAt.comp t ((hasDerivAt_id' t).mul_const x)
    simpa [h, Function.comp_def, mul_div_cancel_right₀ _ h] using
      (hp.sub_const (f 0)).div_const x

/-- Strict convexity of H, with H(0) = f'(0) by the definition of dslope.
For z = a*x + b*y, the weighted difference of three radial functions has
strictly positive derivative for 0 < t < 1. Apply the mean value theorem in t. -/
theorem strictConvexOn_dslope
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f x)
    (hcv : StrictConvexOn ℝ (Icc 0 1) (deriv f)) :
    StrictConvexOn ℝ (Icc 0 1) (dslope f 0) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  simp only [smul_eq_mul]
  let z := a * x + b * y
  have hz : z ∈ Icc (0 : ℝ) 1 := hcv.1 hx hy ha.le hb.le hab
  let k := fun t => a * radial f x t + b * radial f y t - radial f z t
  let k' := fun t => a * deriv f (t * x) + b * deriv f (t * y) - deriv f (t * z)
  have hk : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt k (k' t) t := fun t ht =>
    (((radial_deriv hd hx ht).const_mul a).add
      ((radial_deriv hd hy ht).const_mul b)).sub (radial_deriv hd hz ht)
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope k k' zero_lt_one
    (fun u hu => (hk u hu).continuousAt.continuousWithinAt)
    (fun u hu => hk u (Ioo_subset_Icc_self hu))
  have htx := mul_mem_unit (Ioo_subset_Icc_self ht) hx
  have hty := mul_mem_unit (Ioo_subset_Icc_self ht) hy
  have hn : t * x ≠ t * y := fun heq => hxy (mul_left_cancel₀ ht.1.ne' heq)
  have hpos : 0 < k' t := by
    have hstrict := hcv.2 htx hty hn ha hb hab
    simp only [smul_eq_mul] at hstrict
    apply sub_pos.mpr
    rw [show t * z = a * (t * x) + b * (t * y) by unfold z; ring]
    exact hstrict
  rw [he] at hpos
  simpa only [k, radial_one, radial_zero, mul_zero, add_zero, sub_zero, div_one,
    sub_pos, z] using hpos


/-! ## Optimality and nonexistence -/

private theorem le_closed_of_le_open (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (h : ∀ s ∈ Ioo (0 : ℝ) 1, f s ≤ g s) :
    ∀ s ∈ Icc (0 : ℝ) 1, f s ≤ g s := by
  rw [← closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)] at hf hg ⊢
  exact fun _ hs => le_on_closure h hf hg hs

theorem IsAffineMajorant.chord_le (h : IsAffineMajorant f g) (hc : ContinuousOn f (Icc 0 1)) :
    ∀ s ∈ Icc (0 : ℝ) 1, chord f s ≤ g s := by
  have hle := le_closed_of_le_open hc h.1.continuous.continuousOn h.2
  intro s hs
  calc
    chord f s ≤ chord g s := add_le_add
      (mul_le_mul_of_nonneg_left (hle 0 (left_mem_Icc.mpr zero_le_one)) (sub_nonneg.mpr hs.2))
      (mul_le_mul_of_nonneg_left (hle 1 (right_mem_Icc.mpr zero_le_one)) hs.1)
    _ = g s := congrFun h.1.chord_eq s

theorem chord_least_of_le_chord (hc : ContinuousOn f (Icc 0 1))
    (h : ∀ s ∈ Ioo (0 : ℝ) 1, f s ≤ chord f s) : IsLeastAffineMajorant f (chord f) :=
  ⟨⟨chord_affine f, h⟩, fun _ hk s hs => hk.chord_le hc s (Ioo_subset_Icc_self hs)⟩

private theorem dslope_continuousOn_unit (hc : ContinuousOn f (Icc 0 1))
    {a : ℝ} (ha : DifferentiableAt ℝ f a) : ContinuousOn (dslope f a) (Icc 0 1) := by
  intro x hx
  rcases eq_or_ne x a with rfl | hne
  · exact (continuousAt_dslope_same.mpr ha).continuousWithinAt
  · exact (continuousWithinAt_dslope_of_ne hne).mpr (hc x hx)

/-- Secant slopes through each endpoint are bounded on the compact interval.
This gives two competing majorants even without continuity of the derivative. -/
theorem exists_endpoint_majorants (hc : ContinuousOn f (Icc 0 1))
    (h0 : DifferentiableAt ℝ f 0) (h1 : DifferentiableAt ℝ f 1) :
    (∃ g, IsAffineMajorant f g ∧ g 0 = f 0) ∧ (∃ g, IsAffineMajorant f g ∧ g 1 = f 1) := by
  constructor
  · obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (dslope_continuousOn_unit hc h0)
    refine ⟨fun s => f 0 + M * s, ⟨⟨f 0, M, fun _ => rfl⟩, ?_⟩, by simp⟩
    intro s hs
    have hu : dslope f 0 s ≤ M := hM (mem_image_of_mem _ (Ioo_subset_Icc_self hs))
    rw [dslope_of_ne _ hs.1.ne', slope_def_field, sub_zero, div_le_iff₀ hs.1] at hu
    linarith
  · obtain ⟨N, hN⟩ := isCompact_Icc.bddBelow_image (dslope_continuousOn_unit hc h1)
    refine ⟨fun s => f 1 + N * (s - 1), ⟨⟨f 1 - N, N, fun s => by ring⟩, ?_⟩, by simp⟩
    intro s hs
    have hl : N ≤ dslope f 1 s := hN (mem_image_of_mem _ (Ioo_subset_Icc_self hs))
    have hb := mul_le_mul_of_nonpos_left hl (sub_nonpos.mpr hs.2.le)
    have he := sub_smul_dslope f 1 s
    rw [smul_eq_mul] at he
    linarith

theorem IsLeastAffineMajorant.eq_chord (h : IsLeastAffineMajorant f g)
    (hc : ContinuousOn f (Icc 0 1)) (h0 : DifferentiableAt ℝ f 0)
    (h1 : DifferentiableAt ℝ f 1) : g = chord f := by
  obtain ⟨⟨u, hu, eu⟩, ⟨v, hv, ev⟩⟩ := exists_endpoint_majorants hc h0 h1
  have hfg := le_closed_of_le_open hc h.1.1.continuous.continuousOn h.1.2
  have hgu := le_closed_of_le_open h.1.1.continuous.continuousOn hu.1.continuous.continuousOn
    (h.2 u hu)
  have hgv := le_closed_of_le_open h.1.1.continuous.continuousOn hv.1.continuous.continuousOn
    (h.2 v hv)
  have hm0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hm1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have e0 : g 0 = f 0 := le_antisymm ((hgu 0 hm0).trans_eq eu) (hfg 0 hm0)
  have e1 : g 1 = f 1 := le_antisymm ((hgv 1 hm1).trans_eq ev) (hfg 1 hm1)
  calc
    g = chord g := h.1.1.chord_eq.symm
    _ = chord f := by funext s; simp only [chord, e0, e1]

/-- General majorant criterion, independent of any convexity assumptions. -/
theorem leastAffineMajorant_iff_chord (hc : ContinuousOn f (Icc 0 1))
    (h0 : DifferentiableAt ℝ f 0) (h1 : DifferentiableAt ℝ f 1) :
    IsLeastAffineMajorant f g ↔ g = chord f ∧ ∀ s ∈ Ioo (0 : ℝ) 1, f s ≤ chord f s := by
  constructor
  · intro h
    have e := h.eq_chord hc h0 h1
    exact ⟨e, e ▸ h.1.2⟩
  · rintro ⟨rfl, h⟩
    exact chord_least_of_le_chord hc h

theorem leastAffineMajorant_iff
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f x)
    (hcv : StrictConvexOn ℝ (Icc 0 1) (deriv f)) :
    IsLeastAffineMajorant f g ↔ g = chord f ∧ deriv f 0 ≤ f 1 - f 0 := by
  have hc : ContinuousOn f (Icc 0 1) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have h0 := hd 0 (left_mem_Icc.mpr zero_le_one)
  rw [leastAffineMajorant_iff_chord hc h0 (hd 1 (right_mem_Icc.mpr zero_le_one))]
  exact and_congr_right fun _ => ⟨deriv_zero_le_of_le_chord h0,
    fun h s hs => ((chord_iff hd hcv).mpr h s hs).le⟩

theorem existsUnique_leastAffineMajorant_iff
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f x)
    (hcv : StrictConvexOn ℝ (Icc 0 1) (deriv f)) :
    (∃! g, IsLeastAffineMajorant f g) ↔ deriv f 0 ≤ f 1 - f 0 := by
  constructor
  · rintro ⟨g, hg, _⟩
    exact ((leastAffineMajorant_iff hd hcv).mp hg).2
  · intro h
    exact ⟨chord f, (leastAffineMajorant_iff hd hcv).mpr ⟨rfl, h⟩,
      fun _ hg => ((leastAffineMajorant_iff hd hcv).mp hg).1⟩

theorem not_exists_leastAffineMajorant_iff
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f x)
    (hcv : StrictConvexOn ℝ (Icc 0 1) (deriv f)) :
    (¬ ∃ g, IsLeastAffineMajorant f g) ↔ f 1 - f 0 < deriv f 0 := by
  rw [← not_le]
  exact not_congr ⟨fun ⟨_, hg⟩ => ((leastAffineMajorant_iff hd hcv).mp hg).2,
    fun h => ((existsUnique_leastAffineMajorant_iff hd hcv).mpr h).exists⟩

end Gao
