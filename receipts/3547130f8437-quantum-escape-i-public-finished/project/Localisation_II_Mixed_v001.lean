import Localisation_II_Projection_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Lattice
variable {W : ℕ → ℝ} {K : ℝ}

/-!
# Mixed states on the half-line

Orthogonality is used before spatial restriction. The triangle inequality
and contractivity control the restricted singular component without any
assumption of orthogonality after restriction.
-/

def window (r : ℝ) (z : Space) : Space :=
  ∑ j ∈ Finset.range (⌊r⌋₊ + 1), lp.single 2 j (z j)

def exterior (r : ℝ) (z : Space) : ℝ := ‖z - window r z‖^2

theorem window_square (r : ℝ) (z : Space) :
    ‖window r z‖^2 = ∑ j ∈ Finset.range (⌊r⌋₊ + 1), ‖z j‖^2 := by
  simpa only [window, ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.norm_sum_single (E := fun _ : ℕ => ℂ) (p := 2) (by norm_num) (fun i => z i)
      (Finset.range (⌊r⌋₊ + 1))

theorem window_site (r : ℝ) (z : Space) (j : ℕ) :
    window r z j = if j ≤ ⌊r⌋₊ then z j else 0 := by
  rw [window, FunLike.coe_sum, Finset.sum_apply]
  simp [lp.single_apply, Finset.mem_range]

theorem exterior_eq (r : ℝ) (z : Space) : exterior r z = ‖z‖^2 - ‖window r z‖^2 := by
  rw [window_square]
  simpa only [exterior, window, ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.norm_compl_sum_single (p := 2) (by norm_num) z (Finset.range (⌊r⌋₊+1))

theorem window_le (r : ℝ) (z : Space) : ‖window r z‖ ≤ ‖z‖ := by
  have h : 0 ≤ exterior r z := sq_nonneg _
  rw [exterior_eq] at h
  exact le_of_sq_le_sq (sub_nonneg.mp h) (norm_nonneg _)

theorem window_add (r : ℝ) (x y : Space) : window r (x+y) = window r x + window r y := by
  apply lp.ext
  funext j
  rw [window_site]
  change _ = window r x j + window r y j
  rw [window_site, window_site]
  split
  · rfl
  · exact (zero_add _).symm

theorem evolution_norm (hw : ∀ j, |W j| ≤ K) (t : ℝ) (z : Space) :
    ‖evolution hw t z‖ = ‖z‖ :=
  Unitary.norm_map ⟨evolution hw t, evolution_unitary hw t⟩ z

theorem split_norm (hw : ∀ j, |W j| ≤ K) (z : Space) :
    ‖z‖^2 = ‖z - acProjection hw z‖^2 + ‖acProjection hw z‖^2 := by
  have ho := Submodule.starProjection_inner_eq_zero z _ ((acSpace hw).starProjection_apply_mem z)
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
  rw [sub_add_cancel] at he
  simpa only [sq, acProjection] using he

theorem escape_norm (hw : ∀ j, |W j| ≤ K) (z : Space)
    (hac : stateMeasure hw z ≪ volume)
    {R : ℝ → ℝ} (hR : ∀ t, 0 ≤ R t)
    (hr : Tendsto (fun t => R t / |t|) (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun t => ‖window (R t) (evolution hw t z)‖) (cocompact ℝ) (𝓝 0) := by
  have ht := escape hw z hac hR hr
  simp_rw [← window_square] at ht
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using ht.sqrt

theorem exterior_lower (hw : ∀ j, |W j| ≤ K) (z a : Space) (t r : ℝ) :
    ‖z‖^2 - (‖window r (evolution hw t a)‖ + ‖z-a‖)^2 ≤ exterior r (evolution hw t z) := by
  rw [exterior_eq, evolution_norm]
  apply sub_le_sub_left
  apply pow_le_pow_left₀ (norm_nonneg _)
  calc
    _ = ‖window r (evolution hw t a) + window r (evolution hw t (z-a))‖ := by
      rw [← window_add, ← map_add, add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans
      (add_le_add le_rfl ((window_le r _).trans_eq (evolution_norm hw t (z-a))))

theorem mixed_escape (hw : ∀ j, |W j| ≤ K) (z : Space)
    {R : ℝ → ℝ} (hR : ∀ t, 0 ≤ R t)
    (hr : Tendsto (fun t => R t / |t|) (cocompact ℝ) (𝓝 0)) :
    ‖acProjection hw z‖^2 ≤
      liminf (fun t => exterior (R t) (evolution hw t z)) (cocompact ℝ) := by
  let a := acProjection hw z
  have ht := escape_norm hw a (acProjection_ac hw z) hR hr
  have hl := (((ht.add_const ‖z-a‖).pow 2).const_sub (‖z‖^2))
  have he : ‖z‖^2 - (0 + ‖z-a‖)^2 = ‖a‖^2 := by
    rw [zero_add, split_norm hw z]
    exact add_sub_cancel_left _ _
  rw [he] at hl
  change ‖a‖^2 ≤ _
  rw [← hl.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall (fun t => exterior_lower hw z a t (R t)))
    hl.isBoundedUnder_ge ?_
  apply isCoboundedUnder_ge_of_le _ (x := ‖z‖^2)
  intro t
  rw [exterior_eq, evolution_norm]
  exact sub_le_self _ (sq_nonneg _)

end LocalisationII.Lattice
