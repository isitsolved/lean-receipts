import Localisation_II_Free_v001
import Localisation_II_TransferChecks_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
/-!
# Explicit physical statements and boundary controls

Expose the sites, the bounded operator exponential, the two time directions,
the scalar spectral measure tested by continuous functions, and the exterior sum.
-/
namespace LocalisationII.Lattice.Check

variable {W : ℕ → ℝ} {K : ℝ}

theorem at_zero (hw : ∀ j, |W j| ≤ K) (z : Space) :
    operator hw z 0 = z 1 + (W 0 : ℂ) * z 0 := by
  have hs : inner ℂ (site 0) (operator hw z) = inner ℂ (operator hw (site 0)) z :=
    ((chain hw).selfadj.isSymmetric (site 0) z).symm
  rw [← site_inner, hs, (chain hw).first,
    inner_add_left, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_left, site_inner, site_inner]
  rfl

theorem at_succ (hw : ∀ j, |W j| ≤ K) (z : Space) (j : ℕ) :
    operator hw z (j+1) = z (j+2) + (W (j+1) : ℂ) * z (j+1) + z j := by
  have hs : inner ℂ (site (j+1)) (operator hw z) = inner ℂ (operator hw (site (j+1))) z :=
    ((chain hw).selfadj.isSymmetric (site (j+1)) z).symm
  rw [← site_inner, hs, (chain hw).next,
    inner_add_left, inner_add_left, RCLike.real_smul_eq_coe_smul (K := ℂ),
    inner_smul_real_left, site_inner, site_inner, site_inner]
  rfl

theorem initial (hw : ∀ j, |W j| ≤ K) (z : Space) : evolution hw 0 z = z := by
  simp [evolution, NormedSpace.exp_zero]

theorem physical (hw : ∀ j, |W j| ≤ K) (z : Space) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ f : ℝ → ℝ, Continuous f →
      (∫ E, f E ∂μ) = (inner ℂ z (cfc f (operator hw) z)).re)
    (hac : μ ≪ volume) {R : ℝ → ℝ} (hR : ∀ t, 0 ≤ R t)
    (hr : Tendsto (fun t => R t / |t|) (atBot ⊔ atTop) (𝓝 0)) :
    Tendsto (fun t : ℝ => ∑ j ∈ Finset.range (⌊R t⌋₊ + 1),
      ‖(NormedSpace.exp ((-Complex.I * (t:ℂ)) • operator hw) z) j‖^2)
      (atBot ⊔ atTop) (𝓝 0) := by
  have hm : stateMeasure hw z = μ := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    exact (vector_integral (chain hw).selfadj z f f.continuous).trans (hμ f f.continuous).symm
  rw [← cocompact_eq_atBot_atTop] at hr ⊢
  exact escape hw z (by rw [hm]; exact hac) hR hr

theorem tail {r : ℝ} (hr : 0 ≤ r) (z : Space) :
    exterior r z = ∑' j : ℕ, if r < (j:ℝ) then ‖z j‖^2 else 0 := by
  have he : exterior r z = ∑' j, ‖(z - window r z) j‖^2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, exterior] using
      lp.norm_rpow_eq_tsum (by norm_num) (z - window r z)
  rw [he]
  apply tsum_congr
  intro j
  change ‖z j - window r z j‖^2 = _
  simp only [window_site, Nat.le_floor_iff hr]
  by_cases h : r < (j:ℝ)
  · simp [h, not_le.mpr h]
  · simp [h, le_of_not_gt h]

theorem mixed (hw : ∀ j, |W j| ≤ K) (z : Space) {R : ℝ → ℝ} (hR : ∀ t, 0 ≤ R t)
    (hr : Tendsto (fun t => R t / |t|) (atBot ⊔ atTop) (𝓝 0)) :
    ‖acProjection hw z‖^2 ≤ liminf (fun t : ℝ =>
      ∑' j : ℕ, if R t < (j:ℝ) then
        ‖(NormedSpace.exp ((-Complex.I * (t:ℂ)) • operator hw) z) j‖^2 else 0)
      (atBot ⊔ atTop) := by
  rw [← cocompact_eq_atBot_atTop] at hr ⊢
  simpa only [fun t => tail (hR t), evolution] using mixed_escape hw z hR hr

theorem speed (hw : ∀ j, |W j| ≤ K) (z : Space) {b : ℝ} (hb : b < ‖acProjection hw z‖^2) :
    ∃ v : ℝ, 0 < v ∧ ∀ᶠ t : ℝ in atBot ⊔ atTop,
      b ≤ ∑' j : ℕ, if v * |t| < (j:ℝ) then
        ‖(NormedSpace.exp ((-Complex.I * (t:ℂ)) • operator hw) z) j‖^2 else 0 := by
  rw [← cocompact_eq_atBot_atTop]
  obtain ⟨v, hv, h⟩ := positive_speed hw z hb
  refine ⟨v, hv, ?_⟩
  filter_upwards [h] with t ht
  rw [← tail (mul_nonneg hv.le (abs_nonneg t))]
  exact ht

end LocalisationII.Lattice.Check

#print axioms LocalisationII.polynomial_tests_uniform
#print axioms LocalisationII.Check.specification
#print axioms LocalisationII.Check.atom_control
#print axioms LocalisationII.Check.moving_input_control
#print axioms LocalisationII.transfer_limit
#print axioms LocalisationII.jac_monic_degree
#print axioms LocalisationII.jac_action
#print axioms LocalisationII.lattice_degree
#print axioms LocalisationII.lattice_square
#print axioms LocalisationII.endpoint_jacobi
#print axioms LocalisationII.lattice_mass
#print axioms LocalisationII.Check.lattice_window
#print axioms LocalisationII.Lattice.chain
#print axioms LocalisationII.Lattice.spectral_gram
#print axioms LocalisationII.Lattice.transform_site_ae
#print axioms LocalisationII.Lattice.inverse_coordinate
#print axioms LocalisationII.Lattice.transform_operator
#print axioms LocalisationII.Lattice.evolution_unitary
#print axioms LocalisationII.Lattice.transform_evolution
#print axioms LocalisationII.Lattice.transform_cfc
#print axioms LocalisationII.Lattice.state_weight
#print axioms LocalisationII.Lattice.evolution_packet_full
#print axioms LocalisationII.Lattice.transform_singular_zero
#print axioms LocalisationII.Lattice.evolution_packet
#print axioms LocalisationII.Lattice.common_packet
#print axioms LocalisationII.Lattice.escape
#print axioms LocalisationII.Lattice.transform_surjective
#print axioms LocalisationII.Lattice.ac_iff
#print axioms LocalisationII.Lattice.mem_acSpace
#print axioms LocalisationII.Lattice.acSpace_closed
#print axioms LocalisationII.Lattice.acProjection_ac
#print axioms LocalisationII.Lattice.evolution_norm
#print axioms LocalisationII.Lattice.mixed_escape
#print axioms LocalisationII.Lattice.speed_of_windows
#print axioms LocalisationII.Lattice.positive_speed
#print axioms LocalisationII.Lattice.moment_tail
#print axioms LocalisationII.Lattice.ballistic_lower
#print axioms LocalisationII.Lattice.Free.law_jac
#print axioms LocalisationII.Lattice.Free.free_measure
#print axioms LocalisationII.Lattice.Free.free_ac
#print axioms LocalisationII.Lattice.Free.free_nonzero
#print axioms LocalisationII.Lattice.Free.free_speed
#print axioms LocalisationII.Lattice.Check.at_zero
#print axioms LocalisationII.Lattice.Check.at_succ
#print axioms LocalisationII.Lattice.Check.initial
#print axioms LocalisationII.Lattice.Check.physical
#print axioms LocalisationII.Lattice.Check.tail
#print axioms LocalisationII.Lattice.Check.mixed
#print axioms LocalisationII.Lattice.Check.speed
