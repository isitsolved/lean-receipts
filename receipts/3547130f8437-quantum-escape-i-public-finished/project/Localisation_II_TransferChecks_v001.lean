import Localisation_II_Spec_v001
import Localisation_II_Exhaustion_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

/-!
# Expanded targets and boundary checks

The two window statements use the exponential convention of the paper.
The continuum test statement exposes the degree and error constants.
-/
namespace LocalisationII.Check

private theorem phase_id (t E : ℝ) :
    -Complex.I * (t : ℂ) * (E : ℂ) = ((-t*E : ℝ) : ℂ) * Complex.I := by
  push_cast
  ring

theorem lattice_window {W : ℕ → ℝ} {K : ℝ} (hw : ∀ j, |W j| ≤ K)
    {ν : Measure ℝ} (hν : ν ≤ Lattice.spectral hw) (hac : ν ≪ volume)
    {h : ℝ → ℂ} (hh : MemLp h 2 ν) {R : ℝ → ℝ} (hR : ∀ t, 0 ≤ R t)
    (hr : Tendsto (fun t => R t / |t|) (atBot ⊔ atTop) (𝓝 0)) :
    Tendsto (fun t : ℝ => ∑ j ∈ Finset.range (⌊R t⌋₊ + 1),
      ‖∫ E, Complex.exp (-Complex.I * (t : ℂ) * (E : ℂ)) * h E *
        (Complex.ofReal ((jac W j).eval E)) ∂ν‖^2) (atBot ⊔ atTop) (𝓝 0) := by
  rw [← cocompact_eq_atBot_atTop] at hr ⊢
  simpa only [phase_id, sitePacket, wave, phase, Complex.conj_ofReal] using
    lattice_mass hw hν hac hh hR hr

theorem continuum_window {U : ℝ → ℝ} {M B : ℝ} (hU : Potential U M)
    {μ ν : Measure ℝ} [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasure ν]
    (hν : ν ≤ μ) (hvague : ∀ L : ℝ, 0 ≤ L → ∃ q : ℕ → Modes (kernel U) L,
      ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ →
        Tendsto (fun n => ∑ i, ‖(q n).scale i‖^2 * φ ((q n).energy i))
          atTop (𝓝 (∫ E, φ E ∂μ)))
    (hB : 0 < B) (hI : ∀ᵐ E ∂ν, |E| ≤ B) (hac : ν ≪ volume)
    {h : ℝ → ℂ} (hh : MemLp h 2 ν) {R : ℝ → ℝ} (hR : ∀ t, 0 ≤ R t)
    (hr : Tendsto (fun t => R t / |t|) (atBot ⊔ atTop) (𝓝 0)) :
    Tendsto (fun t : ℝ => ∫ x in Icc 0 (R t),
      ‖∫ E, Complex.exp (-Complex.I * (t : ℂ) * (E : ℂ)) * h E *
        conj (kernel U E x) ∂ν‖^2) (atBot ⊔ atTop) (𝓝 0) := by
  rw [← cocompact_eq_atBot_atTop] at hr ⊢
  simp only [phase_id]
  exact continuum_interval_mass hU (approx_of_vague hν hvague) hB hI hac hh hR hr

theorem continuum_test {U : ℝ → ℝ} {M B R : ℝ} (hU : Potential U M)
    (hB : 0 < B) (hR : 0 ≤ R) {v : ℝ → ℂ}
    (hv : MemLp v 2 (volume.restrict (Icc 0 R))) (hv' : (∫ x in Icc 0 R, ‖v x‖^2) ≤ 1)
    (t : ℝ) :
    ∃ p : ℂ[X], p.natDegree ≤ ⌈((2 + 2*(M+B)) / Real.log 2) * R + Real.sqrt |t|⌉₊ ∧
      ∀ E : ℝ, |E| ≤ B → ‖(∫ x in Icc 0 R, kernel U E x * v x) - p.eval (E : ℂ)‖ ≤
        2 * Real.exp (-Real.log 2 * Real.sqrt |t|) := by
  rw [show 2 + 2*(M+B) = rate (M+B) + 1 by unfold rate; ring]
  exact continuum_approx hU (kernel_dirichlet hU) ⟨hv, hv'⟩ hR hB t

/-- A test at the farthest included site attains the degree bound. -/
theorem degree_control (W : ℕ → ℝ) (m : ℕ) :
    (latticePoly W m (fun j => if j = m then 1 else 0)).natDegree = m := by
  simp [latticePoly, (jac_monic_degree W m).2]

/-- For the free potential the zero-energy solution is exactly x. -/
theorem free_control {x : ℝ} (hx : 0 ≤ x) : kernel (fun _ => 0) 0 x = (x:ℂ) := by
  have hU : Potential (fun _ => 0) 0 :=
    ⟨measurable_const, le_rfl, fun _ _ => (abs_zero).le⟩
  rw [(kernel_dirichlet hU).eqn 0 x hx]
  simp [vol]

end LocalisationII.Check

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
#print axioms LocalisationII.Lattice.chain
#print axioms LocalisationII.Lattice.spectral_gram
#print axioms LocalisationII.lattice_ac_mass
#print axioms LocalisationII.pic_poly
#print axioms LocalisationII.pic_error
#print axioms LocalisationII.kernel_dirichlet
#print axioms LocalisationII.kernel_unique
#print axioms LocalisationII.endpoint_continuous
#print axioms LocalisationII.continuum_approx
#print axioms LocalisationII.budget_small
#print axioms LocalisationII.tolerance_zero
#print axioms LocalisationII.modes_bound
#print axioms LocalisationII.approx_of_vague
#print axioms LocalisationII.interval_bessel_full
#print axioms LocalisationII.kernel_measurable
#print axioms LocalisationII.packet_local
#print axioms LocalisationII.packet_pairing
#print axioms LocalisationII.continuum_interval_mass
#print axioms LocalisationII.continuum_all_energies
#print axioms LocalisationII.represented_mass
#print axioms LocalisationII.Check.lattice_window
#print axioms LocalisationII.Check.continuum_window
#print axioms LocalisationII.Check.continuum_test
#print axioms LocalisationII.Check.degree_control
#print axioms LocalisationII.Check.free_control
