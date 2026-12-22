import Localisation_II_Transport_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {W : ℝ → ℝ} {M : ℝ} {A : Line →ₗ.[ℂ] Line} {B C : Space →ₗ.[ℂ] Space}
variable {μ : Measure ℝ} [IsFiniteMeasure μ] {z : Line}
  {U : ℝ → Line →L[ℂ] Line} {V T : ℝ → Space →L[ℂ] Space}
  {l : Filter ℝ}

/-! Restatements using the physical interval, both signs of time, and the
Lebesgue decomposition of the given launch. -/

theorem Check.launch (hm : Measurable W) (hw : ∀ x, |W x| ≤ M)
    (ha : IsSelfAdjoint A) (hA : Realization W A)
    (hb : IsSelfAdjoint B) (hB : Side W B)
    (hc : IsSelfAdjoint C) (hC : Side (fun x => W (-x)) C)
    (hu : Dynamics U) (gu : Generates A U)
    (hv : Dynamics V) (gv : Generates B V) (ht : Dynamics T) (gt : Generates C T)
    (hz : Law U z μ)
    (h : z ∈ spaceAC U) {r : ℝ → ℝ} (hr : ∀ t, 0 ≤ r t)
    (hl : Tendsto (fun t => r t / |t|) (atBot ⊔ atTop) (𝓝 0)) :
    Tendsto (fun t => ‖inside (r t) (U t z)‖) (atBot ⊔ atTop) (𝓝 0) := by
  have he := full_escape hm hw ha hA hb hB hc hC hu gu hv gv ht gt
    hz ((in_spaceAC hu hz).mp h) hr hl
  simp_rw [← inside_sq] at he
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using he.sqrt

theorem Check.distribution (hm : Measurable W) (hw : ∀ x, |W x| ≤ M)
    (ha : IsSelfAdjoint A) (hA : Realization W A)
    (hb : IsSelfAdjoint B) (hB : Side W B)
    (hc : IsSelfAdjoint C) (hC : Side (fun x => W (-x)) C)
    (hu : Dynamics U) (gu : Generates A U)
    (hv : Dynamics V) (gv : Generates B V) (ht : Dynamics T) (gt : Generates C T)
    (hz : Law U z μ)
    {r : ℝ → ℝ} (hr : ∀ t, 0 ≤ r t)
    (hl : Tendsto (fun t => r t / |t|) (atBot ⊔ atTop) (𝓝 0)) :
    (volume.withDensity (μ.rnDeriv volume)).real univ ≤
      liminf (fun t => ∫ x in {x | r t < |x|}, ‖U t z x‖^2) (atBot ⊔ atTop) := by
  rw [← projected_mass hu hz]
  exact mixed_escape hm hw ha hA hb hB hc hC hu gu hv gv ht gt hz hr hl

theorem Check.weight (hm : Measurable W) (hw : ∀ x, |W x| ≤ M)
    (ha : IsSelfAdjoint A) (hA : Realization W A)
    (hb : IsSelfAdjoint B) (hB : Side W B)
    (hc : IsSelfAdjoint C) (hC : Side (fun x => W (-x)) C)
    (hu : Dynamics U) (gu : Generates A U)
    (hv : Dynamics V) (gv : Generates B V) (ht : Dynamics T) (gt : Generates C T)
    (hz : Law U z μ)
    (hp : 0 < (volume.withDensity (μ.rnDeriv volume)).real univ) :
    ∃ v c : ℝ, 0 < v ∧ 0 < c ∧ ∀ᶠ t in atBot ⊔ atTop,
      (volume.withDensity (μ.rnDeriv volume)).real univ / 2 ≤ (∫ x in {x | v * |t| < |x|}, ‖U t z x‖^2) ∧
      ENNReal.ofReal (c * t^2) ≤ ∫⁻ x, ENNReal.ofReal (x^2 * ‖U t z x‖^2) := by
  rw [← projected_mass hu hz] at hp ⊢
  exact ballistic_lower hm hw ha hA hb hB hc hC hu gu hv gv ht gt hz hp

end LocalisationII.Separation

#print axioms LocalisationII.polynomial_tests_uniform
#print axioms LocalisationII.Check.specification
#print axioms LocalisationII.Check.atom_control
#print axioms LocalisationII.Check.moving_input_control
#print axioms LocalisationII.Check.free_control
#print axioms LocalisationII.kernel_dirichlet
#print axioms LocalisationII.continuum_limit
#print axioms LocalisationII.continuum_mass
#print axioms LocalisationII.mass_from_pairings
#print axioms LocalisationII.continuum_all_energies
#print axioms LocalisationII.Scatter.Line.Check.physical
#print axioms LocalisationII.Scatter.Line.Check.ballistic
#print axioms LocalisationII.Orbit.fourier_zero
#print axioms LocalisationII.Orbit.total
#print axioms LocalisationII.Orbit.gram
#print axioms LocalisationII.Orbit.cyclic
#print axioms LocalisationII.Orbit.transport
#print axioms LocalisationII.Orbit.put_rotate
#print axioms LocalisationII.Orbit.tail
#print axioms LocalisationII.Orbit.energy_exp
#print axioms LocalisationII.Orbit.generator
#print axioms LocalisationII.Orbit.Fits.bound
#print axioms LocalisationII.Orbit.Fits.unique
#print axioms LocalisationII.Orbit.boundary
#print axioms LocalisationII.Orbit.synth_eq
#print axioms LocalisationII.Orbit.coupled_unique
#print axioms LocalisationII.Orbit.identify
#print axioms LocalisationII.Orbit.pairing
#print axioms LocalisationII.Orbit.weighted_bessel
#print axioms LocalisationII.Orbit.input_mem
#print axioms LocalisationII.Orbit.input_id
#print axioms LocalisationII.Orbit.band_packet
#print axioms LocalisationII.Orbit.band_escape
#print axioms LocalisationII.Orbit.escape_norm
#print axioms LocalisationII.Orbit.escape
#print axioms LocalisationII.Orbit.fundamental
#print axioms LocalisationII.Orbit.integrate_twice
#print axioms LocalisationII.Orbit.graph_fits
#print axioms LocalisationII.Orbit.generator_graph
#print axioms LocalisationII.Orbit.dirichlet_flow
#print axioms LocalisationII.Orbit.slope_ne
#print axioms LocalisationII.Orbit.recover
#print axioms LocalisationII.Orbit.physical_packet
#print axioms LocalisationII.Orbit.physical
#print axioms LocalisationII.Orbit.Represents.trace
#print axioms LocalisationII.Orbit.Represents.unique
#print axioms LocalisationII.Orbit.consistent
#print axioms LocalisationII.Orbit.assemble
#print axioms LocalisationII.Orbit.Assembled.ne
#print axioms LocalisationII.Orbit.Assembled.recover
#print axioms LocalisationII.Orbit.Assembled.input
#print axioms LocalisationII.Orbit.Assembled.restrict
#print axioms LocalisationII.Orbit.Assembled.finite
#print axioms LocalisationII.Orbit.Assembled.bessel
#print axioms LocalisationII.Orbit.Assembled.on_band
#print axioms LocalisationII.Orbit.pair_diff
#print axioms LocalisationII.Orbit.Assembled.pair
#print axioms LocalisationII.Orbit.Assembled.local_finite
#print axioms LocalisationII.Orbit.resolution
#print axioms LocalisationII.Orbit.all_energies
#print axioms LocalisationII.Orbit.Check.moving_test
#print axioms LocalisationII.Orbit.Check.half_line
#print axioms LocalisationII.Separation.by_parts
#print axioms LocalisationII.Separation.green
#print axioms LocalisationII.Separation.shift_bijective
#print axioms LocalisationII.Separation.inverse_exists
#print axioms LocalisationII.Separation.lower_nonreal
#print axioms LocalisationII.Separation.inverse_I
#print axioms LocalisationII.Separation.boundary_response
#print axioms LocalisationII.Separation.rank_cut
#print axioms LocalisationII.Separation.one_cut
#print axioms LocalisationII.Separation.split_line
#print axioms LocalisationII.Separation.direct_inverse
#print axioms LocalisationII.Separation.form_lower
#print axioms LocalisationII.Separation.coupled_lower
#print axioms LocalisationII.Separation.resolvent_cut
#print axioms LocalisationII.Separation.group_apply
#print axioms LocalisationII.Separation.path_deriv
#print axioms LocalisationII.Separation.late_gap
#print axioms LocalisationII.Separation.rank_one_limit
#print axioms LocalisationII.Separation.asymptote_back
#print axioms LocalisationII.Separation.regular_map
#print axioms LocalisationII.Separation.comm_root
#print axioms LocalisationII.Separation.transferred_law
#print axioms LocalisationII.Separation.transfer_ac
#print axioms LocalisationII.Separation.char_law
#print axioms LocalisationII.Separation.weak_char
#print axioms LocalisationII.Separation.correct
#print axioms LocalisationII.Separation.channel_band
#print axioms LocalisationII.Separation.channel_limit
#print axioms LocalisationII.Separation.weighted_launch
#print axioms LocalisationII.Separation.wave_map
#print axioms LocalisationII.Separation.wave_law
#print axioms LocalisationII.Separation.channel
#print axioms LocalisationII.Separation.scattering
#print axioms LocalisationII.Separation.interval_split
#print axioms LocalisationII.Separation.full_escape
#print axioms LocalisationII.Separation.orthogonal_laws
#print axioms LocalisationII.Separation.project_law
#print axioms LocalisationII.Separation.in_spaceAC
#print axioms LocalisationII.Separation.projected_mass
#print axioms LocalisationII.Separation.outside_eq
#print axioms LocalisationII.Separation.mixed_escape
#print axioms LocalisationII.Separation.positive_speed
#print axioms LocalisationII.Separation.moment_tail
#print axioms LocalisationII.Separation.ballistic_lower
#print axioms LocalisationII.Separation.Check.launch
#print axioms LocalisationII.Separation.Check.distribution
#print axioms LocalisationII.Separation.Check.weight
