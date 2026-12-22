import Localisation_II_Dipole_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Scatter.Line.Check

variable {W : ℤ → ℝ} {K : ℝ}

/-! Whole-line statements. The space is ℓ²(ℤ,ℂ) and the propagator is
the operator exponential. Both time directions are required. -/

theorem inside_sum (r : ℝ) (z : States) :
    ‖crop r z‖^2 = ∑' j : ℤ, if |(j:ℝ)| ≤ r then ‖z j‖^2 else 0 := by
  rw [sq_norm]
  apply tsum_congr
  intro j
  rw [crop_at]
  split <;> simp

theorem physical (hw : ∀ j, |W j| ≤ K) (z : States) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ f : ℝ → ℝ, Continuous f →
      (∫ E, f E ∂μ) = (inner ℂ z (cfc f (H hw) z)).re)
    (hac : μ ≪ volume) {R : ℝ → ℝ} (hR : ∀ t, 0 ≤ R t)
    (hr : Tendsto (fun t => R t / |t|) (atBot ⊔ atTop) (𝓝 0)) :
    Tendsto (fun t : ℝ => ∑' j : ℤ, if |(j:ℝ)| ≤ R t then
      ‖(NormedSpace.exp ((-Complex.I * (t:ℂ)) • H hw) z) j‖^2 else 0)
      (atBot ⊔ atTop) (𝓝 0) := by
  have hm : endpointMeasure (self hw) z = μ := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    exact (vector_integral (self hw) z f f.continuous).trans (hμ f f.continuous).symm
  rw [← cocompact_eq_atBot_atTop] at hr ⊢
  have hz : endpointMeasure (self hw) z ≪ volume := hm.symm ▸ hac
  simpa only [inside_sum,U_eq,zero_pow (by decide : 2 ≠ 0)] using (escape hw z hz hR hr).pow 2

theorem mixed (hw : ∀ j, |W j| ≤ K) (z : States) {R : ℝ → ℝ} (hR : ∀ t, 0 ≤ R t)
    (hr : Tendsto (fun t => R t / |t|) (atBot ⊔ atTop) (𝓝 0)) :
    ‖proj (self hw) z‖^2 ≤ liminf (fun t : ℝ =>
      ∑' j : ℤ, if R t < |(j:ℝ)| then
        ‖(NormedSpace.exp ((-Complex.I * (t:ℂ)) • H hw) z) j‖^2 else 0)
      (atBot ⊔ atTop) := by
  rw [← cocompact_eq_atBot_atTop] at hr ⊢
  simpa only [exterior_sum, U_eq] using mixed_escape hw z hR hr

theorem speed (hw : ∀ j, |W j| ≤ K) (z : States) {b : ℝ} (hb : b < ‖proj (self hw) z‖^2) :
    ∃ v : ℝ, 0 < v ∧ ∀ᶠ t : ℝ in atBot ⊔ atTop,
      b ≤ ∑' j : ℤ, if v * |t| < |(j:ℝ)| then
        ‖(NormedSpace.exp ((-Complex.I * (t:ℂ)) • H hw) z) j‖^2 else 0 := by
  rw [← cocompact_eq_atBot_atTop]
  simpa only [exterior_sum, U_eq] using positive_speed hw z hb

theorem ballistic (hw : ∀ j, |W j| ≤ K) (z : States)
    (ha : 0 < ‖proj (self hw) z‖^2) (hz : secondMoment z ≠ ∞) :
    ∃ v c : ℝ, 0 < v ∧ 0 < c ∧ ∀ᶠ t : ℝ in atBot ⊔ atTop,
      let y := NormedSpace.exp ((-Complex.I * (t:ℂ)) • H hw) z
      ‖proj (self hw) z‖^2 / 2 ≤ (∑' j : ℤ, if v * |t| < |(j:ℝ)| then ‖y j‖^2 else 0) ∧
        ENNReal.ofReal (c * t^2) ≤ secondMoment y ∧
        secondMoment y ≤ ENNReal.ofReal ((Real.sqrt (secondMoment z).toReal + 2*‖z‖)^2 * t^2) := by
  rw [← cocompact_eq_atBot_atTop]
  obtain ⟨v,c,hv,hc,h⟩ := ballistic_lower hw z ha
  refine ⟨v,c,hv,hc,?_⟩
  filter_upwards [h,large_time] with t ht ht'
  simpa only [exterior_sum, U_eq] using And.intro ht.1 (And.intro ht.2 (ballistic_upper hw z hz ht'))

theorem free :
    ∃ v c : ℝ, 0 < v ∧ 0 < c ∧ ∀ᶠ t : ℝ in atBot ⊔ atTop,
      let y := NormedSpace.exp ((-Complex.I * (t:ℂ)) • H Free.zeroBound) (ket 0)
      1 / 2 ≤ (∑' j : ℤ, if v * |t| < |(j:ℝ)| then ‖y j‖^2 else 0) ∧
        ENNReal.ofReal (c * t^2) ≤ secondMoment y ∧
        secondMoment y ≤ ENNReal.ofReal (4 * t^2) := by
  have h := ballistic Free.zeroBound (ket 0)
    (by rw [Free.free_projection, Free.origin_norm]; norm_num)
    (by rw [Free.origin_moment]; simp)
  norm_num only [Free.free_projection, Free.origin_norm, Free.origin_moment, ENNReal.toReal_zero,
    Real.sqrt_zero, zero_add, mul_one] at h
  exact h

end LocalisationII.Scatter.Line.Check

#print axioms LocalisationII.polynomial_tests_uniform
#print axioms LocalisationII.Check.specification
#print axioms LocalisationII.Check.atom_control
#print axioms LocalisationII.Check.moving_input_control
#print axioms LocalisationII.Lattice.escape
#print axioms LocalisationII.Lattice.Free.free_speed
#print axioms LocalisationII.Scatter.U_eq
#print axioms LocalisationII.Scatter.U_unitary
#print axioms LocalisationII.Scatter.U_deriv
#print axioms LocalisationII.Scatter.U_cfc
#print axioms LocalisationII.Scatter.characteristic
#print axioms LocalisationII.Scatter.scalar_limit
#print axioms LocalisationII.Scatter.trim
#print axioms LocalisationII.Scatter.smooth_approx
#print axioms LocalisationII.Scatter.sum_square
#print axioms LocalisationII.Scatter.oscillate
#print axioms LocalisationII.Scatter.sample_bound
#print axioms LocalisationII.Scatter.bessel
#print axioms LocalisationII.Scatter.samples_to_integral
#print axioms LocalisationII.Scatter.dense_smooth
#print axioms LocalisationII.Scatter.Smooth.tail
#print axioms LocalisationII.Scatter.small_product
#print axioms LocalisationII.Scatter.wave_deriv
#print axioms LocalisationII.Scatter.edge_integral
#print axioms LocalisationII.Scatter.late_gap
#print axioms LocalisationII.Scatter.two_times
#print axioms LocalisationII.Scatter.regular_cauchy
#print axioms LocalisationII.Scatter.rank_one_limit
#print axioms LocalisationII.Scatter.asymptote
#print axioms LocalisationII.Scatter.asymptote_back
#print axioms LocalisationII.Scatter.measure_parallelogram
#print axioms LocalisationII.Scatter.mem_AC
#print axioms LocalisationII.Scatter.AC_closed
#print axioms LocalisationII.Scatter.proj_ac
#print axioms LocalisationII.Scatter.proj_split
#print axioms LocalisationII.Scatter.Line.action
#print axioms LocalisationII.Scatter.Line.self
#print axioms LocalisationII.Scatter.Line.split_inner
#print axioms LocalisationII.Scatter.Line.edge_right
#print axioms LocalisationII.Scatter.Line.edge_left
#print axioms LocalisationII.Scatter.Line.match_measure
#print axioms LocalisationII.Scatter.Line.scattering
#print axioms LocalisationII.Scatter.Line.window_bound
#print axioms LocalisationII.Scatter.Line.escape
#print axioms LocalisationII.Scatter.Line.exterior_sum
#print axioms LocalisationII.Scatter.Line.mixed_escape
#print axioms LocalisationII.Scatter.Line.positive_speed
#print axioms LocalisationII.Scatter.Line.moment_tail
#print axioms LocalisationII.Scatter.Line.ballistic_lower
#print axioms LocalisationII.Scatter.Line.comm_bound
#print axioms LocalisationII.Scatter.Line.clip_motion
#print axioms LocalisationII.Scatter.Line.X_moment
#print axioms LocalisationII.Scatter.Line.all_clips
#print axioms LocalisationII.Scatter.Line.moment_upper
#print axioms LocalisationII.Scatter.Line.ballistic_upper
#print axioms LocalisationII.Scatter.Line.Free.odd_action
#print axioms LocalisationII.Scatter.Line.Free.dipole_measure
#print axioms LocalisationII.Scatter.Line.Free.free_projection
#print axioms LocalisationII.Scatter.Line.Free.free_ac
#print axioms LocalisationII.Scatter.Line.Free.origin_moment
#print axioms LocalisationII.Scatter.Line.Check.inside_sum
#print axioms LocalisationII.Scatter.Line.Check.physical
#print axioms LocalisationII.Scatter.Line.Check.mixed
#print axioms LocalisationII.Scatter.Line.Check.speed
#print axioms LocalisationII.Scatter.Line.Check.ballistic
#print axioms LocalisationII.Scatter.Line.Check.free
