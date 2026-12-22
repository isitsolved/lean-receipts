import Localisation_II_Intrinsic_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {W : ℝ → ℝ} {M : ℝ} {z : Line} {U : ℝ → Line →L[ℂ] Line}

theorem intrinsic_escape (hm : Measurable W) (hw : ∀ x, |W x| ≤ M) (h : z ∈ spaceAC (evolution hm hw))
    {r : ℝ → ℝ} (hr : ∀ t, 0 ≤ r t)
    (hl : Tendsto (fun t => r t / |t|) (atBot ⊔ atTop) (𝓝 0)) :
    Tendsto (fun t => ‖inside (r t) (evolution hm hw t z)‖) (atBot ⊔ atTop) (𝓝 0) := by
  obtain ⟨A,B,C,V,T,ha,hA,hb,hB,hc,hC,hu,gu,hv,gv,ht,gt⟩ := dynamics_inputs hm hw
  exact escape_closure hm hw ha hA hb hB hc hC hu gu hv gv ht gt h hr hl

theorem intrinsic_mixed (hm : Measurable W) (hw : ∀ x, |W x| ≤ M) (z : Line) {r : ℝ → ℝ} (hr : ∀ t, 0 ≤ r t)
    (hl : Tendsto (fun t => r t / |t|) (atBot ⊔ atTop) (𝓝 0)) :
    ‖project (evolution hm hw) z‖^2 ≤
      liminf (fun t => outside (r t) (evolution hm hw t z)) (atBot ⊔ atTop) := by
  obtain ⟨A,B,C,V,T,ha,hA,hb,hB,hc,hC,hu,gu,hv,gv,ht,gt⟩ := dynamics_inputs hm hw
  exact mixed_closure hm hw ha hA hb hB hc hC hu gu hv gv ht gt hr hl

theorem intrinsic_speed (hm : Measurable W) (hw : ∀ x, |W x| ≤ M)
    {b : ℝ} (h : b < ‖project (evolution hm hw) z‖^2) :
    ∃ v : ℝ, 0 < v ∧ ∀ᶠ t in atBot ⊔ atTop,
      b ≤ outside (v * |t|) (evolution hm hw t z) := by
  obtain ⟨A,B,C,V,T,ha,hA,hb,hB,hc,hC,hu,gu,hv,gv,ht,gt⟩ := dynamics_inputs hm hw
  exact speed_closure hm hw ha hA hb hB hc hC hu gu hv gv ht gt h

theorem intrinsic_lower (hm : Measurable W) (hw : ∀ x, |W x| ≤ M)
    (h : 0 < ‖project (evolution hm hw) z‖^2) :
    ∃ v c : ℝ, 0 < v ∧ 0 < c ∧ ∀ᶠ t in atBot ⊔ atTop,
      ‖project (evolution hm hw) z‖^2 / 2 ≤ outside (v * |t|) (evolution hm hw t z) ∧
      ENNReal.ofReal (c * t^2) ≤ second (evolution hm hw t z) := by
  obtain ⟨A,B,C,V,T,ha,hA,hb,hB,hc,hC,hu,gu,hv,gv,ht,gt⟩ := dynamics_inputs hm hw
  exact ballistic_closure hm hw ha hA hb hB hc hC hu gu hv gv ht gt h

theorem intrinsic_upper (hm : Measurable W) (hw : ∀ x, |W x| ≤ M) {p q : Space}
    (hz : FormData z p q) (hx : second z ≠ ∞) (t : ℝ) :
    second (evolution hm hw t z) ≠ ∞ ∧
      √(second (evolution hm hw t z)).toReal ≤
        √(second z).toReal + 2 * |t| * √(energyX W M z p q) := by
  obtain ⟨A,ha,hA,hu,gu⟩ := evolution_spec hm hw
  exact growth_real hm hw ha hA.action_on hu gu hz hx t

theorem intrinsic_ratio (hm : Measurable W) (hw : ∀ x, |W x| ≤ M) {p q : Space}
    (h : 0 < ‖project (evolution hm hw) z‖^2) (hz : FormData z p q) (hx : second z ≠ ∞) :
    ∃ v c : ℝ, 0 < v ∧ 0 < c ∧ ∀ᶠ t in atBot ⊔ atTop,
      ‖project (evolution hm hw) z‖^2 / 2 ≤ outside (v * |t|) (evolution hm hw t z) ∧
      second (evolution hm hw t z) ≠ ∞ ∧
      c ≤ (second (evolution hm hw t z)).toReal / t^2 ∧
      (second (evolution hm hw t z)).toReal / t^2 ≤
        (√(second z).toReal + 2 * √(energyX W M z p q))^2 := by
  obtain ⟨A,B,C,V,T,ha,hA,hb,hB,hc,hC,hu,gu,hv,gv,ht,gt⟩ := dynamics_inputs hm hw
  exact continuum_ratio hm hw ha hA hb hB hc hC hu gu hv gv ht gt h hz hx

theorem intrinsic_mass (hm : Measurable W) (hw : ∀ x, |W x| ≤ M) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hz : Law (evolution hm hw) z μ) :
    ‖project (evolution hm hw) z‖^2 = (volume.withDensity (μ.rnDeriv volume)).real univ := by
  obtain ⟨_,_,_,hu,_⟩ := evolution_spec hm hw
  exact projected_mass hu hz

end LocalisationII.Separation

#print axioms LocalisationII.Separation.range_solution
#print axioms LocalisationII.Separation.dense_solution
#print axioms LocalisationII.Separation.realize
#print axioms LocalisationII.Separation.ac_const
#print axioms LocalisationII.Separation.ac_integral
#print axioms LocalisationII.Separation.ode_zero
#print axioms LocalisationII.Separation.ode_regular
#print axioms LocalisationII.Separation.LocAC.cont
#print axioms LocalisationII.Separation.LocAC.square
#print axioms LocalisationII.Separation.energy_mem
#print axioms LocalisationII.Separation.ode_diff
#print axioms LocalisationII.Separation.forward_mem
#print axioms LocalisationII.Separation.backward_mem
#print axioms LocalisationII.Separation.decay_one
#print axioms LocalisationII.Separation.tail_control
#print axioms LocalisationII.Separation.tail_identity
#print axioms LocalisationII.Separation.first_backward
#print axioms LocalisationII.Separation.first_forward
#print axioms LocalisationII.Separation.slope_zero
#print axioms LocalisationII.Separation.zero_profile
#print axioms LocalisationII.Separation.shift_profile
#print axioms LocalisationII.Separation.half_operator
#print axioms LocalisationII.Separation.join_pos
#print axioms LocalisationII.Separation.join_neg
#print axioms LocalisationII.Separation.whole_symm
#print axioms LocalisationII.Separation.matched_symm
#print axioms LocalisationII.Separation.matched_zero
#print axioms LocalisationII.Separation.matched_onto
#print axioms LocalisationII.Separation.line_operator
#print axioms LocalisationII.Separation.ExactGraph.action_on
#print axioms LocalisationII.Separation.ExactGraph.unique
#print axioms LocalisationII.Separation.exact_operators
#print axioms LocalisationII.Separation.operators
#print axioms LocalisationII.Separation.inverse_swap
#print axioms LocalisationII.Separation.inverse_symmetry
#print axioms LocalisationII.Separation.inverse_decay
#print axioms LocalisationII.Separation.reg_self
#print axioms LocalisationII.Separation.reg_pair
#print axioms LocalisationII.Separation.scale_limit
#print axioms LocalisationII.Separation.regularizers
#print axioms LocalisationII.Separation.exp_comm
#print axioms LocalisationII.Separation.cross_diff
#print axioms LocalisationII.Separation.cross_bound
#print axioms LocalisationII.Separation.exp_dist
#print axioms LocalisationII.Separation.orbit_limit
#print axioms LocalisationII.Separation.orbit_map
#print axioms LocalisationII.Separation.orbit_group
#print axioms LocalisationII.Separation.orbit_derivative
#print axioms LocalisationII.Separation.group_from_limit
#print axioms LocalisationII.Separation.group_exists
#print axioms LocalisationII.Separation.group_unique
#print axioms LocalisationII.Separation.unique_group
#print axioms LocalisationII.Separation.physical_exists
#print axioms LocalisationII.Separation.evolution_spec
#print axioms LocalisationII.Separation.independent_bound
#print axioms LocalisationII.Separation.dynamics_inputs
#print axioms LocalisationII.Separation.intrinsic_escape
#print axioms LocalisationII.Separation.intrinsic_mixed
#print axioms LocalisationII.Separation.intrinsic_speed
#print axioms LocalisationII.Separation.intrinsic_lower
#print axioms LocalisationII.Separation.intrinsic_upper
#print axioms LocalisationII.Separation.intrinsic_ratio
#print axioms LocalisationII.Separation.intrinsic_mass
