import N18.Restriction.Frequency
import N18.Restriction.Tilt

/-!
# No sign-of-a-linear-form Alice for partial entanglement

This excludes a class of protocols, including ones with completely arbitrary
one-bit encoders and arbitrary Bob response tables. It does not exclude
general one-bit protocols. In particular it is compatible with the positive
results in N18.Extension and N18.Coupled.
-/
namespace N18
open MeasureTheory Restriction
open scoped Topology
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f : Strategy Ω} {p : ℝ}

/-- A measurable set of seeds of explicitly bounded probability necessarily
violates every homogeneous linear sign rule, even allowing arbitrary ties. -/
theorem nonlinear_alice_mass (hp : 1/2 < p) (hq : p < 1) (sim : Simulates p μ f) :
    ∃ S : Set Ω, MeasurableSet S ∧ fraction p ≤ μ.real S ∧
      ∀ ω ∈ S, ¬ ∃ X : Direction, IsSign X (f.alice ω) := by
  obtain ⟨R,V,hr,hR,hv,he⟩ := Restriction.choice hp hq
  rw [← he]
  exact approach hp hq sim hr hR hv

/-- No exact strategy in the open interval can have Alice use such a rule
almost surely. Neither the axis nor its tie rule has to be measurable in the seed. -/
theorem no_alice_sign (hp : 1/2 < p) (hq : p < 1) (sim : Simulates p μ f) :
    ¬ ∀ᵐ ω ∂μ, ∃ X : Direction, IsSign X (f.alice ω) := by
  intro hall
  obtain ⟨S,_,hm,he⟩ := nonlinear_alice_mass hp hq sim
  have hz : μ S = 0 := measure_mono_null (fun ω h => he ω h) (ae_iff.mp hall)
  have hzero : μ.real S = 0 := (measureReal_eq_zero_iff (measure_ne_top μ S)).mpr hz
  exact (fraction_pos hp hq).not_ge (hm.trans hzero.le)

/-- As p decreases to one half, the lower bound tends to one eighth.
The restriction theorem does not apply at p = 1/2 itself. -/
theorem nonlinear_alice_limit :
    Filter.Tendsto fraction (𝓝 (1/2 : ℝ)) (𝓝 (1/8 : ℝ)) := by
  have ht : ContinuousAt fraction (1/2) := by
    unfold fraction bias
    fun_prop (disch := norm_num)
  have hv : fraction (1/2) = 1/8 := by norm_num [fraction,bias]
  rw [← hv]
  exact ht.tendsto

#print axioms nonlinear_alice_mass
#print axioms no_alice_sign
#print axioms nonlinear_alice_limit
end
end N18
