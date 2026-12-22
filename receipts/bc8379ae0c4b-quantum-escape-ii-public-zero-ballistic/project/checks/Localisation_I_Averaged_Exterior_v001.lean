module
public import Localisation_I_Solution_v001

/- Supplemental check on the averaged exterior probability in the main text.
   The scalar result gives almost sure convergence.
   Dominated convergence gives the averaged limit. -/
@[expose] public section
noncomputable section
namespace Ballistic.ExteriorReview
open Filter MeasureTheory
open scoped Topology lp

variable {d : ℕ}

theorem measurable_mass (c t r : ℝ) (x : State d) :
    Measurable (fun ω : Config d => exteriorMass ((andersonFlow c ω).U t x) r) := by
  unfold exteriorMass
  apply Measurable.tsum
  intro i
  by_cases h : r < distOrigin i
  · simp only [ite_eq_left h]
    exact (evolution_meas (hopReal d) c t x i).norm.pow_const 2
  · simp only [ite_eq_right h]
    exact measurable_const

theorem bound_mass (c t r : ℝ) (x : State d) (ω : Config d) :
    ‖exteriorMass ((andersonFlow c ω).U t x) r‖ ≤ ‖x‖^2 := by
  rw [mass_eq, Real.norm_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply le_trans _ ((andersonFlow c ω).norm t x).le
  apply lp.norm_mono (by simp)
  intro i
  unfold outside
  dsimp
  split <;> simp

theorem integrable_mass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (c t r : ℝ) (x : State d) :
    Integrable (fun ω => exteriorMass ((andersonFlow c ω).U t x) r) (law d μ) :=
  Integrable.of_bound (measurable_mass c t r x).aestronglyMeasurable (‖x‖^2)
    (Eventually.of_forall (bound_mass c t r x))

/-- Both signs of time, at any fixed nonzero coupling. No moment assumption on x. -/
theorem averaged_exterior (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ)
    (nd : ∀ a, μ ≠ Measure.dirac a) (hc : c ≠ 0) (x : State d) (v : ℝ) (hv : 0 < v) :
    Tendsto (fun t : ℝ => ∫ ω, exteriorMass ((andersonFlow c ω).U t x) (v*|t|)
      ∂law d μ) (atTop ⊔ atBot) (𝓝 0) := by
  let f := fun (t : ℝ) (ω : Config d) => exteriorMass ((andersonFlow c ω).U t x) (v*|t|)
  have lim : ∀ᵐ ω ∂law d μ, Tendsto (fun t => f t ω) both (𝓝 0) :=
    (physical_iid d μ c nd hc).2.1.mono fun _ h => h.2.1 x v hv
  have z := tendsto_integral_filter_of_dominated_convergence
    (F := f) (f := fun _ => 0) (fun _ => ‖x‖^2)
    (Eventually.of_forall fun t => (measurable_mass c t (v*|t|) x).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall (bound_mass c t (v*|t|) x))
    (integrable_const _) lim
  simpa only [integral_zero, f] using z

/-- Forward-time form, with the strict exterior detector of the manuscript. -/
theorem main_text (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ)
    (nd : ∀ a, μ ≠ Measure.dirac a) (hc : c ≠ 0) (x : State d) (v : ℝ) (hv : 0 < v) :
    Tendsto (fun t : ℝ => ∫ ω, exteriorMass ((andersonFlow c ω).U t x) (v*t)
      ∂law d μ) atTop (𝓝 0) := by
  refine ((averaged_exterior μ c nd hc x v hv).mono_left
    (le_sup_left : atTop ≤ atTop ⊔ atBot)).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [abs_of_nonneg ht]

#print axioms measurable_mass
#print axioms bound_mass
#print axioms integrable_mass
#print axioms averaged_exterior
#print axioms main_text
end Ballistic.ExteriorReview
