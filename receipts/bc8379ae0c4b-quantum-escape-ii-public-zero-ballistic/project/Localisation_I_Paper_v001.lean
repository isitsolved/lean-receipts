module
public import Localisation_I_ComplexTrace_v001
@[expose] public section
noncomputable section
namespace Ballistic.Cell
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ComplexConjugate ComplexInnerProductSpace lp

/-! Ensure that the probabilities, moments and expectation use convergent sums
and a genuine Bochner integral. The bounds hold even at time zero. -/
variable {d : Spec}

theorem exterior_sum (y : Vec d) (r : ℝ) :
    HasSum (fun i => if r < distOrigin i then ‖y i‖^2 else 0) (exteriorMass y r) := by
  rw [mass_eq]
  convert hasSquares (outside pos r y) using 1
  funext i
  change _ = ‖if r < distOrigin i then y i else 0‖^2
  split <;> simp

def FiniteSecond (x : Vec d) := Summable (fun i => distOrigin i ^ 2 * ‖x i‖^2)

theorem evolved_second {x : Vec d} (hx : FiniteSecond x) (ω : Base d) (t : ℝ) :
    FiniteSecond ((U ω).U t x) := by
  have q := (moment_iff x).mp hx
  exact (moment_iff _).mpr (radiusDom (fun j =>
    (position j ω).inv x (coordDom q j) t)).1

theorem bound_second {x : Vec d} (hx : FiniteSecond x) (ω : Base d) (t : ℝ) :
    ‖secondMoment ((U ω).U t x)‖ ≤
      ∑ j, (‖diag (pos j) x‖ + speed j * |t| * ‖x‖)^2 := by
  have q := (moment_iff x).mp hx
  have hy := radiusDom (fun j => (position j ω).inv x (coordDom q j) t)
  rw [secondMoment,(moment_eq _ hy.1).tsum_eq,Real.norm_of_nonneg (sq_nonneg _),hy.2]
  apply Finset.sum_le_sum; intro j _
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [← (U ω).norm (-t),U,(position_motion 1 (ω,0) j t x (coordDom q j)).2]
  apply (norm_add_le _ _).trans
  apply add_le_add le_rfl
  exact (disp_le _ _ _ _).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (current_bound _ _) (abs_nonneg _)) (norm_nonneg _))

theorem integrable_second (μ : Law d) {x : Vec d} (hx : FiniteSecond x) (t : ℝ) :
    Integrable (fun ω => secondMoment ((U ω).U t x)) μ.P := by
  have hm (i : Index d) : Measurable fun ω : Base d => (U ω).U t x i :=
    (meas_at ((regularU d 1 t).meas x) i).comp
      (measurable_id.prodMk (measurable_const (a := (0 : Orb d))))
  have h : Measurable (fun ω : Base d => secondMoment ((U ω).U t x)) :=
    Measurable.tsum (f := fun i (ω : Base d) => distOrigin i ^ 2 * ‖(U ω).U t x i‖^2)
      (fun i => measurable_const.mul ((hm i).norm.pow_const 2))
  exact Integrable.of_bound h.aestronglyMeasurable _
    (Eventually.of_forall fun ω => bound_second hx ω t)

/-- The manuscript conclusion on the original law, with the complex projection
and explicit summability and integrability of the observables. -/
theorem paperTheoremI (μ : Law d) (nd : siteRandom μ.P) :
    (∀ j : Fin d.dim, (cFixed (liftLaw μ)).starProjection
      (cEmbed (liftLaw μ) (instJ j)) = 0) ∧
    Physical μ.P ∧
    (∀ x : Vec d, FiniteSecond x → ∀ t : ℝ,
      (∀ ω : Base d, FiniteSecond ((U ω).U t x)) ∧
      Integrable (fun ω => secondMoment ((U ω).U t x)) μ.P) := by
  obtain ⟨p,h⟩ := complexTheoremI μ nd
  exact ⟨p,h,fun _ hx t => ⟨fun ω => evolved_second hx ω t,integrable_second μ hx t⟩⟩

#print axioms exterior_sum
#print axioms paperTheoremI
end Ballistic.Cell

