module
public import Localisation_I_Original_v001
@[expose] public section
noncomputable section
namespace Ballistic.Cell
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ComplexConjugate ComplexInnerProductSpace lp

variable {d : Spec}
def distOrigin (i : Index d) := Real.sqrt (∑ j : Fin d.dim, (i.1 j : ℝ)^2)

def exteriorMass (y : Vec d) (r : ℝ) :=
  ∑' i, if r < distOrigin i then ‖y i‖^2 else 0

def secondMoment (y : Vec d) :=
  ∑' i, (distOrigin i)^2 * ‖y i‖^2

theorem mass_eq (y : Vec d) (r : ℝ) :
    exteriorMass y r = ‖outside pos r y‖^2 := by
  rw [exteriorMass,← (hasSquares _).tsum_eq]
  apply tsum_congr; intro i
  change _ = ‖if r < distOrigin i then y i else 0‖^2
  split <;> simp

theorem moment_eq (y : Vec d) (hy : y ∈ dom (radius pos)) :
    HasSum (fun i => distOrigin i ^ 2 * ‖y i‖^2) (‖diag (radius pos) y‖^2) := by
  have h := hasSquares (diag (radius pos) y)
  simp only [diag_apply hy,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs] at h
  exact h

theorem moment_iff (y : Vec d) :
    Summable (fun i => distOrigin i ^ 2 * ‖y i‖^2) ↔ y ∈ dom (radius pos) := by
  refine ⟨fun hy => ?_,fun hy => (moment_eq y hy).summable⟩
  let z := fun i => (distOrigin i : ℂ) * y i
  have h : Memℓp z 2 := by
    apply memSquares.mpr
    simpa only [z,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs] using hy
  exact ⟨⟨z,h⟩,fun _ => rfl⟩

/-- A single full event, for both signs of real time and all speeds.
The moment sum is used only where its summability has been proved. -/
def Physical (P : Measure (Base d)) : Prop :=
  (∀ᵐ ω ∂P,
    (∀ j : Fin d.dim, (∀ x, Tendsto (fun t => meanJ j ω t x)
        (atTop ⊔ atBot) (𝓝 0)) ∧
      ∀ x ∈ dom (pos j),
        Tendsto (fun t => ‖diag (pos j) ((U ω).U t x)‖ / |t|)
          (atTop ⊔ atBot) (𝓝 0)) ∧
    (∀ x (v : ℝ), 0 < v → Tendsto
      (fun t => exteriorMass ((U ω).U t x) (v*|t|)) (atTop ⊔ atBot) (𝓝 0)) ∧
    (∀ x : Vec d, Summable (fun i => distOrigin i ^ 2 * ‖x i‖^2) →
      Tendsto (fun t => secondMoment ((U ω).U t x) / t^2)
        (atTop ⊔ atBot) (𝓝 0))) ∧
  ∀ x : Vec d, Summable (fun i => distOrigin i ^ 2 * ‖x i‖^2) →
    Tendsto (fun t => (∫ ω, secondMoment ((U ω).U t x) ∂P) / t^2)
      (atTop ⊔ atBot) (𝓝 0)

theorem physical_of_radial {P : Measure (Base d)}
    (ha : ∀ᵐ ω ∂P, (∀ j : Fin d.dim,
      Strong (meanJ j ω) 0 ∧ ZeroTransport (pos j) (U ω)) ∧
      Radial pos (U ω))
    (hm : ∀ x ∈ dom (radius (@pos d)),
      Tendsto (fun t => (∫ ω, m2 pos (U ω) x t ∂P) / t^2)
        both (𝓝 0)) : Physical P := by
  have eq (x : Vec d) (hx : x ∈ dom (radius pos)) (t : ℝ) (ω : Base d) :
      secondMoment ((U ω).U t x) = m2 pos (U ω) x t :=
    (moment_eq _ (radiusDom (fun j =>
      (position j ω).inv x (coordDom hx j) t)).1).tsum_eq
  constructor
  · filter_upwards [ha] with ω h
    refine ⟨fun j => ⟨(h.1 j).1,(h.1 j).2.2.1⟩,?_,?_⟩
    · intro x v hv; simp only [mass_eq]; exact h.2.2 x v hv
    · intro x hx
      have k := (moment_iff x).mp hx
      simp only [eq x k]; exact (h.2.1 x k).2
  · intro x hx
    have k := (moment_iff x).mp hx
    simp only [eq x k]; exact hm x k

/-- The zero ballistic current theorem on the original matrix law. The orbitals are indexed
by Fin (extra + 1). The hopping is allowed to be random and correlated with the diagonal. -/
theorem theoremI (μ : Law d) (nd : siteRandom μ.P) :
    (∀ j : Fin d.dim, (ensModelAction (liftLaw μ) 1 j).Q = 0) ∧ Physical μ.P := by
  have h := original μ nd
  exact ⟨h.1,physical_of_radial h.2.1 h.2.2⟩

#print axioms theoremI
end Ballistic.Cell
