module
public import Localisation_I_Stationary_v001
@[expose] public section
noncomputable section
namespace Ballistic
open Filter Set MeasureTheory
open scoped Topology ComplexConjugate ComplexInnerProductSpace lp

variable {d : ℕ}

/-- Every other strong solution flow for the same operator agrees on all states. -/
theorem unique_dynamics (c : ℝ) (ω : Config d) (F : Flow (State d) K)
    (sol : Solves F (dom (potential c ω)) (ham (hopping d) c ω)) :
    ∀ t x, F.U t x = (andersonFlow c ω).U t x := by
  have h : Cross F (andersonFlow c ω) 0 0 :=
    rankOne (domDense _) sol (andersonSolves c ω) (by
      intro x hx y hy
      rw [ham,ham,inner_add_left,inner_add_right,hopSymm,diagSymm _ x hx y hy])
      (fun _ _ => by simp)
  exact fun t x => h.silent x (Or.inl fun _ => inner_zero_left _) t

def distOrigin (i : Lattice d) := Real.sqrt (∑ j : Fin d, (i j : ℝ)^2)

def exteriorMass (y : State d) (r : ℝ) :=
  ∑' i, if r < distOrigin i then ‖y i‖^2 else 0

def secondMoment (y : State d) :=
  ∑' i, (distOrigin i)^2 * ‖y i‖^2

theorem mass_eq (y : State d) (r : ℝ) :
    exteriorMass y r = ‖outside coordinate r y‖^2 := by
  rw [exteriorMass,← (hasSquares _).tsum_eq]
  apply tsum_congr; intro i
  change _ = ‖if r < distOrigin i then y i else 0‖^2
  split <;> simp

theorem moment_eq (y : State d) (hy : y ∈ dom (radius coordinate)) :
    HasSum (fun i => distOrigin i ^ 2 * ‖y i‖^2) (‖diag (radius coordinate) y‖^2) := by
  have h := hasSquares (diag (radius coordinate) y)
  simp only [diag_apply hy,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs] at h
  exact h

theorem moment_iff (y : State d) :
    Summable (fun i => distOrigin i ^ 2 * ‖y i‖^2) ↔ y ∈ dom (radius coordinate) := by
  refine ⟨fun hy => ?_,fun hy => (moment_eq y hy).summable⟩
  let z := fun i => (distOrigin i : ℂ) * y i
  have h : Memℓp z 2 := by
    apply memSquares.mpr
    simpa only [z,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs] using hy
  exact ⟨⟨z,h⟩,fun _ => rfl⟩

/-- A single full event, for both signs of real time and all speeds.
The moment sum is used only where its summability has been proved. -/
def Physical (P : Measure (Config d)) (c : ℝ) : Prop :=
  (∀ᵐ ω ∂P,
    (∀ j : Fin d, (∀ x, Tendsto (fun t => andersonAvg c j ω t x)
        (atTop ⊔ atBot) (𝓝 0)) ∧
      ∀ x ∈ dom (coordinate j),
        Tendsto (fun t => ‖diag (coordinate j) ((andersonFlow c ω).U t x)‖ / |t|)
          (atTop ⊔ atBot) (𝓝 0)) ∧
    (∀ x (v : ℝ), 0 < v → Tendsto
      (fun t => exteriorMass ((andersonFlow c ω).U t x) (v*|t|)) (atTop ⊔ atBot) (𝓝 0)) ∧
    (∀ x : State d, Summable (fun i => distOrigin i ^ 2 * ‖x i‖^2) →
      Tendsto (fun t => secondMoment ((andersonFlow c ω).U t x) / t^2)
        (atTop ⊔ atBot) (𝓝 0))) ∧
  ∀ x : State d, Summable (fun i => distOrigin i ^ 2 * ‖x i‖^2) →
    Tendsto (fun t => (∫ ω, secondMoment ((andersonFlow c ω).U t x) ∂P) / t^2)
      (atTop ⊔ atBot) (𝓝 0)

theorem physical_of_radial {P : Measure (Config d)} {c : ℝ}
    (ha : ∀ᵐ ω ∂P, (∀ j : Fin d,
      Strong (andersonAvg c j ω) 0 ∧ ZeroTransport (coordinate j) (andersonFlow c ω)) ∧
      Radial coordinate (andersonFlow c ω))
    (hm : ∀ x ∈ dom (radius (@coordinate d)),
      Tendsto (fun t => (∫ ω, m2 coordinate (andersonFlow c ω) x t ∂P) / t^2)
        both (𝓝 0)) : Physical P c := by
  have eq (x : State d) (hx : x ∈ dom (radius coordinate)) (t : ℝ) (ω : Config d) :
      secondMoment ((andersonFlow c ω).U t x) = m2 coordinate (andersonFlow c ω) x t :=
    (moment_eq _ (radiusDom (fun j =>
      (andersonPosition c j ω).inv x (coordDom hx j) t)).1).tsum_eq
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

theorem physical_stationary (μ : Ensemble d) (c : ℝ) (nd : localRandom μ) (hc : c ≠ 0) :
    (∀ j : Fin d, (ensModelAction μ c j).Q = 0) ∧ Physical μ.P c := by
  have h := stationaryI μ c nd hc
  exact ⟨h.1,physical_of_radial h.2.1 h.2.2⟩

theorem physical_iid (d : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ)
    (nd : ∀ x, μ ≠ Measure.dirac x) (hc : c ≠ 0) :
    (∀ j : Fin d, (modelAction μ c j).Q = 0) ∧ Physical (law d μ) c := by
  have h := andersonI μ d c nd hc
  exact ⟨h.1,physical_of_radial h.2.1 h.2.2⟩

#print axioms unique_dynamics
#print axioms physical_stationary
#print axioms physical_iid
end Ballistic
