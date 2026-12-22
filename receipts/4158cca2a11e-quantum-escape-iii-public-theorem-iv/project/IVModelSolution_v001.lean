/- Solution of the independently stated main-text equation.
   The law, equation, launch, probability and full target are repeated verbatim. -/
module
public import IVPaper_v001
public import IVStandalone_v001
@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal lp
set_option autoImplicit false
namespace IV.Model
abbrev Site (d : ℕ) := Fin d → ℤ
abbrev Sample := Set.Icc (-1 : ℝ) 1
abbrev Ω (d : ℕ) := Site d → Sample
abbrev Space (d : ℕ) := ℓ²(Site d, ℂ)
abbrev Family (d : ℕ) := ℝ → Ω d → (Space d →L[ℂ] Space d)
variable {d : ℕ}

def law (d : ℕ) : Measure (Ω d) :=
  Measure.infinitePi (fun _ : Site d =>
    (2 : ℝ≥0∞)⁻¹ • (Measure.Subtype.measureSpace : MeasureSpace Sample).volume)

def radius (x : Site d) : ℝ := Real.sqrt (∑ j, (x j : ℝ)^2)

/-- The equation uses the positive sum over all sites at Euclidean distance one. -/
def equation (H : Family d) : Prop :=
  ∀ (l : ℝ) (ω : Ω d) (f : Space d) (x : Site d),
    H l ω f x = (∑' y : Site d, {z | radius (z - x) = 1}.indicator f y) +
      (l * ((ω x : ℝ) : ℂ) : ℂ) * f x

def launch (H : Family d) (l t : ℝ) (ω : Ω d) : Space d :=
  NormedSpace.exp ((((-t : ℝ) : ℂ) * Complex.I) • H l ω) (lp.single 2 0 (1 : ℂ))

def probability (H : Family d) (l t : ℝ) (S : Set (Site d)) (ω : Ω d) : ℝ :=
  ∑' x, S.indicator (fun y => ‖launch H l t ω y‖^2) x

/-- Include existence and uniqueness of the operator, normalisation of the
    disorder law and each evolved state, and integrability of each observable. -/
def Statement (d : ℕ) : Prop :=
  IsProbabilityMeasure (law d) ∧
  ∃ H : Family d, equation H ∧ (∀ K : Family d, equation K → K = H) ∧
    (∀ l t ω, ∑' x, ‖launch H l t ω x‖^2 = 1) ∧
    (∀ l t S, Integrable (probability H l t S) (law d)) ∧
    ∃ a b p δ : ℝ, 0 < a ∧ a < b ∧ 0 < p ∧ 0 < δ ∧
      ∀ l : ℝ, 0 < l → l < δ → ∀ t : ℝ, 41 / l^8 ≤ t →
        p ≤ ∫ ω, probability H l t {x | a * (Real.sqrt t / l) < radius x ∧
          radius x ≤ b * (Real.sqrt t / l)} ω ∂law d

theorem theorem_IV (d : ℕ) (hd : 3 ≤ d) : Statement d := by
  have eq : equation (IV.Paper.plusH (d := d)) := IV.Paper.nearest
  refine ⟨OAI.Anderson.disorderLaw_isProbabilityMeasure d, IV.Paper.plusH,
    eq, ?_, IV.Paper.total_probability, IV.Paper.mass_integrable,
    IV.Paper.exact_theorem_IV d hd⟩
  intro K h
  funext l ω
  ext f x
  exact (h l ω f x).trans (eq l ω f x).symm

#print law
#print equation
#print launch
#print probability
#print Statement
#print theorem_IV
#print axioms theorem_IV
end IV.Model
