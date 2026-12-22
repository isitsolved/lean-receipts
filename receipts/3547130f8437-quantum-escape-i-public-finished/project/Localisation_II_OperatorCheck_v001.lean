import Localisation_II_Canonical_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {W : ℝ → ℝ} {M : ℝ} {z y : Space} {a b : ℂ}

/-- All three operators exist with the exact proposed domains. -/
theorem exact_operators (hm : Measurable W) (hw : ∀ x, |W x| ≤ M) :
    (∃! A : Line →ₗ.[ℂ] Line, IsSelfAdjoint A ∧ ExactGraph (Matched W) A) ∧
    (∃! B : Space →ₗ.[ℂ] Space, IsSelfAdjoint B ∧ ExactGraph (DirichletGraph W) B) ∧
    (∃! C : Space →ₗ.[ℂ] Space, IsSelfAdjoint C ∧
      ExactGraph (DirichletGraph (fun x => W (-x))) C) := by
  obtain ⟨A,ha,hA⟩ := line_operator hm hw
  obtain ⟨B,hb,hB⟩ := half_operator (potentials hm hw).1
  obtain ⟨C,hc,hC⟩ := half_operator (potentials hm hw).2
  exact ⟨⟨A,⟨ha,hA⟩,fun _ h => h.2.unique hA⟩,
    ⟨B,⟨hb,hB⟩,fun _ h => h.2.unique hB⟩,⟨C,⟨hc,hC⟩,fun _ h => h.2.unique hC⟩⟩

theorem operators (hm : Measurable W) (hw : ∀ x, |W x| ≤ M) :
    ∃ (A : Line →ₗ.[ℂ] Line) (B C : Space →ₗ.[ℂ] Space),
      IsSelfAdjoint A ∧ Realization W A ∧ IsSelfAdjoint B ∧ Side W B ∧
      IsSelfAdjoint C ∧ Side (fun x => W (-x)) C := by
  obtain ⟨A,ha,hA⟩ := line_operator hm hw
  obtain ⟨B,hb,hB⟩ := half_operator (potentials hm hw).1
  obtain ⟨C,hc,hC⟩ := half_operator (potentials hm hw).2
  exact ⟨A,B,C,ha,hA.action_on,hb,hB.action_on,hc,hC.action_on⟩

end LocalisationII.Separation
