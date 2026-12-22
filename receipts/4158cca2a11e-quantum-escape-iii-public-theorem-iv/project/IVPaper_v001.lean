/- Theorem III for the positive-hopping Hamiltonian. -/
module
public import IVTheorem_v001
public import IVPaperModel_v001
@[expose] public section
noncomputable section
open MeasureTheory OAI.Anderson
set_option autoImplicit false
namespace IV.Paper
variable {d : ℕ}

/-- The two conventions have the very same mass on any spatial set. -/
theorem mass_eq (l t : ℝ) (S : Set (Site d)) (ω : Configuration d) :
    mass l t S ω = ‖IV.Time.cut S (IV.Time.psi l t ω)‖^2 := by
  rw [IV.Time.cut_sq, mass]
  simp_rw [same_site_mass]
  rfl

theorem mass_integrable (l t : ℝ) (S : Set (Site d)) :
    Integrable (mass l t S) (disorderLaw d) := by
  rw [show mass l t S = fun ω => ‖IV.Time.cut S (IV.Time.psi l t ω)‖^2 from
    funext (mass_eq l t S)]
  exact IV.Time.physical_int l t S

theorem mean_eq (l t : ℝ) (S : Set (Site d)) :
    (∫ ω, mass l t S ω ∂disorderLaw d) = IV.Time.physical l t S := by
  unfold IV.Time.physical
  simp_rw [mass_eq, IV.Time.cut_sq]

theorem conventions (d : ℕ) : TheoremIV d ↔ IV.Time.TheoremIV d := by
  unfold TheoremIV
  simp_rw [mean_eq]
  rfl

/-- No assumptions beyond dimension. Constants are uniform in coupling and time. -/
theorem exact_theorem_IV (d : ℕ) (hd : 3 ≤ d) : TheoremIV d :=
  (conventions d).mpr (IV.Time.Limit.exact_theorem_IV d hd)

/-- The lower bound applies in particular at the first permitted time. -/
theorem at_cutoff (d : ℕ) (hd : 3 ≤ d) :
    ∃ a b p δ : ℝ, 0 < a ∧ a < b ∧ 0 < p ∧ 0 < δ ∧
      ∀ l : ℝ, 0 < l → l < δ →
        let t := 41 / l^8
        p ≤ ∫ ω, mass l t {x : Site d | a * (Real.sqrt t / l) < length₂ x ∧
          length₂ x ≤ b * (Real.sqrt t / l)} ω ∂disorderLaw d := by
  obtain ⟨a,b,p,δ,ha,hab,hp,hδ,h⟩ := exact_theorem_IV d hd
  exact ⟨a,b,p,δ,ha,hab,hp,hδ,fun l hl hu => h l hl hu _ le_rfl⟩

#print plusH
#check nearest
#check potential_distribution
#check cylinder_probability
#print wave
#print mass
#print length₂
#print TheoremIV
#print exact_theorem_IV
#print axioms mass_integrable
#print axioms exact_theorem_IV
#print axioms at_cutoff
end IV.Paper
