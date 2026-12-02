import MenageRookExt
import Mathlib.Combinatorics.Enumerative.InclusionExclusion

open Polynomial
open scoped Polynomial
namespace Menage

variable {β : Type*} [Fintype β] [DecidableEq β]

private theorem extends_rooks {R : Finset (β×β)} {σ : Equiv.Perm β}
    (h : ∀ z∈R, σ z.1=z.2) : IsRooks R := by
  constructor
  · intro p hp q hq eq
    exact Prod.ext eq ((h p hp).symm.trans ((congrArg σ eq).trans (h q hq)))
  · intro p hp q hq eq
    exact Prod.ext (σ.injective ((h p hp).trans (eq.trans (h q hq).symm))) eq

private theorem signed_factorial (i n : ℕ) :
    facet ((-1 : ℤ[X])^i * X^n) = (-1:ℤ)^i * n.factorial := by
  have eq : (-1 : ℤ[X])^i * X^n = ((-1:ℤ)^i) • (X^n : ℤ[X]) := by simp [zsmul_eq_mul]
  rw [eq,map_smul,facet_X_pow,zsmul_eq_mul]
  simp

/-- Inclusion-exclusion for permutations avoiding a board of forbidden entries.
The factorial transform counts extensions of the nonattacking partial permutations. -/
theorem avoid_count_eq_facet (B : Finset (β×β)) :
    (Fintype.card {σ : Equiv.Perm β // ∀ i, (i,σ i)∉B} : ℤ) = facet (rookPoly B) := by
  classical
  let E (z : β×β) : Finset (Equiv.Perm β) := Finset.univ.filter (fun σ => σ z.1=z.2)
  have core (R : Finset (β×β)) : R.inf E = Finset.univ.filter (fun σ : Equiv.Perm β => ∀ z∈R, σ z.1=z.2) := by
    ext σ; simp [Finset.mem_inf,E]
  have avoid : B.inf (fun z => (E z)ᶜ) = Finset.univ.filter (fun σ : Equiv.Perm β => ∀ i, (i,σ i)∉B) := by
    ext σ
    simp only [Finset.mem_inf,Finset.mem_compl,Finset.mem_filter,Finset.mem_univ,true_and,E]
    constructor
    · intro h i hi; exact h (i,σ i) hi rfl
    · rintro h ⟨i,j⟩ hij eq; exact h i (eq.symm ▸ hij)
  have countR (R : Finset (β×β)) : ((R.inf E).card : ℤ) =
      if IsRooks R then ((Fintype.card β-R.card).factorial : ℤ) else 0 := by
    rw [core]
    split_ifs with h
    · exact_mod_cast (show (Finset.univ.filter (fun σ : Equiv.Perm β => ∀ z∈R, σ z.1=z.2)).card = _ by
        rw [←Fintype.card_subtype]; exact rook_extensions R h)
    · have em : Finset.univ.filter (fun σ : Equiv.Perm β => ∀ z∈R, σ z.1=z.2) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro σ hs; exact h (extends_rooks (Finset.mem_filter.mp hs).2)
      rw [em,Finset.card_empty]; rfl
  have IE := Finset.inclusion_exclusion_card_inf_compl B E
  rw [avoid,←Fintype.card_subtype] at IE
  rw [IE,rookPoly,map_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro R _
  rw [countR]
  split_ifs with h
  · exact (signed_factorial _ _).symm
  · simp

#print axioms avoid_count_eq_facet
end Menage
