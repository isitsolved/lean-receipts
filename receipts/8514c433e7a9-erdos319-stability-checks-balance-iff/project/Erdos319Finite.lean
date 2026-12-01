import Mathlib

open Finset
namespace Erdos319Finite
variable {ι : Type*} [DecidableEq ι] {G : Type*} [AddCommGroup G]
def mass (w : ι → G) (s : Finset ι) := ∑ i ∈ s, w i

/-- Represent a signed subsum by its chosen positive and negative parts. -/
def primitiveParts (w : ι → G) (P M : Finset ι) : Prop :=
  ∀ X ⊆ P, ∀ Y ⊆ M, mass w X = mass w Y →
    (X=∅ ∧ Y=∅) ∨ (X=P ∧ Y=M)

/-- The only ways of bisecting the unsigned weight are the two complementary sign classes. -/
def uniqueBalance (w : ι → G) (P M : Finset ι) : Prop :=
  ∀ C ⊆ P ∪ M, mass w C = mass w P → C=P ∨ C=M

theorem balance_iff (w : ι → G) (P M : Finset ι) (hPM : Disjoint P M)
    :
    primitiveParts w P M ↔ uniqueBalance w P M := by
  constructor
  · intro primitive C hC he
    let X := P \ C
    let Y := C ∩ M
    have hX : X ⊆ P := Finset.sdiff_subset
    have hY : Y ⊆ M := Finset.inter_subset_right
    have hp : (C ∩ P) ∪ X = P := by dsimp [X]; ext; simp; tauto
    have hc : (C ∩ P) ∪ Y = C := by
      ext k
      specialize hC (a:=k)
      dsimp [Y]; simp at *; tauto
    have hpdis : Disjoint (C ∩ P) X := by
      apply Finset.disjoint_left.mpr
      intro k hk hk'; exact (Finset.mem_sdiff.mp hk').2 (Finset.mem_inter.mp hk).1
    have hcdis : Disjoint (C ∩ P) Y := hPM.mono Finset.inter_subset_right hY
    have hmass : mass w X=mass w Y := by
      have h1 : mass w P=mass w (C∩P)+mass w X := by
        conv_lhs => rw [←hp]
        exact Finset.sum_union hpdis
      have h2 : mass w C=mass w (C∩P)+mass w Y := by
        conv_lhs => rw [←hc]
        exact Finset.sum_union hcdis
      rw [he,h1] at h2
      exact add_left_cancel h2
    rcases primitive X hX Y hY hmass with ⟨hx,hy⟩|⟨hx,hy⟩
    · left; rw [hy,Finset.union_empty] at hc; rw [hx,Finset.union_empty,hc] at hp; exact hp
    · right
      have hcp : C∩P=∅ := disjoint_self.mp (hpdis.mono_right (hx ▸ Finset.inter_subset_right))
      rw [hcp,Finset.empty_union,hy] at hc
      exact hc.symm
  · intro unique X hX Y hY he
    let C := (P \ X) ∪ Y
    have hC : C ⊆ P ∪ M := Finset.union_subset_union Finset.sdiff_subset hY
    have hdis : Disjoint (P \ X) Y := hPM.mono Finset.sdiff_subset hY
    have hbalanced : mass w C=mass w P := by
      change ∑ i ∈ (P \ X) ∪ Y, _ = _
      rw [Finset.sum_union hdis]
      change mass w (P \ X)+mass w Y=mass w P
      rw [← he]
      exact Finset.sum_sdiff hX
    rcases unique C hC hbalanced with eq|eq
    · left
      have hYM : Y ⊆ P := eq ▸ Finset.subset_union_right
      have hYE : Y = ∅ := disjoint_self.mp (hPM.mono hYM hY)
      refine ⟨?_,hYE⟩
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hiC : i ∈ C := eq ▸ hX hi
      change i ∈ (P \ X) ∪ Y at hiC
      simpa [hi,hYE] using hiC
    · right
      have hh : P \ X ⊆ M := eq ▸ Finset.subset_union_left
      have hd : P \ X = ∅ := disjoint_self.mp (hPM.mono Finset.sdiff_subset hh)
      have hXP := Finset.sdiff_eq_empty_iff_subset.mp hd
      refine ⟨Finset.Subset.antisymm hX hXP,?_⟩
      change (P \ X) ∪ Y = M at eq
      simpa [hd] using eq

#print axioms balance_iff
end Erdos319Finite
