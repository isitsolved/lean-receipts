import CarpetFacesGeometry
import CarpetBudget

namespace Carpet
open Finset
open Classical

private theorem side_count (P : Finset Port) (R : Port → Dir → Prop) [DecidableRel R] :
    (∑ s : Dir, (P.filter fun p => R p s).card) =
        ∑ p ∈ P, (univ.filter fun s => R p s).card := by
  simp only [card_filter]
  rw [sum_comm]

private theorem tight_entries {α : Type*} {S : Finset α} {f g : α → ℕ}
    (hle : ∀ x ∈ S, f x ≤ g x) (heq : ∑ x ∈ S, f x = ∑ x ∈ S, g x) :
    ∀ x ∈ S, f x = g x := by
  intro x hx
  by_contra hn
  exact (sum_lt_sum hle ⟨x,hx,lt_of_le_of_ne (hle x hx) hn⟩).ne heq

/-- A budget of at most two forces both ends to cover two different side
requirements each, leaving no duplicated coverage anywhere. -/
theorem separated_ends {N : ℕ} {B : Finset Block} {D : Finset Vertex}
    (hN : 3 ≤ N)
    (face : ∀ s : Dir, (∃ p ∈ selectedEnds B D, EndHits N p s) ∨
      ∃ p ∈ ports B, 0 < dup D p ∧ DupHits N p s)
    (budget : (selectedEnds B D).card + (∑ p ∈ ports B, dup D p) ≤ 2) :
    ∃ p ∈ selectedEnds B D,
      (p.1 = edge N p.2 0 ∨ p.1 = edge N p.2 ((N:ℤ)-1)) ∧
      (∀ q ∈ selectedEnds B D, EndHits N q p.2 → q=p) ∧
      (∀ q ∈ ports B, dup D q=0) ∧
      (∀ q ∈ selectedEnds B D, (Finset.univ.filter (fun s => EndHits N q s)).card = 2) := by
  classical
  let E := selectedEnds B D
  let P := ports B
  let er (s : Dir) := (E.filter fun p => EndHits N p s).card
  let dr (s : Dir) := (P.filter fun p => 0 < dup D p ∧ DupHits N p s).card
  let ec (p : Port) := (univ.filter fun s => EndHits N p s).card
  let dc (p : Port) := (univ.filter fun s => 0 < dup D p ∧ DupHits N p s).card
  have Ecount : ∑ s, er s = ∑ p ∈ E, ec p := side_count _ _
  have Dcount : ∑ s, dr s = ∑ p ∈ P, dc p := side_count _ _
  have ecMax (p : Port) (_ : p ∈ E) : ec p ≤ 2 := endHits_card_le hN p
  have dcMax (p : Port) (_ : p ∈ P) : dc p ≤ dup D p := by
    by_cases h : 0 < dup D p
    · have hem : dc p ≤ 1 := by
        apply card_le_one_iff.mpr
        intro s t hs ht
        exact dupHits_unique hN (mem_filter.mp hs).2.2 (mem_filter.mp ht).2.2
      omega
    · simp [dc,h]
  have fcover (s : Dir) (_ : s ∈ univ) : 1 ≤ er s + dr s := by
    rcases face s with ⟨p,hp,hh⟩ | ⟨p,hp,hpos,hh⟩
    · have hc : 0 < er s := card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,hh⟩⟩
      omega
    · have hc : 0 < dr s := card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,hpos,hh⟩⟩
      omega
  have total := sum_le_sum fcover
  rw [sum_add_distrib,Ecount,Dcount] at total
  norm_num at total
  have em := sum_le_sum ecMax
  simp at em
  have dm := sum_le_sum dcMax
  change E.card + (∑ p ∈ P, dup D p) ≤ 2 at budget
  have e2 : E.card = 2 := by omega
  have dz : (∑ p ∈ P, dup D p) = 0 := by omega
  have rowD : (∑ s : Dir, dr s) = 0 := by omega
  have zeros : ∀ q ∈ P, dup D q = 0 := sum_eq_zero_iff.mp dz
  have rowDz : ∀ s, dr s = 0 := fun s => sum_eq_zero_iff.mp rowD s (mem_univ _)
  have eFull : ∀ p ∈ E, ec p=2 := by
    apply tight_entries ecMax
    simp
    omega
  have rFull : ∀ s, er s=1 := by
    have pos (s : Dir) (hs : s ∈ univ) : 1 ≤ er s := by simpa [rowDz s] using fcover s hs
    have hs : (∑ _s : Dir, 1:ℕ) = ∑ s, er s := by norm_num; omega
    exact fun s => (tight_entries pos hs s (mem_univ _)).symm
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < E.card by omega)
  have corner := endHits_card_eq_two (eFull p hp)
  have self : EndHits N p p.2 := by
    left
    rcases corner with h | h
    · exact ⟨⟨0,by omega⟩,Prod.ext h rfl⟩
    · refine ⟨⟨N-1,by omega⟩,Prod.ext ?_ rfl⟩
      simpa [Nat.cast_sub (by omega : 1 ≤ N)] using h
  refine ⟨p,hp,corner,?_,zeros,?_⟩
  · intro q hq hit
    apply card_le_one_iff.mp (show (E.filter fun z => EndHits N z p.2).card ≤ 1 from (rFull _).le)
    · exact mem_filter.mpr ⟨hq,hit⟩
    · exact mem_filter.mpr ⟨hp,self⟩
  · exact eFull

#print axioms separated_ends
end Carpet
