import MenageRookBasic
import Mathlib

open Polynomial
open scoped Polynomial
namespace Menage

/-- Row states 0, 1 and 2 mean empty, diagonal rook and displaced rook. -/
abbrev State := Fin 3

noncomputable def transition (u v : State) : ℤ[X] :=
  if u = 2 ∧ v = 1 then 0 else if u = 0 then X else -1

private theorem state_cases (u : State) : u=0 ∨ u=1 ∨ u=2 := by fin_cases u <;> decide

variable {β : Type*} [Fintype β] [DecidableEq β]

def board (s : Equiv.Perm β) : Finset (β×β) :=
  Finset.univ.filter (fun p => p.2=p.1 ∨ p.2=s p.1)

private def targetCol (s : Equiv.Perm β) (w : β → State) (i : β) : β :=
  if w i=2 then s i else i

private def wordGraph (s : Equiv.Perm β) (w : β → State) : Finset (β×β) :=
  (Finset.univ.filter (fun i => w i ≠ 0)).map
    ⟨fun i => (i,targetCol s w i), fun _ _ h => congrArg Prod.fst h⟩

omit [DecidableEq β] in
@[simp] private theorem mem_wordGraph (s : Equiv.Perm β) (w : β → State) (i j : β) :
    (i,j) ∈ wordGraph s w ↔ w i ≠ 0 ∧ targetCol s w i=j := by
  simp [wordGraph, Prod.mk.injEq]

private def validWord (s : Equiv.Perm β) (w : β → State) : Prop :=
  ∀ i, w i=2 → w (s i) ≠ 1

omit [DecidableEq β] in
private theorem wordGraph_rooks (s : Equiv.Perm β) {w : β → State} (hw : validWord s w) :
    IsRooks (wordGraph s w) := by
  constructor
  · rintro ⟨i,j⟩ hi ⟨k,l⟩ hk (hik : i=k)
    subst k
    exact Prod.ext rfl (((mem_wordGraph ..).mp hi).2.symm.trans ((mem_wordGraph ..).mp hk).2)
  · rintro ⟨i,j⟩ hi ⟨k,l⟩ hk (hjl : j=l)
    subst l
    obtain ⟨hwi,hji⟩ := (mem_wordGraph ..).mp hi
    obtain ⟨hwk,hjk⟩ := (mem_wordGraph ..).mp hk
    have hcol := hji.trans hjk.symm
    refine Prod.ext ?_ rfl
    by_cases hi2 : w i=2 <;> by_cases hk2 : w k=2
    · exact s.injective (by simpa [targetCol,hi2,hk2] using hcol)
    · have his : s i=k := by simpa [targetCol,hi2,hk2] using hcol
      have hi1 := hw i hi2
      rw [his] at hi1
      rcases state_cases (w k) with h|h|h <;> contradiction
    · have hks : i=s k := by simpa [targetCol,hi2,hk2] using hcol
      have hk1 := hw k hk2
      rw [← hks] at hk1
      rcases state_cases (w i) with h|h|h <;> contradiction
    · simpa [targetCol,hi2,hk2] using hcol

private theorem graph_on_board (s : Equiv.Perm β) (w : β → State) :
    wordGraph s w ⊆ board s := by
  rintro ⟨i,j⟩ hi
  obtain ⟨_,rfl⟩ := (mem_wordGraph ..).mp hi
  by_cases h : w i=2 <;> simp [board,targetCol,h]

private def readRow (s : Equiv.Perm β) (R : Finset (β×β)) (i : β) : State :=
  if (i,i) ∈ R then 1 else if (i,s i) ∈ R then 2 else 0

private theorem graph_read (s : Equiv.Perm β) (R : Finset (β×β))
    (hB : R ⊆ board s) (hR : IsRooks R) : wordGraph s (readRow s R)=R := by
  ext ⟨i,j⟩
  rw [mem_wordGraph]
  by_cases h1 : (i,i) ∈ R <;> by_cases h2 : (i,s i) ∈ R
  all_goals simp [readRow, targetCol, h1, h2]
  all_goals try constructor
  all_goals first
    | rintro rfl; assumption
    | intro h
      have hh := hR.1 h1 h rfl
      exact congrArg Prod.snd hh
    | intro h
      have hh := hR.1 h2 h rfl
      exact congrArg Prod.snd hh
    | intro h
      have hh := hB h
      simp [board] at hh
      rcases hh with rfl|rfl <;> contradiction

private theorem read_graph (s : Equiv.Perm β) (hs : ∀i,s i≠i) (w : β → State) :
    readRow s (wordGraph s w)=w := by
  funext i
  have hn := hs i
  have h := state_cases (w i)
  rcases h with h|h|h <;> simp [readRow, targetCol, h, hn]

omit [Fintype β] in
private theorem read_valid (s : Equiv.Perm β) (hs : ∀i,s i≠i) (R : Finset (β×β))
    (hR : IsRooks R) : validWord s (readRow s R) := by
  intro i hi hj
  have h1 : (i,s i) ∈ R := by
    by_contra h
    by_cases e : (i,i) ∈ R <;> simp [readRow,h,e] at hi
  have h2 : (s i,s i) ∈ R := by
    by_contra h
    by_cases e : (s i,s (s i)) ∈ R <;> simp [readRow,h,e] at hj
  exact hs i (congrArg Prod.fst (hR.2 h2 h1 rfl))

omit [DecidableEq β] in
private theorem word_weight (s : Equiv.Perm β) (w : β → State) :
    (-1:ℤ[X])^(wordGraph s w).card * X^(Fintype.card β-(wordGraph s w).card) =
      ∏ i, if w i=0 then X else -1 := by
  classical
  rw [Finset.prod_ite]
  simp only [Finset.prod_const, wordGraph, Finset.card_map]
  have h := Finset.filter_card_add_filter_neg_card_eq_card
    (s:=Finset.univ) (fun i => w i=0)
  rw [Finset.card_univ] at h
  have he : Fintype.card β - (Finset.univ.filter (fun i => w i≠0)).card =
      (Finset.univ.filter (fun i => w i=0)).card := Nat.sub_eq_of_eq_add h.symm
  rw [he, mul_comm]

/-- The rook polynomial of two forbidden permutations is the partition sum of
three row states. A displaced rook followed by a diagonal rook has weight zero. -/
theorem rook_board_eq_words (s : Equiv.Perm β) (hs : ∀i,s i≠i) :
    rookPoly (board s) = ∑ w : β → State, ∏ i, transition (w i) (w (s i)) := by
  classical
  unfold rookPoly
  calc
    _ = ∑ w ∈ Finset.univ.filter (validWord s),
          ∏ i, (if w i=0 then X else -1 : ℤ[X]) := by
      apply Finset.sum_bij (fun R _ => readRow s R)
      · intro R hR
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,read_valid s hs R (Finset.mem_filter.mp hR).2⟩
      · intro R hR Q hQ he
        obtain ⟨hBR,hRR⟩ := Finset.mem_filter.mp hR
        obtain ⟨hBQ,hRQ⟩ := Finset.mem_filter.mp hQ
        rw [← graph_read s R (Finset.mem_powerset.mp hBR) hRR, he,
          graph_read s Q (Finset.mem_powerset.mp hBQ) hRQ]
      · intro w hw
        refine ⟨wordGraph s w, Finset.mem_filter.mpr ⟨
          Finset.mem_powerset.mpr (graph_on_board s w),
          wordGraph_rooks s (Finset.mem_filter.mp hw).2⟩,read_graph s hs w⟩
      · intro R hR
        obtain ⟨hB,hR⟩ := Finset.mem_filter.mp hR
        simpa only [graph_read s R (Finset.mem_powerset.mp hB) hR]
          using word_weight s (readRow s R)
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro w _
      split_ifs with hw
      · apply Finset.prod_congr rfl
        intro i _
        simp [transition, show ¬ (w i=2 ∧ w (s i)=1) from fun h => hw i h.1 h.2]
      · unfold validWord at hw
        push_neg at hw
        obtain ⟨i,hi,hj⟩ := hw
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [transition, hi, hj])).symm

end Menage
