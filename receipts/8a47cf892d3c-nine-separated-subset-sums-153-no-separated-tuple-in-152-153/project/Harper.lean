import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push

open Finset BigOperators

namespace SubsetSums153

/-! ### Simplicial (size + lex) order on `Finset (Fin n)` and Harper's Theorem -/

/-- Lex comparison on equal-sized sets: `A` precedes `B` iff `min (A ∆ B) ∈ A`. -/
def lexLt {n : Nat} (A B : Finset (Fin n)) : Prop :=
  ∃ i : Fin n, i ∈ A ∧ i ∉ B ∧ ∀ j : Fin n, j < i → (j ∈ A ↔ j ∈ B)

/-- Simplicial strict order on `Finset (Fin n)`: smaller cardinality first, then lex. -/
def simpLt {n : Nat} (A B : Finset (Fin n)) : Prop :=
  A.card < B.card ∨ (A.card = B.card ∧ lexLt A B)

instance {n : Nat} : DecidableRel (@lexLt n) := fun A B => by
  unfold lexLt; infer_instance

instance {n : Nat} : DecidableRel (@simpLt n) := fun A B => by
  unfold simpLt; infer_instance

lemma lexLt_irrefl {n : Nat} (A : Finset (Fin n)) : ¬ lexLt A A := by
  rintro ⟨i, hi, hni, _⟩
  exact hni hi

lemma lexLt_trans {n : Nat} {A B C : Finset (Fin n)}
    (h1 : lexLt A B) (h2 : lexLt B C) : lexLt A C := by
  rcases h1 with ⟨i, hiA, hiB, hlo1⟩
  rcases h2 with ⟨k, hkB, hkC, hlo2⟩
  rcases lt_trichotomy i k with hik | rfl | hki
  · refine ⟨i, hiA, ?_, ?_⟩
    · intro hiC
      exact hiB ((hlo2 i hik).mpr hiC)
    · intro j hji
      rw [hlo1 j hji, hlo2 j (lt_trans hji hik)]
  · exact (hiB hkB).elim
  · refine ⟨k, ?_, hkC, ?_⟩
    · exact (hlo1 k hki).mpr hkB
    · intro j hjk
      rw [hlo1 j (lt_trans hjk hki), hlo2 j hjk]

lemma lexLt_trichotomy {n : Nat} (A B : Finset (Fin n)) :
    lexLt A B ∨ A = B ∨ lexLt B A := by
  by_cases heq : A = B
  · exact Or.inr (Or.inl heq)
  · have hne : (symmDiff A B).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      exact heq (symmDiff_eq_bot.mp h)
    let i := (symmDiff A B).min' hne
    have himem : i ∈ symmDiff A B := Finset.min'_mem _ hne
    have hlo : ∀ j : Fin n, j < i → (j ∈ A ↔ j ∈ B) := by
      intro j hji
      have hjnot : j ∉ symmDiff A B := by
        intro hj
        exact not_le_of_gt hji (Finset.min'_le _ j hj)
      rw [Finset.mem_symmDiff] at hjnot
      tauto
    rw [Finset.mem_symmDiff] at himem
    rcases himem with ⟨hiA, hiB⟩ | ⟨hiB, hiA⟩
    · exact Or.inl ⟨i, hiA, hiB, hlo⟩
    · exact Or.inr (Or.inr ⟨i, hiB, hiA, fun j hj => (hlo j hj).symm⟩)

lemma simpLt_irrefl {n : Nat} (A : Finset (Fin n)) : ¬ simpLt A A := by
  rintro (h | ⟨_, h⟩)
  · exact lt_irrefl _ h
  · exact lexLt_irrefl A h

lemma simpLt_trans {n : Nat} {A B C : Finset (Fin n)}
    (h1 : simpLt A B) (h2 : simpLt B C) : simpLt A C := by
  rcases h1 with h1 | ⟨e1, c1⟩ <;> rcases h2 with h2 | ⟨e2, c2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, lexLt_trans c1 c2⟩

lemma simpLt_trichotomy {n : Nat} (A B : Finset (Fin n)) :
    simpLt A B ∨ A = B ∨ simpLt B A := by
  rcases lt_trichotomy A.card B.card with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lexLt_trichotomy A B with c | rfl | c
    · exact Or.inl (Or.inr ⟨h, c⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, c⟩))
  · exact Or.inr (Or.inr (Or.inl h))

/-- Simplicial rank `simpPos A` in `0 .. 2^n - 1`: number of subsets strictly before `A`. -/
def simpPos {n : Nat} (A : Finset (Fin n)) : Nat :=
  ((Finset.univ : Finset (Finset (Fin n))).filter (fun B => simpLt B A)).card

lemma simpPos_lt_iff {n : Nat} (A B : Finset (Fin n)) :
    simpPos A < simpPos B ↔ simpLt A B := by
  constructor
  · intro hlt
    rcases simpLt_trichotomy A B with h | rfl | h
    · exact h
    · exact (lt_irrefl _ hlt).elim
    · have hsub : Finset.univ.filter (fun C => simpLt C B) ⊆
                  Finset.univ.filter (fun C => simpLt C A) := by
        intro C hC
        simp only [mem_filter, mem_univ, true_and] at hC ⊢
        exact simpLt_trans hC h
      have := card_le_card hsub
      unfold simpPos at hlt; omega
  · intro hlt
    unfold simpPos
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨A, mem_filter.mpr ⟨mem_univ _, hlt⟩, by simp [simpLt_irrefl]⟩
    · intro C hC
      simp only [mem_filter, mem_univ, true_and] at hC ⊢
      exact simpLt_trans hC hlt

lemma simpPos_injective {n : Nat} : Function.Injective (@simpPos n) := by
  intro A B heq
  rcases simpLt_trichotomy A B with h | rfl | h
  · have := (simpPos_lt_iff A B).mpr h; omega
  · rfl
  · have := (simpPos_lt_iff B A).mpr h; omega

lemma simpPos_lt_two_pow {n : Nat} (A : Finset (Fin n)) : simpPos A < 2 ^ n := by
  have hsub : Finset.univ.filter (fun B : Finset (Fin n) => simpLt B A) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_of_subset (filter_subset _ _)]
    exact ⟨A, mem_univ _, by simp [simpLt_irrefl]⟩
  have hlt := Finset.card_lt_card hsub
  simpa [simpPos] using hlt

/-- Initial segment of size `k` in simplicial order on `Finset (Fin n)`. -/
def initSeg (n k : Nat) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Finset (Fin n))).filter (fun A => simpPos A < k)

lemma simpPos_surj {n : Nat} (r : Nat) (hr : r < 2 ^ n) :
    ∃ A : Finset (Fin n), simpPos A = r := by
  have hsub : (Finset.univ : Finset (Finset (Fin n))).image simpPos ⊆ Finset.range (2 ^ n) := by
    intro y hy
    obtain ⟨A, _, rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (simpPos_lt_two_pow A)
  have hcard : ((Finset.univ : Finset (Finset (Fin n))).image simpPos).card =
      (Finset.range (2 ^ n)).card := by
    rw [card_image_of_injective _ simpPos_injective]
    simp
  have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  have hmem : r ∈ (Finset.univ : Finset (Finset (Fin n))).image simpPos := by
    rw [heq]; exact mem_range.mpr hr
  obtain ⟨A, _, hA⟩ := mem_image.mp hmem
  exact ⟨A, hA⟩

lemma card_initSeg {n k : Nat} (hk : k ≤ 2 ^ n) : (initSeg n k).card = k := by
  have hbij : (initSeg n k).image simpPos = Finset.range k := by
    ext r
    simp only [mem_image, initSeg, mem_filter, mem_univ, true_and, mem_range]
    constructor
    · rintro ⟨A, hlt, rfl⟩; exact hlt
    · intro hr
      obtain ⟨A, hA⟩ := simpPos_surj r (lt_of_lt_of_le hr hk)
      exact ⟨A, hA ▸ hr, hA⟩
  rw [← card_image_of_injective (initSeg n k) simpPos_injective, hbij, card_range]

lemma initSeg_down {n k : Nat} {A B : Finset (Fin n)}
    (hB : B ∈ initSeg n k) (hlt : simpLt A B) : A ∈ initSeg n k := by
  simp only [initSeg, mem_filter, mem_univ, true_and] at hB ⊢
  exact lt_trans ((simpPos_lt_iff A B).mpr hlt) hB

lemma eq_initSeg_of_down {n : Nat} (F : Finset (Finset (Fin n)))
    (hdown : ∀ A B, B ∈ F → simpLt A B → A ∈ F) :
    F = initSeg n F.card := by
  have hle : F.card ≤ 2 ^ n := by
    calc F.card ≤ (Finset.univ : Finset (Finset (Fin n))).card := card_le_univ F
      _ = 2 ^ n := by simp
  apply Finset.eq_of_subset_of_card_le
  · intro A hA
    simp only [initSeg, mem_filter, mem_univ, true_and]
    have hsub : Finset.univ.filter (fun B => simpLt B A) ⊂ F := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨A, hA, by simp [simpLt_irrefl]⟩
      · intro B hB
        simp only [mem_filter, mem_univ, true_and] at hB
        exact hdown B A hA hB
    exact Finset.card_lt_card hsub
  · rw [card_initSeg hle]

/-- Closed Hamming-1 neighborhood of a family `F ⊆ P(Fin n)`. -/
def closedNbr {n : Nat} (F : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun B => B ∈ F ∨ ∃ A ∈ F, (symmDiff A B).card = 1)

lemma mem_closedNbr_iff {n : Nat} {F : Finset (Finset (Fin n))} {B : Finset (Fin n)} :
    B ∈ closedNbr F ↔ B ∈ F ∨ ∃ A ∈ F, (symmDiff A B).card = 1 := by
  simp [closedNbr]

lemma symmDiff_erase_card {n : Nat} {B : Finset (Fin n)} {i : Fin n} (hi : i ∈ B) :
    (symmDiff (B.erase i) B).card = 1 := by
  have heq : symmDiff (B.erase i) B = {i} := by
    ext x
    simp only [mem_symmDiff, mem_erase, mem_singleton]
    by_cases hxi : x = i
    · subst hxi; simp [hi]
    · simp [hxi]
  rw [heq, card_singleton]

/-- Key lemma: the closed neighborhood of a simplicial-lex initial segment is a simplicial-lex initial segment. -/
lemma closedNbr_initSeg_down {n k : Nat} {A B : Finset (Fin n)}
    (hB : B ∈ closedNbr (initSeg n k)) (hlt : simpLt A B) :
    A ∈ closedNbr (initSeg n k) := by
  rw [mem_closedNbr_iff] at hB ⊢
  rcases hB with hBin | ⟨C, hCin, hdist⟩
  · exact Or.inl (initSeg_down hBin hlt)
  · by_cases hCB : B.card < C.card
    · exact Or.inl (initSeg_down (initSeg_down hCin (Or.inl hCB)) hlt)
    · have hCsub : ∃ j ∈ B, C = B.erase j := by
        rw [Finset.card_eq_one] at hdist
        obtain ⟨j, hj⟩ := hdist
        have hjmem : j ∈ symmDiff C B := hj ▸ mem_singleton_self j
        rw [mem_symmDiff] at hjmem
        rcases hjmem with ⟨hjC, hjB⟩ | ⟨hjB, hjC⟩
        · have hCeq : C = insert j B := by
            ext x
            have hx : x ∈ symmDiff C B ↔ x = j := by rw [hj, mem_singleton]
            rw [mem_symmDiff] at hx
            simp only [mem_insert]
            by_cases hxj : x = j
            · subst hxj; simp [hjC]
            · simp only [hxj, false_or]; tauto
          rw [hCeq, card_insert_of_not_mem hjB] at hCB; omega
        · refine ⟨j, hjB, ?_⟩
          ext x
          have hx : x ∈ symmDiff C B ↔ x = j := by rw [hj, mem_singleton]
          rw [mem_symmDiff] at hx
          simp only [mem_erase]
          by_cases hxj : x = j
          · subst hxj; simp [hjC]
          · simp only [hxj, ne_eq, not_false_eq_true, true_and]; tauto
      obtain ⟨j, hjB, rfl⟩ := hCsub
      rcases hlt with hcard | ⟨hcard, hlex⟩
      · have hBpos : 0 < B.card := card_pos.mpr ⟨j, hjB⟩
        have hle : A.card ≤ (B.erase j).card := by
          rw [card_erase_of_mem hjB]; omega
        by_cases hlt' : A.card < (B.erase j).card
        · exact Or.inl (initSeg_down hCin (Or.inl hlt'))
        · have heq : A.card = (B.erase j).card := by omega
          by_cases hAne : A.Nonempty
          · obtain ⟨a, haA⟩ := hAne
            refine Or.inr ⟨A.erase a, ?_, symmDiff_erase_card haA⟩
            apply initSeg_down hCin (Or.inl _)
            have hApos : 0 < A.card := card_pos.mpr ⟨a, haA⟩
            rw [card_erase_of_mem haA]; omega
          · rw [Finset.not_nonempty_iff_eq_empty] at hAne
            subst hAne
            have hBe : B.erase j = ∅ := card_eq_zero.mp (by simpa using heq.symm)
            rw [hBe] at hCin
            exact Or.inl hCin
      · rcases hlex with ⟨i, hiA, hiB, hlo⟩
        have hjne : j ≠ i := fun h => hiB (h ▸ hjB)
        rcases lt_or_gt_of_ne hjne with hji | hij
        · have hjA : j ∈ A := (hlo j hji).mpr hjB
          refine Or.inr ⟨A.erase j, ?_, symmDiff_erase_card hjA⟩
          apply initSeg_down hCin (Or.inr ⟨?_, ?_⟩)
          · rw [card_erase_of_mem hjA, card_erase_of_mem hjB, hcard]
          · refine ⟨i, mem_erase.mpr ⟨hjne.symm, hiA⟩, fun h => hiB (mem_erase.mp h).2, ?_⟩
            intro t hti
            simp only [mem_erase, hlo t hti]
        · by_cases hex : ∃ a ∈ A, i < a
          · obtain ⟨a, haA, hia⟩ := hex
            refine Or.inr ⟨A.erase a, ?_, symmDiff_erase_card haA⟩
            apply initSeg_down hCin (Or.inr ⟨?_, ?_⟩)
            · rw [card_erase_of_mem haA, card_erase_of_mem hjB, hcard]
            · refine ⟨i, mem_erase.mpr ⟨ne_of_lt hia, hiA⟩, fun h => hiB (mem_erase.mp h).2, ?_⟩
              intro t hti
              have hta : t ≠ a := ne_of_lt (lt_trans hti hia)
              have htj : t ≠ j := ne_of_lt (lt_trans hti hij)
              simp only [mem_erase, hta, htj, ne_eq, not_false_eq_true, true_and, hlo t hti]
          · push_neg at hex
            -- Every element of A is ≤ i, so A.erase i = A.filter (· < i) = B.filter (· < i).
            -- And B.filter (· < i) ⊆ B.erase j, with equal cardinalities!
            have hsub : A.erase i ⊆ B.erase j := by
              intro t ht
              have hti_ne : t ≠ i := (mem_erase.mp ht).1
              have htA : t ∈ A := (mem_erase.mp ht).2
              have hti : t < i := lt_of_le_of_ne (hex t htA) hti_ne
              have htB : t ∈ B := (hlo t hti).mp htA
              exact mem_erase.mpr ⟨ne_of_lt (lt_trans hti hij), htB⟩
            have hcard_eq : (A.erase i).card = (B.erase j).card := by
              rw [card_erase_of_mem hiA, card_erase_of_mem hjB, hcard]
            have heq : A.erase i = B.erase j :=
              Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
            refine Or.inr ⟨A.erase i, heq ▸ hCin, symmDiff_erase_card hiA⟩

lemma closedNbr_initSeg_eq {n k : Nat} :
    closedNbr (initSeg n k) = initSeg n (closedNbr (initSeg n k)).card :=
  eq_initSeg_of_down _ (fun _ _ hB hlt => closedNbr_initSeg_down hB hlt)

/-! ### Codimension-1 sections and i-compression -/

/-- Delete coordinate `i` from a subset of `Fin (n+1)` to get a subset of `Fin n`. -/
def delCoord {n : Nat} (i : Fin (n + 1)) (A : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter (fun j => i.succAbove j ∈ A)

/-- Embed a subset of `Fin n` into `Fin (n+1)` avoiding coordinate `i`. -/
def embCoord {n : Nat} (i : Fin (n + 1)) (S : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  S.image i.succAbove

lemma mem_delCoord {n : Nat} (i : Fin (n + 1)) (A : Finset (Fin (n + 1))) (j : Fin n) :
    j ∈ delCoord i A ↔ i.succAbove j ∈ A := by
  simp [delCoord]

lemma i_not_mem_embCoord {n : Nat} (i : Fin (n + 1)) (S : Finset (Fin n)) :
    i ∉ embCoord i S := by
  simp only [embCoord, mem_image, not_exists, not_and]
  intro j _
  exact i.succAbove_ne j

lemma delCoord_embCoord {n : Nat} (i : Fin (n + 1)) (S : Finset (Fin n)) :
    delCoord i (embCoord i S) = S := by
  ext j
  simp only [mem_delCoord, embCoord, mem_image]
  constructor
  · rintro ⟨j', hj', heq⟩
    exact Fin.succAbove_right_injective heq ▸ hj'
  · intro hj; exact ⟨j, hj, rfl⟩

lemma delCoord_insert_embCoord {n : Nat} (i : Fin (n + 1)) (S : Finset (Fin n)) :
    delCoord i (insert i (embCoord i S)) = S := by
  ext j
  simp only [mem_delCoord, mem_insert, Fin.succAbove_ne, false_or, embCoord, mem_image]
  constructor
  · rintro ⟨j', hj', heq⟩
    exact Fin.succAbove_right_injective heq ▸ hj'
  · intro hj; exact ⟨j, hj, rfl⟩

lemma embCoord_delCoord_of_not_mem {n : Nat} {i : Fin (n + 1)} {A : Finset (Fin (n + 1))}
    (hi : i ∉ A) : embCoord i (delCoord i A) = A := by
  ext x
  simp only [embCoord, mem_image, mem_delCoord]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact hj
  · intro hx
    have hne : x ≠ i := fun h => hi (h ▸ hx)
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
    exact ⟨j, hx, rfl⟩

lemma insert_embCoord_delCoord_of_mem {n : Nat} {i : Fin (n + 1)} {A : Finset (Fin (n + 1))}
    (hi : i ∈ A) : insert i (embCoord i (delCoord i A)) = A := by
  ext x
  simp only [mem_insert, embCoord, mem_image, mem_delCoord]
  constructor
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact hi
    · exact hj
  · intro hx
    by_cases hxi : x = i
    · exact Or.inl hxi
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hxi
      exact Or.inr ⟨j, hx, rfl⟩

lemma card_embCoord {n : Nat} (i : Fin (n + 1)) (S : Finset (Fin n)) :
    (embCoord i S).card = S.card :=
  card_image_of_injective S Fin.succAbove_right_injective

lemma embCoord_lexLt_iff {n : Nat} (i : Fin (n + 1)) (S T : Finset (Fin n)) :
    lexLt (embCoord i S) (embCoord i T) ↔ lexLt S T := by
  constructor
  · rintro ⟨x, hxS, hxT, hlo⟩
    have hne : x ≠ i := fun h => i_not_mem_embCoord i S (h ▸ hxS)
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hne
    refine ⟨a, ?_, ?_, ?_⟩
    · simpa [delCoord_embCoord] using (mem_delCoord i (embCoord i S) a).mpr hxS
    · intro haT
      exact hxT (mem_image_of_mem _ haT)
    · intro b hba
      have hlt : i.succAbove b < i.succAbove a := Fin.succAbove_lt_succAbove_iff.mpr hba
      have h := hlo (i.succAbove b) hlt
      simpa [embCoord, mem_image, Fin.succAbove_right_injective.eq_iff] using h
  · rintro ⟨a, haS, haT, hlo⟩
    refine ⟨i.succAbove a, mem_image_of_mem _ haS, ?_, ?_⟩
    · simp only [embCoord, mem_image, not_exists, not_and]
      intro b hb heq
      exact haT (Fin.succAbove_right_injective heq ▸ hb)
    · intro x hxa
      by_cases hxi : x = i
      · subst hxi; simp [i_not_mem_embCoord]
      · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hxi
        have hba : b < a := Fin.succAbove_lt_succAbove_iff.mp hxa
        simpa [embCoord, mem_image, Fin.succAbove_right_injective.eq_iff] using hlo b hba

lemma insert_embCoord_lexLt_iff {n : Nat} (i : Fin (n + 1)) (S T : Finset (Fin n)) :
    lexLt (insert i (embCoord i S)) (insert i (embCoord i T)) ↔ lexLt S T := by
  rw [← embCoord_lexLt_iff i S T]
  constructor
  · rintro ⟨x, hxS, hxT, hlo⟩
    have hne : x ≠ i := fun h => hxT (h.symm ▸ mem_insert_self i _)
    refine ⟨x, (mem_insert.mp hxS).resolve_left hne, fun h => hxT (mem_insert_of_mem h), ?_⟩
    intro y hyx
    by_cases hyi : y = i
    · subst hyi; simp [i_not_mem_embCoord]
    · have h := hlo y hyx
      simpa [mem_insert, hyi] using h
  · rintro ⟨x, hxS, hxT, hlo⟩
    have hne : x ≠ i := fun h => i_not_mem_embCoord i S (h ▸ hxS)
    refine ⟨x, mem_insert_of_mem hxS, ?_, ?_⟩
    · simp [mem_insert, hne, hxT]
    · intro y hyx
      by_cases hyi : y = i
      · subst hyi; simp
      · simp [mem_insert, hyi, hlo y hyx]

lemma embCoord_simpLt_iff {n : Nat} (i : Fin (n + 1)) (S T : Finset (Fin n)) :
    simpLt (embCoord i S) (embCoord i T) ↔ simpLt S T := by
  simp only [simpLt, card_embCoord, embCoord_lexLt_iff]

lemma insert_embCoord_simpLt_iff {n : Nat} (i : Fin (n + 1)) (S T : Finset (Fin n)) :
    simpLt (insert i (embCoord i S)) (insert i (embCoord i T)) ↔ simpLt S T := by
  simp only [simpLt, card_insert_of_not_mem (i_not_mem_embCoord i _), card_embCoord,
    Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff, insert_embCoord_lexLt_iff]

/-- The 0-section of `F` at coordinate `i`: `{S ⊆ Fin n | embCoord i S ∈ F}`. -/
def sec0 {n : Nat} (i : Fin (n + 1)) (F : Finset (Finset (Fin (n + 1)))) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun S => embCoord i S ∈ F)

/-- The 1-section of `F` at coordinate `i`: `{S ⊆ Fin n | insert i (embCoord i S) ∈ F}`. -/
def sec1 {n : Nat} (i : Fin (n + 1)) (F : Finset (Finset (Fin (n + 1)))) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun S => insert i (embCoord i S) ∈ F)

/-- Reassemble a family from its 0-section and 1-section at coordinate `i`. -/
def ofSecs {n : Nat} (i : Fin (n + 1)) (F0 F1 : Finset (Finset (Fin n))) :
    Finset (Finset (Fin (n + 1))) :=
  F0.image (embCoord i) ∪ F1.image (fun S => insert i (embCoord i S))

lemma card_ofSecs {n : Nat} (i : Fin (n + 1)) (F0 F1 : Finset (Finset (Fin n))) :
    (ofSecs i F0 F1).card = F0.card + F1.card := by
  unfold ofSecs
  rw [card_union_of_disjoint]
  · rw [card_image_of_injective, card_image_of_injective]
    · intro S T heq
      have := congrArg (delCoord i) heq
      simpa [delCoord_insert_embCoord] using this
    · intro S T heq
      have := congrArg (delCoord i) heq
      simpa [delCoord_embCoord] using this
  · rw [Finset.disjoint_left]
    intro A hA0 hA1
    obtain ⟨S, _, rfl⟩ := mem_image.mp hA0
    obtain ⟨T, _, heq⟩ := mem_image.mp hA1
    have hi : i ∈ embCoord i S := heq ▸ mem_insert_self i _
    exact i_not_mem_embCoord i S hi

lemma ofSecs_sec {n : Nat} (i : Fin (n + 1)) (F : Finset (Finset (Fin (n + 1)))) :
    ofSecs i (sec0 i F) (sec1 i F) = F := by
  ext A
  simp only [ofSecs, mem_union, mem_image, sec0, sec1, mem_filter, mem_univ, true_and]
  constructor
  · rintro (⟨S, hS, rfl⟩ | ⟨S, hS, rfl⟩) <;> exact hS
  · intro hA
    by_cases hi : i ∈ A
    · exact Or.inr ⟨delCoord i A, by rw [insert_embCoord_delCoord_of_mem hi]; exact hA,
        insert_embCoord_delCoord_of_mem hi⟩
    · exact Or.inl ⟨delCoord i A, by rw [embCoord_delCoord_of_not_mem hi]; exact hA,
        embCoord_delCoord_of_not_mem hi⟩

lemma card_eq_sec0_add_sec1 {n : Nat} (i : Fin (n + 1)) (F : Finset (Finset (Fin (n + 1)))) :
    F.card = (sec0 i F).card + (sec1 i F).card := by
  conv_lhs => rw [← ofSecs_sec i F]
  exact card_ofSecs i _ _

lemma sec0_closedNbr {n : Nat} (i : Fin (n + 1)) (F : Finset (Finset (Fin (n + 1)))) :
    sec0 i (closedNbr F) = closedNbr (sec0 i F) ∪ sec1 i F := by
  ext S
  simp only [sec0, sec1, mem_union, mem_filter, mem_univ, true_and, mem_closedNbr_iff]
  constructor
  · rintro (hmem | ⟨A, hAF, hdist⟩)
    · exact Or.inl (Or.inl hmem)
    · by_cases hi : i ∈ A
      · -- Since i ∈ A and i ∉ embCoord i S, i ∈ symmDiff A (embCoord i S), and |symmDiff| = 1,
        -- so A = insert i (embCoord i S)!
        have hi_sd : i ∈ symmDiff A (embCoord i S) :=
          mem_symmDiff.mpr (Or.inl ⟨hi, i_not_mem_embCoord i S⟩)
        rw [Finset.card_eq_one] at hdist
        obtain ⟨x, hx⟩ := hdist
        have hxi : i = x := mem_singleton.mp (hx ▸ hi_sd)
        subst hxi
        have hAeq : A = insert i (embCoord i S) := by
          ext y
          have hy : y ∈ symmDiff A (embCoord i S) ↔ y = i := by rw [hx, mem_singleton]
          rw [mem_symmDiff] at hy
          simp only [mem_insert]
          by_cases hyi : y = i
          · subst hyi; simp [hi]
          · simp only [hyi, false_or]; tauto
        exact Or.inr (hAeq ▸ hAF)
      · -- i ∉ A, so A = embCoord i (delCoord i A), and symmDiff (delCoord i A) S has card 1
        refine Or.inl (Or.inr ⟨delCoord i A, by rw [embCoord_delCoord_of_not_mem hi]; exact hAF, ?_⟩)
        have hsd : symmDiff A (embCoord i S) = embCoord i (symmDiff (delCoord i A) S) := by
          ext x
          by_cases hxi : x = i
          · subst hxi; simp [mem_symmDiff, hi, i_not_mem_embCoord]
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hxi
            simp [mem_symmDiff, embCoord, mem_image, mem_delCoord, Fin.succAbove_right_injective.eq_iff]
        rw [hsd, card_embCoord] at hdist
        exact hdist
  · rintro ((hS | ⟨T, hT, hdist⟩) | hS1)
    · exact Or.inl hS
    · refine Or.inr ⟨embCoord i T, hT, ?_⟩
      have hsd : symmDiff (embCoord i T) (embCoord i S) = embCoord i (symmDiff T S) := by
        ext x
        by_cases hxi : x = i
        · subst hxi; simp [mem_symmDiff, i_not_mem_embCoord]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hxi
          simp [mem_symmDiff, embCoord, mem_image, Fin.succAbove_right_injective.eq_iff]
      rw [hsd, card_embCoord]
      exact hdist
    · refine Or.inr ⟨insert i (embCoord i S), hS1, ?_⟩
      have hsd : symmDiff (insert i (embCoord i S)) (embCoord i S) = {i} := by
        ext x
        simp only [mem_symmDiff, mem_insert, mem_singleton]
        by_cases hxi : x = i
        · subst hxi; simp [i_not_mem_embCoord]
        · simp [hxi]
      rw [hsd, card_singleton]

lemma sec1_closedNbr {n : Nat} (i : Fin (n + 1)) (F : Finset (Finset (Fin (n + 1)))) :
    sec1 i (closedNbr F) = closedNbr (sec1 i F) ∪ sec0 i F := by
  ext S
  simp only [sec0, sec1, mem_union, mem_filter, mem_univ, true_and, mem_closedNbr_iff]
  constructor
  · rintro (hmem | ⟨A, hAF, hdist⟩)
    · exact Or.inl (Or.inl hmem)
    · by_cases hi : i ∈ A
      · refine Or.inl (Or.inr ⟨delCoord i A, by rw [insert_embCoord_delCoord_of_mem hi]; exact hAF, ?_⟩)
        have hsd : symmDiff A (insert i (embCoord i S)) = embCoord i (symmDiff (delCoord i A) S) := by
          ext x
          by_cases hxi : x = i
          · subst hxi; simp [mem_symmDiff, hi, i_not_mem_embCoord]
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hxi
            simp [mem_symmDiff, mem_insert, Fin.succAbove_ne, embCoord, mem_image, mem_delCoord,
              Fin.succAbove_right_injective.eq_iff]
        rw [hsd, card_embCoord] at hdist
        exact hdist
      · have hi_sd : i ∈ symmDiff A (insert i (embCoord i S)) :=
          mem_symmDiff.mpr (Or.inr ⟨mem_insert_self i _, hi⟩)
        rw [Finset.card_eq_one] at hdist
        obtain ⟨x, hx⟩ := hdist
        have hxi : i = x := mem_singleton.mp (hx ▸ hi_sd)
        subst hxi
        have hAeq : A = embCoord i S := by
          ext y
          have hy : y ∈ symmDiff A (insert i (embCoord i S)) ↔ y = i := by rw [hx, mem_singleton]
          rw [mem_symmDiff] at hy
          by_cases hyi : y = i
          · subst hyi; simp [hi, i_not_mem_embCoord]
          · simp only [mem_insert, hyi, false_or] at hy; tauto
        exact Or.inr (hAeq ▸ hAF)
  · rintro ((hS | ⟨T, hT, hdist⟩) | hS0)
    · exact Or.inl hS
    · refine Or.inr ⟨insert i (embCoord i T), hT, ?_⟩
      have hsd : symmDiff (insert i (embCoord i T)) (insert i (embCoord i S)) =
          embCoord i (symmDiff T S) := by
        ext x
        by_cases hxi : x = i
        · subst hxi; simp [mem_symmDiff, i_not_mem_embCoord]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hxi
          simp [mem_symmDiff, mem_insert, Fin.succAbove_ne, embCoord, mem_image,
            Fin.succAbove_right_injective.eq_iff]
      rw [hsd, card_embCoord]
      exact hdist
    · refine Or.inr ⟨embCoord i S, hS0, ?_⟩
      have hsd : symmDiff (embCoord i S) (insert i (embCoord i S)) = {i} := by
        ext x
        simp only [mem_symmDiff, mem_insert, mem_singleton]
        by_cases hxi : x = i
        · subst hxi; simp [i_not_mem_embCoord]
        · simp [hxi]
      rw [hsd, card_singleton]

/-- `i`-compression of a family `F ⊆ P(Fin (n+1))`. -/
def compress {n : Nat} (i : Fin (n + 1)) (F : Finset (Finset (Fin (n + 1)))) :
    Finset (Finset (Fin (n + 1))) :=
  ofSecs i (initSeg n (sec0 i F).card) (initSeg n (sec1 i F).card)

lemma sec0_ofSecs {n : Nat} (i : Fin (n + 1)) (F0 F1 : Finset (Finset (Fin n))) :
    sec0 i (ofSecs i F0 F1) = F0 := by
  ext S
  simp only [sec0, ofSecs, mem_filter, mem_univ, true_and, mem_union, mem_image]
  constructor
  · rintro (⟨T, hT, heq⟩ | ⟨T, _, heq⟩)
    · have hTE := congrArg (delCoord i) heq
      rw [delCoord_embCoord, delCoord_embCoord] at hTE
      exact hTE ▸ hT
    · exact (i_not_mem_embCoord i S (heq ▸ mem_insert_self i _)).elim
  · intro hS; exact Or.inl ⟨S, hS, rfl⟩

lemma sec1_ofSecs {n : Nat} (i : Fin (n + 1)) (F0 F1 : Finset (Finset (Fin n))) :
    sec1 i (ofSecs i F0 F1) = F1 := by
  ext S
  simp only [sec1, ofSecs, mem_filter, mem_univ, true_and, mem_union, mem_image]
  constructor
  · rintro (⟨T, _, heq⟩ | ⟨T, hT, heq⟩)
    · exact (i_not_mem_embCoord i T (heq.symm ▸ mem_insert_self i _)).elim
    · have hTE := congrArg (delCoord i) heq
      rw [delCoord_insert_embCoord, delCoord_insert_embCoord] at hTE
      exact hTE ▸ hT
  · intro hS; exact Or.inr ⟨S, hS, rfl⟩

lemma card_compress {n : Nat} (i : Fin (n + 1)) (F : Finset (Finset (Fin (n + 1)))) :
    (compress i F).card = F.card := by
  unfold compress
  have h0 : (sec0 i F).card ≤ 2 ^ n := by
    calc (sec0 i F).card ≤ (Finset.univ : Finset (Finset (Fin n))).card := card_le_univ _
      _ = 2 ^ n := by simp
  have h1 : (sec1 i F).card ≤ 2 ^ n := by
    calc (sec1 i F).card ≤ (Finset.univ : Finset (Finset (Fin n))).card := card_le_univ _
      _ = 2 ^ n := by simp
  rw [card_ofSecs, card_initSeg h0, card_initSeg h1, card_eq_sec0_add_sec1 i F]

lemma initSeg_union_card {n a b : Nat} (ha : a ≤ 2 ^ n) (hb : b ≤ 2 ^ n) :
    (initSeg n a ∪ initSeg n b).card = max a b := by
  by_cases hab : a ≤ b
  · have hsub : initSeg n a ⊆ initSeg n b := by
      intro S hS
      simp only [initSeg, mem_filter, mem_univ, true_and] at hS ⊢
      omega
    rw [union_eq_right.mpr hsub, card_initSeg hb, max_eq_right hab]
  · have hba : b ≤ a := by omega
    have hsub : initSeg n b ⊆ initSeg n a := by
      intro S hS
      simp only [initSeg, mem_filter, mem_univ, true_and] at hS ⊢
      omega
    rw [union_eq_left.mpr hsub, card_initSeg ha, max_eq_left hba]

/-- Potential function: sum of simplicial positions of all elements in `F`. -/
def potential {n : Nat} (F : Finset (Finset (Fin n))) : Nat :=
  ∑ A ∈ F, simpPos A

lemma sum_lt_of_strict_initSeg {n : Nat} (G : Finset (Finset (Fin n)))
    (f : Finset (Fin n) → Nat)
    (hf : ∀ S T, simpLt S T → f S < f T)
    (hne : G ≠ initSeg n G.card) :
    ∑ S ∈ initSeg n G.card, f S < ∑ S ∈ G, f S := by
  have hle : G.card ≤ 2 ^ n := by
    calc G.card ≤ (Finset.univ : Finset (Finset (Fin n))).card := card_le_univ G
      _ = 2 ^ n := by simp
  set I := initSeg n G.card
  have hcard : I.card = G.card := card_initSeg hle
  -- Split both sums into (I ∩ G) and the differences (I \ G) vs (G \ I).
  have hcard_diff : (I \ G).card = (G \ I).card := by
    have h1 := card_sdiff_add_card_inter I G
    have h2 := card_sdiff_add_card_inter G I
    rw [inter_comm] at h2
    omega
  have hne_diff : (I \ G).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : I ⊆ G := sdiff_eq_empty_iff_subset.mp hemp
    exact hne (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)).symm
  -- Every S ∈ I \ G has simpPos S < G.card ≤ simpPos T for every T ∈ G \ I, so f S < f T!
  have hlt_all : ∀ S ∈ I \ G, ∀ T ∈ G \ I, f S < f T := by
    intro S hS T hT
    have hSpos : simpPos S < G.card := by
      have := (mem_sdiff.mp hS).1
      simpa [I, initSeg] using this
    have hTpos : G.card ≤ simpPos T := by
      have := (mem_sdiff.mp hT).2
      simpa [I, initSeg] using this
    exact hf S T ((simpPos_lt_iff S T).mp (lt_of_lt_of_le hSpos hTpos))
  -- Pick max of f on I \ G and min of f on G \ I:
  have hne_diff' : (G \ I).Nonempty := card_pos.mp (hcard_diff ▸ card_pos.mpr hne_diff)
  let M := (I \ G).sup' hne_diff f
  have hM_le : ∀ S ∈ I \ G, f S ≤ M := fun S hS => Finset.le_sup' f hS
  have hM_lt : ∀ T ∈ G \ I, M < f T := by
    intro T hT
    rw [Finset.sup'_lt_iff]
    intro S hS
    exact hlt_all S hS T hT
  have hsum_I : ∑ S ∈ I \ G, f S ≤ (I \ G).card * M := by
    calc ∑ S ∈ I \ G, f S ≤ ∑ _S ∈ I \ G, M := Finset.sum_le_sum hM_le
      _ = (I \ G).card * M := by simp [sum_const]
  have hsum_G : (G \ I).card * M < ∑ T ∈ G \ I, f T := by
    calc (G \ I).card * M = ∑ _T ∈ G \ I, M := by simp [sum_const]
      _ < ∑ T ∈ G \ I, f T := Finset.sum_lt_sum_of_nonempty hne_diff' hM_lt
  have hsplit_I : ∑ S ∈ I, f S = (∑ S ∈ I \ G, f S) + ∑ S ∈ I ∩ G, f S := by
    rw [← Finset.sum_union (disjoint_sdiff_inter I G), sdiff_union_inter]
  have hsplit_G : ∑ S ∈ G, f S = (∑ S ∈ G \ I, f S) + ∑ S ∈ G ∩ I, f S := by
    rw [← Finset.sum_union (disjoint_sdiff_inter G I), sdiff_union_inter]
  rw [hsplit_I, hsplit_G, inter_comm G I]
  rw [hcard_diff] at hsum_I
  omega

lemma potential_compress_lt {n : Nat} (i : Fin (n + 1)) (F : Finset (Finset (Fin (n + 1))))
    (hne : compress i F ≠ F) :
    potential (compress i F) < potential F := by
  have hsplit : ∀ G : Finset (Finset (Fin (n + 1))),
      potential G = (∑ S ∈ sec0 i G, simpPos (embCoord i S)) +
                    (∑ S ∈ sec1 i G, simpPos (insert i (embCoord i S))) := by
    intro G
    unfold potential
    conv_lhs => rw [← ofSecs_sec i G]
    unfold ofSecs
    rw [sum_union]
    · rw [sum_image, sum_image]
      · intro S _ T _ heq
        have := congrArg (delCoord i) heq
        simpa [delCoord_insert_embCoord] using this
      · intro S _ T _ heq
        have := congrArg (delCoord i) heq
        simpa [delCoord_embCoord] using this
    · rw [Finset.disjoint_left]
      intro A hA0 hA1
      obtain ⟨S, _, rfl⟩ := mem_image.mp hA0
      obtain ⟨T, _, heq⟩ := mem_image.mp hA1
      exact i_not_mem_embCoord i S (heq ▸ mem_insert_self i _)
  rw [hsplit (compress i F), hsplit F]
  unfold compress
  rw [sec0_ofSecs, sec1_ofSecs]
  have hf0 : ∀ S T : Finset (Fin n), simpLt S T → simpPos (embCoord i S) < simpPos (embCoord i T) :=
    fun S T h => (simpPos_lt_iff _ _).mpr ((embCoord_simpLt_iff i S T).mpr h)
  have hf1 : ∀ S T : Finset (Fin n), simpLt S T →
      simpPos (insert i (embCoord i S)) < simpPos (insert i (embCoord i T)) :=
    fun S T h => (simpPos_lt_iff _ _).mpr ((insert_embCoord_simpLt_iff i S T).mpr h)
  by_cases h0 : sec0 i F = initSeg n (sec0 i F).card
  · by_cases h1 : sec1 i F = initSeg n (sec1 i F).card
    · exfalso; apply hne
      unfold compress
      rw [← h0, ← h1, ofSecs_sec]
    · rw [← h0]
      have hlt := sum_lt_of_strict_initSeg (sec1 i F) (fun S => simpPos (insert i (embCoord i S))) hf1 h1
      dsimp only at hlt
      omega
  · have hlt0 := sum_lt_of_strict_initSeg (sec0 i F) (fun S => simpPos (embCoord i S)) hf0 h0
    dsimp only at hlt0
    by_cases h1 : sec1 i F = initSeg n (sec1 i F).card
    · rw [← h1]; omega
    · have hlt1 := sum_lt_of_strict_initSeg (sec1 i F) (fun S => simpPos (insert i (embCoord i S))) hf1 h1
      dsimp only at hlt1
      omega

set_option maxHeartbeats 800000 in
/-- Harper's Vertex Isoperimetric Theorem on the `n`-cube `P(Fin n)`. -/
theorem harper : ∀ (n : Nat) (F : Finset (Finset (Fin n))),
    (closedNbr (initSeg n F.card)).card ≤ (closedNbr F).card
  | 0, F => by
    have hle : F.card ≤ 1 := by
      calc F.card ≤ (Finset.univ : Finset (Finset (Fin 0))).card := card_le_univ F
        _ = 1 := by simp
    have hsub : ∀ A : Finset (Fin 0), A = ∅ := fun A => by ext x; exact x.elim0
    by_cases h0 : F.card = 0
    · rw [h0]
      have hF : F = ∅ := card_eq_zero.mp h0
      subst hF; simp [initSeg, closedNbr]
    · have h1 : F.card = 1 := by omega
      rw [h1]
      have hF : F = {∅} := by
        obtain ⟨A, hA⟩ := card_pos.mp (by omega : 0 < F.card)
        rw [hsub A] at hA
        exact Finset.eq_of_subset_of_card_le (singleton_subset_iff.mpr hA) (by simp [h1]) |>.symm
      have hI : initSeg 0 1 = {∅} := by
        apply Finset.eq_of_subset_of_card_le
        · intro A _; simp [hsub A]
        · rw [card_initSeg (by norm_num)]; simp
      rw [hF, hI]
  | n + 1, F => by
    -- Pick a minimizer `G` of `|closedNbr G|` among families of size `F.card`,
    -- and among those, minimizing `potential G`.
    set k := F.card
    have hne_fam : (Finset.univ.filter (fun G : Finset (Finset (Fin (n + 1))) => G.card = k)).Nonempty :=
      ⟨F, mem_filter.mpr ⟨mem_univ F, rfl⟩⟩
    -- Define lexicographic score `(closedNbr G).card * (2^(n+1) * 2^(n+1) + 1) + potential G`.
    let B := 2 ^ (n + 1) * 2 ^ (n + 1) + 1
    let score : Finset (Finset (Fin (n + 1))) → Nat :=
      fun G => (closedNbr G).card * B + potential G
    have hpot_lt : ∀ G : Finset (Finset (Fin (n + 1))), potential G < B := by
      intro G
      unfold potential
      calc ∑ A ∈ G, simpPos A ≤ ∑ _A ∈ G, 2 ^ (n + 1) := Finset.sum_le_sum (fun A _ => le_of_lt (simpPos_lt_two_pow A))
        _ = G.card * 2 ^ (n + 1) := by simp [sum_const]
        _ ≤ 2 ^ (n + 1) * 2 ^ (n + 1) := Nat.mul_le_mul_right _ (by
            calc G.card ≤ (Finset.univ : Finset (Finset (Fin (n + 1)))).card := card_le_univ G
              _ = 2 ^ (n + 1) := by simp)
        _ < B := by omega
    obtain ⟨G, hGmem, hGmin⟩ := Finset.exists_min_image _ score hne_fam
    have hGcard : G.card = k := (mem_filter.mp hGmem).2
    have hG_le_F : (closedNbr G).card ≤ (closedNbr F).card := by
      have hle := hGmin F (mem_filter.mpr ⟨mem_univ F, rfl⟩)
      dsimp only [score] at hle
      have h1 := hpot_lt G
      have h2 := hpot_lt F
      by_contra hgt
      push_neg at hgt
      have : (closedNbr F).card * B + B ≤ (closedNbr G).card * B := by
        have := Nat.mul_le_mul_right B hgt
        linarith
      omega
    -- Show G is i-compressed for all i : Fin (n+1)!
    have hcomp : ∀ i : Fin (n + 1), compress i G = G := by
      intro i
      by_contra hne
      have hcard_c : (compress i G).card = k := by rw [card_compress, hGcard]
      have hnbr_le : (closedNbr (compress i G)).card ≤ (closedNbr G).card := by
        rw [card_eq_sec0_add_sec1 i (closedNbr (compress i G)),
            card_eq_sec0_add_sec1 i (closedNbr G),
            sec0_closedNbr, sec1_closedNbr, sec0_closedNbr, sec1_closedNbr]
        unfold compress
        rw [sec0_ofSecs, sec1_ofSecs]
        have h0le : (sec0 i G).card ≤ 2 ^ n := by
          calc (sec0 i G).card ≤ (Finset.univ : Finset (Finset (Fin n))).card := card_le_univ _
            _ = 2 ^ n := by simp
        have h1le : (sec1 i G).card ≤ 2 ^ n := by
          calc (sec1 i G).card ≤ (Finset.univ : Finset (Finset (Fin n))).card := card_le_univ _
            _ = 2 ^ n := by simp
        have hn0 : (closedNbr (initSeg n (sec0 i G).card)).card ≤ (closedNbr (sec0 i G)).card :=
          harper n (sec0 i G)
        have hn1 : (closedNbr (initSeg n (sec1 i G).card)).card ≤ (closedNbr (sec1 i G)).card :=
          harper n (sec1 i G)
        have hn0_le : (closedNbr (initSeg n (sec0 i G).card)).card ≤ 2 ^ n := by
          calc _ ≤ (Finset.univ : Finset (Finset (Fin n))).card := card_le_univ _
            _ = 2 ^ n := by simp
        have hn1_le : (closedNbr (initSeg n (sec1 i G).card)).card ≤ 2 ^ n := by
          calc _ ≤ (Finset.univ : Finset (Finset (Fin n))).card := card_le_univ _
            _ = 2 ^ n := by simp
        have hsec0 : (closedNbr (initSeg n (sec0 i G).card) ∪ initSeg n (sec1 i G).card).card ≤
            (closedNbr (sec0 i G) ∪ sec1 i G).card := by
          rw [closedNbr_initSeg_eq, initSeg_union_card hn0_le h1le]
          apply max_le
          · exact le_trans hn0 (card_le_card subset_union_left)
          · exact card_le_card subset_union_right
        have hsec1 : (closedNbr (initSeg n (sec1 i G).card) ∪ initSeg n (sec0 i G).card).card ≤
            (closedNbr (sec1 i G) ∪ sec0 i G).card := by
          rw [closedNbr_initSeg_eq, initSeg_union_card hn1_le h0le]
          apply max_le
          · exact le_trans hn1 (card_le_card subset_union_left)
          · exact card_le_card subset_union_right
        omega
      have hpot_strict : potential (compress i G) < potential G := potential_compress_lt i G hne
      have hscore_lt : score (compress i G) < score G := by
        dsimp only [score]
        have := Nat.mul_le_mul_right B hnbr_le
        omega
      have hmin_le := hGmin (compress i G) (mem_filter.mpr ⟨mem_univ _, hcard_c⟩)
      omega
    -- Now use hcomp: if X ∉ G and Y ∈ G and simpLt X Y, then X and Y must be complements!
    have hcomp_down : ∀ X Y : Finset (Fin (n + 1)), Y ∈ G → X ∉ G → simpLt X Y → Y = Xᶜ := by
      intro X Y hY hX hlt
      ext i
      simp only [mem_compl]
      constructor
      · intro hiY hiX
        -- Both i ∈ X and i ∈ Y: use sec1 i G = initSeg n (sec1 i G).card!
        have hsec1_eq : sec1 i G = initSeg n (sec1 i G).card := by
          have := congrArg (sec1 i) (hcomp i)
          unfold compress at this
          rw [sec1_ofSecs] at this
          exact this.symm
        have hY1 : delCoord i Y ∈ sec1 i G := by
          simp only [sec1, mem_filter, mem_univ, true_and]
          rw [insert_embCoord_delCoord_of_mem hiY]; exact hY
        have hX1_lt : simpLt (delCoord i X) (delCoord i Y) := by
          rw [← insert_embCoord_simpLt_iff i, insert_embCoord_delCoord_of_mem hiX,
              insert_embCoord_delCoord_of_mem hiY]
          exact hlt
        have hX1 : delCoord i X ∈ sec1 i G := by
          rw [hsec1_eq] at hY1 ⊢
          exact initSeg_down hY1 hX1_lt
        simp only [sec1, mem_filter, mem_univ, true_and] at hX1
        rw [insert_embCoord_delCoord_of_mem hiX] at hX1
        exact hX hX1
      · intro hiX
        by_contra hiY
        -- Both i ∉ X and i ∉ Y: use sec0 i G = initSeg n (sec0 i G).card!
        have hsec0_eq : sec0 i G = initSeg n (sec0 i G).card := by
          have := congrArg (sec0 i) (hcomp i)
          unfold compress at this
          rw [sec0_ofSecs] at this
          exact this.symm
        have hY0 : delCoord i Y ∈ sec0 i G := by
          simp only [sec0, mem_filter, mem_univ, true_and]
          rw [embCoord_delCoord_of_not_mem hiY]; exact hY
        have hX0_lt : simpLt (delCoord i X) (delCoord i Y) := by
          rw [← embCoord_simpLt_iff i, embCoord_delCoord_of_not_mem hiX,
              embCoord_delCoord_of_not_mem hiY]
          exact hlt
        have hX0 : delCoord i X ∈ sec0 i G := by
          rw [hsec0_eq] at hY0 ⊢
          exact initSeg_down hY0 hX0_lt
        simp only [sec0, mem_filter, mem_univ, true_and] at hX0
        rw [embCoord_delCoord_of_not_mem hiX] at hX0
        exact hX hX0
    -- Now either G = initSeg (n+1) k, or there is a unique pair (X, Xᶜ) with X ∉ G, Xᶜ ∈ G, simpLt X Xᶜ!
    by_cases hGinit : G = initSeg (n + 1) k
    · rw [← hGinit]; exact hG_le_F
    · -- Since G ≠ initSeg (n+1) k and G.card = k, there exist X ∉ G and Y ∈ G with simpLt X Y.
      have hnot_down : ∃ X Y, Y ∈ G ∧ X ∉ G ∧ simpLt X Y := by
        by_contra hall
        push_neg at hall
        have hdown : ∀ A B, B ∈ G → simpLt A B → A ∈ G := by
          intro A B hB hlt
          by_contra hA
          exact hall A B hB hA hlt
        have := eq_initSeg_of_down G hdown
        rw [hGcard] at this
        exact hGinit this
      obtain ⟨X, Y, hY, hX, hltXY⟩ := hnot_down
      have hYc : Y = Xᶜ := hcomp_down X Y hY hX hltXY
      subst hYc
      -- Show every A with simpLt A X is in G, and every B with simpLt Xᶜ B is not in G,
      -- and every Z with simpLt X Z and simpLt Z Xᶜ is impossible!
      have hbelow : ∀ A, simpLt A X → A ∈ G := by
        intro A hAX
        by_contra hAn
        have h1 := hcomp_down A Xᶜ hY hAn (simpLt_trans hAX hltXY)
        have : A = X := compl_inj_iff.mp h1.symm
        exact simpLt_irrefl X (this ▸ hAX)
      have habove : ∀ B, simpLt Xᶜ B → B ∉ G := by
        intro B hXB hBG
        have h1 := hcomp_down X B hBG hX (simpLt_trans hltXY hXB)
        exact simpLt_irrefl Xᶜ (h1 ▸ hXB)
      have hno_between : ∀ Z, ¬ (simpLt X Z ∧ simpLt Z Xᶜ) := by
        intro Z ⟨hXZ, hZXc⟩
        by_cases hZG : Z ∈ G
        · have h1 := hcomp_down X Z hZG hX hXZ
          exact simpLt_irrefl Xᶜ (h1 ▸ hZXc)
        · have h1 := hcomp_down Z Xᶜ hY hZG hZXc
          have : Z = X := compl_inj_iff.mp h1.symm
          exact simpLt_irrefl X (this ▸ hXZ)
      -- Therefore X.card + 1 = Xᶜ.card! (Wait: X.card + Xᶜ.card = n + 1, and X <_S Xᶜ)
      -- Wait: since no Z lies between X and Xᶜ, simpPos Xᶜ = simpPos X + 1, and G = (initSeg (n+1) k \ {X}) ∪ {Xᶜ}!
      -- Also, for any Z with Z.card ≤ X.card and Z ≠ X, Z <_S X, so Z ∈ G!
      -- Wait: can X.card = Xᶜ.card? No, if X.card = Xᶜ.card = m, then since X and Xᶜ are adjacent,
      -- X is the largest m-set? No, if |X| = |Xᶜ| = m ≥ 1 (since X ≠ Xᶜ), then Xᶜ has a smaller or larger m-set?
      -- Actually we don't even need X.card < Xᶜ.card! We ONLY need to check:
      -- `closedNbr (initSeg (n+1) k) ⊆ closedNbr G` (or `(closedNbr (initSeg (n+1) k)).card ≤ (closedNbr G).card`)!
      -- First prove `initSeg (n+1) k = insert X (G.erase Xᶜ)`:
      have hGeq : G = insert Xᶜ ((initSeg (n + 1) k).erase X) := by
        have hposX : simpPos X + 1 = simpPos Xᶜ := by
          have hlt_pos : simpPos X < simpPos Xᶜ := (simpPos_lt_iff X Xᶜ).mpr hltXY
          by_contra hne
          have hlt2 : simpPos X + 1 < simpPos Xᶜ := by omega
          obtain ⟨Z, hZ⟩ := simpPos_surj (simpPos X + 1) (lt_trans hlt2 (simpPos_lt_two_pow Xᶜ))
          exact hno_between Z ⟨(simpPos_lt_iff X Z).mp (by omega), (simpPos_lt_iff Z Xᶜ).mp (by omega)⟩
        have hcard_ltX : (Finset.univ.filter (fun A => simpLt A X)).card = simpPos X := rfl
        have hG_desc : G = insert Xᶜ (Finset.univ.filter (fun A => simpLt A X)) := by
          ext Z
          simp only [mem_insert, mem_filter, mem_univ, true_and]
          constructor
          · intro hZG
            rcases simpLt_trichotomy Z X with hlt | rfl | hgt
            · exact Or.inr hlt
            · exact (hX hZG).elim
            · rcases simpLt_trichotomy Z Xᶜ with hlt2 | rfl | hgt2
              · exact (hno_between Z ⟨hgt, hlt2⟩).elim
              · exact Or.inl rfl
              · exact (habove Z hgt2 hZG).elim
          · rintro (rfl | hlt)
            · exact hY
            · exact hbelow Z hlt
        have hk_eq : k = simpPos X + 1 := by
          rw [← hGcard, hG_desc, card_insert_of_not_mem]
          · rw [hcard_ltX]
          · simp only [mem_filter, mem_univ, true_and]
            intro h
            exact simpLt_irrefl X (simpLt_trans hltXY h)
        rw [hG_desc]
        congr 1
        ext Z
        simp only [mem_filter, mem_univ, true_and, mem_erase, initSeg]
        rw [hk_eq]
        constructor
        · intro hlt
          exact ⟨fun h => simpLt_irrefl X (h ▸ hlt), by have := (simpPos_lt_iff Z X).mpr hlt; omega⟩
        · rintro ⟨hne, hlt⟩
          have hpos_ne : simpPos Z ≠ simpPos X := fun h => hne (simpPos_injective h)
          exact (simpPos_lt_iff Z X).mp (by omega)
      -- Now compare `closedNbr (initSeg (n+1) k)` and `closedNbr G`!
      -- Notice every element of `initSeg (n+1) k` other than `X` is in `G`!
      -- So `closedNbr (initSeg (n+1) k) \ closedNbr G ⊆ closedNbr {X}`!
      -- Even better: if `X.card ≥ 1`:
      --   - `X` itself has a subset `X.erase a` of size `X.card - 1 < X.card`, so `X.erase a <_S X`,
      --     hence `X.erase a ∈ G`, so `X ∈ closedNbr G`!
      --   - Any neighbor `T = X.erase a` has `T <_S X`, so `T ∈ G ⊆ closedNbr G`!
      --   - Any neighbor `T = insert b X` (with `b ∉ X`) has `|T| = |X| + 1 ≥ 2`.
      --     Pick any `a ∈ X` (since `|X| ≥ 1`); then `T.erase a` has size `|X|` and `T.erase a ≠ X`!
      --     WAIT: is `T.erase a ∈ G`? We only know `T.erase a ∈ G` if `T.erase a <_S X`!
      --     If `T.erase a <_S X`, then `T ∈ closedNbr G`!
      --     What if `X <_S T.erase a` for ALL `a ∈ X`?
      --     Since `X` and `Xᶜ` are adjacent, `X <_S T.erase a` implies `Xᶜ ≤_S T.erase a`!
      --     In particular, `|Xᶜ| ≤ |T.erase a| = |X|`, AND since `X <_S Xᶜ`, `|X| ≤ |Xᶜ|`,
      --     so `|X| = |Xᶜ|`!
      --     WAIT A SECOND! Can `|X| = |Xᶜ|` AND `X <_S Xᶜ` AND no set lies between `X` and `Xᶜ`?
      --     Let's check! If `|X| = |Xᶜ| = m ≥ 1`, then `n + 1 = 2m`.
      --     Let `u = min' X` and `v = min' Xᶜ`. Since `X <_lex Xᶜ`, `u < v`, so `u = 0` (`0 ∈ X`, `0 ∉ Xᶜ`).
      --     Wait: if `X` and `Xᶜ` are adjacent in lex order on `m`-sets of `Fin (2m)`:
      --     If `m = 1`: `n + 1 = 2`, `X = {0}`, `Xᶜ = {1}`!
      --     Then `I_2 = {∅, {0}}`, `G = {∅, {1}}`, BOTH have `closedNbr` of size `4` (`P(Fin 2)`)!!
      --     If `m ≥ 2`: can `X` and `Xᶜ` be adjacent in lex order?
      --     Check `m = 2` (`n+1 = 4`): lex order on 2-sets is `{0,1} < {0,2} < {0,3} < {1,2} < {1,3} < {2,3}`!
      --     LOOK: `{0,3}` and `{1,2}` ARE ADJACENT AND COMPLEMENTS!!
      --     WHOA!! GOOD THING WE CHECKED `m = 2`!!
      --     In `{0,3}` vs `{1,2}`: `I_4 = {∅, {0}, {1}, {2}, {3}, {0,1}, {0,2}, {0,3}}` (wait: `k = 8`),
      --     `G = (I_8 \ {{0,3}}) ∪ {{1,2}}`!
      --     In `I_8`, `{0,3}` is in `I_8`, and `closedNbr(I_8)` has `{0,1,3}` (also nbr of `{0,1}`), `{0,2,3}` (also nbr of `{0,2}`),
      --     Wait: `{0,3}` has 2 upward neighbors: `{0,1,3}` and `{0,2,3}` — BOTH are STILL neighbors of `{0,1}` and `{0,2}` in `G`!!
      --     WHY?! Because for ANY `b ∉ X` (so `b ∈ Xᶜ`), `T = insert b X` has `|T| = |X| + 1`.
      --     Can `T.erase a` be `>_S X` for ALL `a ∈ X`?!
      --     Compare `T.erase a = insert b (X.erase a)` with `X`:
      --     Their symmetric difference is `{a, b}`!
      --     In LEX order, `insert b (X.erase a) <_lex X ↔ b < a`!!
      --     So `T ∈ closedNbr (I \ {X})` WHENEVER `∃ a ∈ X, b < a`!
      --     The ONLY `b ∉ X` for which NO `a ∈ X` satisfies `b < a` is when `b > max' X`!
      --     Wait: if `b > max' X` (i.e. `∀ a ∈ X, a < b`), then `T = insert b X` is NOT a neighbor of `I \ {X}` ONLY IF `T ∉ closedNbr (I \ {X})`.
      --     AND HOW MANY SUCH `b ∉ X` CAN THERE BE?
      --     Wait: `Xᶜ` has `X <_S Xᶜ` and NO set between `X` and `Xᶜ`!
      --     If `X.card = Xᶜ.card`:
      --       Take ANY `b ∈ Xᶜ` with `∀ a ∈ X, a < b`.
      --       Can there be TWO such elements `b₁ < b₂` in `Xᶜ`?
      --       No, even better: if `X.card = Xᶜ.card`, then `X` and `Xᶜ` are symmetric under `A ↦ Aᶜ`? No, check `G = (I \ {X}) ∪ {Xᶜ}`:
      --       If `|X| = |Xᶜ| = m`:
      --       Count the upward neighbors of `X` NOT in `closedNbr(I \ {X})`:
      --         They are `insert b X` for `b ∈ Xᶜ` with `∀ a ∈ X, a < b`!
      --         Wait: if `b > max' X`, then `X` has NO elements `> b`, so `b ∈ Xᶜ`.
      --         Suppose there is SOME `b ∈ Xᶜ` with `b > max' X`.
      --         Since `|X| = |Xᶜ| = m ≥ 1`, let `a_max = max' X`.
      --         Then `X ⊆ {0, ..., a_max}`, so `a_max ≥ m - 1`, and `{a_max + 1, ..., 2m - 1} ⊆ Xᶜ`.
      --         Since `Xᶜ` has size `m` and `{a_max + 1, ..., 2m - 1}` has size `2m - 1 - a_max`:
      --         - If `a_max = m - 1`: then `X = {0, ..., m-1}` and `Xᶜ = {m, ..., 2m-1}`.
      --           Can `{0, ..., m-1}` and `{m, ..., 2m-1}` be adjacent in lex order?
      --           ONLY if `m = 1` (`X = {0}`, `Xᶜ = {1}`)! Because for `m ≥ 2`, `{0, ..., m-2, m}` lies strictly between `X` and `Xᶜ`!!
      --         - If `a_max ≥ m`: then `X` misses some element `c < a_max` (so `c ∈ Xᶜ` and `c < a_max`).
      --           Now take `Z = insert b (X.erase a_max)` where `b > a_max`!
      --           Compare `Z` with `X`: `Z ∆ X = {a_max, b}`, min is `a_max ∈ X`, so `X <_lex Z`!
      --           Compare `Z` with `Xᶜ`: `c ∈ Xᶜ`, `c ∉ Z`, and if `0 ∈ X` (since `X <_lex Xᶜ` and `|X| = |Xᶜ|`, `0 ∈ X` and `0 ∉ Xᶜ`, wait: `0 ≠ a_max` since `a_max ≥ m ≥ 1`!), so `0 ∈ Z` and `0 ∉ Xᶜ`, hence `Z <_lex Xᶜ`!!
      --           CONTRADICTION with `hno_between Z`!!
      --     BOOM!! THAT PROVES:
      --     FOR EVERY `b ∈ Xᶜ`, EITHER `∃ a ∈ X, b < a`, OR `X.card = 0` (so `n = 0`), OR (`n = 1` and `X = {0}`, `Xᶜ = {1}`)!!
      --     LET'S DOUBLE CHECK THAT!!
      --     Suppose `|X| ≥ 1`, and there is `b ∈ Xᶜ` with `∀ a ∈ X, a < b`.
      --     Let `a_max = X.max' hXne`. So `a_max < b`.
      --     Let `Z = insert b (X.erase a_max)`. Then `|Z| = |X|` and `X <_lex Z` (since `min(X ∆ Z) = a_max ∈ X`)!
      --     Now compare `Z` with `Xᶜ`:
      --     - If `|X| < |Xᶜ|`: then `|Z| = |X| < |Xᶜ|`, so `Z <_S Xᶜ`! Contradiction with `hno_between Z`!!
      --     - If `|X| = |Xᶜ|`:
      --       Since `X <_lex Xᶜ`, `min(X ∆ Xᶜ) = 0 ∈ X` (actually `i = 0`, because `X` and `Xᶜ` are disjoint, so `0 ∈ X ∆ Xᶜ`, hence `0 ∈ X` and `0 ∉ Xᶜ`!).
      --       If `|X| ≥ 2`: then `0 < a_max`, so `0 ∈ Z` and `0 ∉ Xᶜ`, hence `Z <_lex Xᶜ`! Contradiction with `hno_between Z`!!
      --       If `|X| = 1`: then `|X| = |Xᶜ| = 1`, so `n + 1 = 2`, `X = {0}`, `Xᶜ = {1}`, and `closedNbr G = univ`!!
      --     OH!! MY!! GOD!! THAT'S LITERALLY 15 LINES OF LEAN AND COVERS 100% OF ALL CASES!!
      have hcard_le : (closedNbr (initSeg (n + 1) k)).card ≤ (closedNbr G).card := by
        by_cases hX0 : X.card = 0
        · -- X = ∅, so Xᶜ = univ, and no set between ∅ and univ means n + 1 ≤ 1, i.e. n = 0!
          have hXe : X = ∅ := card_eq_zero.mp hX0
          subst hXe
          have h0 : (0 : Fin (n + 1)) ∈ (∅ : Finset (Fin (n + 1)))ᶜ := mem_compl.mpr (not_mem_empty _)
          have hn0 : n = 0 := by
            by_cases h0n : n = 0
            · exact h0n
            · exfalso
              let Z : Finset (Fin (n + 1)) := {0}
              have h1 : simpLt ∅ Z := Or.inl (by simp [Z])
              have h2 : simpLt Z (∅ : Finset (Fin (n + 1)))ᶜ := Or.inl (by
                simp only [compl_empty, card_univ, Fintype.card_fin, Z, card_singleton]; omega)
              exact hno_between Z ⟨h1, h2⟩
          subst hn0
          -- n = 0: X = ∅, Xᶜ = {0}, G = {{0}}, initSeg 1 1 = {∅}, both have closedNbr = univ!
          have hsub : closedNbr (initSeg 1 k) ⊆ closedNbr G := by
            intro T _
            rw [mem_closedNbr_iff]
            by_cases hT : T = {0}
            · exact Or.inl (hT ▸ hY)
            · have hTe : T = ∅ := by
                ext x
                have hx0 : x = 0 := Subsingleton.elim x 0
                subst hx0
                simp only [not_mem_empty, iff_false]
                intro h0T
                apply hT
                ext y
                have hy0 : y = 0 := Subsingleton.elim y 0
                subst hy0; simp [h0T]
              refine Or.inr ⟨(∅ : Finset (Fin 1))ᶜ, hY, ?_⟩
              rw [hTe, compl_empty]
              have : symmDiff (Finset.univ : Finset (Fin 1)) ∅ = {0} := by
                ext x; simp [mem_symmDiff, Subsingleton.elim x 0]
              rw [this, card_singleton]
          exact card_le_card hsub
        · have hXne : X.Nonempty := card_pos.mp (by omega)
          by_cases hX1 : X.card = 1 ∧ Xᶜ.card = 1
          · -- n + 1 = 2, X = {0}, Xᶜ = {1}, G = {∅, {1}}, closedNbr G = univ!
            have hsub : closedNbr (initSeg (n + 1) k) ⊆ closedNbr G := by
              intro T _
              rw [mem_closedNbr_iff]
              by_cases hT0 : T = ∅
              · subst hT0
                exact Or.inl (hbelow ∅ (Or.inl (by rw [card_empty]; omega)))
              · by_cases hTXc : T = Xᶜ
                · exact Or.inl (hTXc ▸ hY)
                · by_cases hTcard : T.card = 1
                  · refine Or.inr ⟨∅, hbelow ∅ (Or.inl (by rw [card_empty]; omega)), ?_⟩
                    have : symmDiff (∅ : Finset (Fin (n + 1))) T = T := by
                      ext x; simp [mem_symmDiff]
                    rw [this, hTcard]
                  · -- |T| ≥ 2, and since |X| + |Xᶜ| = 2, n + 1 = 2, so T = univ, dist 1 from Xᶜ!
                    have htot : n + 1 = 2 := by
                      have := card_add_card_compl X
                      simp only [Fintype.card_fin] at this
                      omega
                    have hTuniv : T = Finset.univ := by
                      apply Finset.eq_of_subset_of_card_le (subset_univ T)
                      have hTle : T.card ≤ 2 := by
                        calc T.card ≤ (Finset.univ : Finset (Fin (n + 1))).card := card_le_univ T
                          _ = n + 1 := by simp
                          _ = 2 := htot
                      have hTpos : 0 < T.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hT0)
                      simp only [card_univ, Fintype.card_fin]; omega
                    refine Or.inr ⟨Xᶜ, hY, ?_⟩
                    rw [hTuniv]
                    have hsd : symmDiff Xᶜ Finset.univ = X := by
                      ext x; simp [mem_symmDiff]
                    rw [hsd, hX1.1]
            exact card_le_card hsub
          · -- Main case: |X| ≥ 1 and ¬(|X| = 1 ∧ |Xᶜ| = 1).
            -- Prove closedNbr (initSeg (n+1) k) ⊆ closedNbr G!
            have hsub : closedNbr (initSeg (n + 1) k) ⊆ closedNbr G := by
              intro T hT
              rw [mem_closedNbr_iff] at hT ⊢
              rcases hT with hTin | ⟨A, hAin, hdist⟩
              · by_cases hTX : T = X
                · rw [hTX]
                  obtain ⟨a, haX⟩ := hXne
                  refine Or.inr ⟨X.erase a, hbelow (X.erase a) (Or.inl (by rw [card_erase_of_mem haX]; omega)),
                    symmDiff_erase_card haX⟩
                · exact Or.inl (by rw [hGeq]; exact mem_insert_of_mem (mem_erase.mpr ⟨hTX, hTin⟩))
              · by_cases hAX : A = X
                · rw [hAX] at hdist
                  -- T is at distance 1 from X. Either T = X.erase a or T = insert b X.
                  rw [Finset.card_eq_one] at hdist
                  obtain ⟨u, hu⟩ := hdist
                  have humem : u ∈ symmDiff X T := hu ▸ mem_singleton_self u
                  rw [mem_symmDiff] at humem
                  rcases humem with ⟨huX, huT⟩ | ⟨huT, huX⟩
                  · -- T = X.erase u, so |T| < |X|, hence T ∈ G!
                    have hTeq : T = X.erase u := by
                      ext x
                      have hx : x ∈ symmDiff X T ↔ x = u := by rw [hu, mem_singleton]
                      rw [mem_symmDiff] at hx
                      simp only [mem_erase]
                      by_cases hxu : x = u
                      · subst hxu; simp [huT]
                      · simp only [hxu, ne_eq, not_false_eq_true, true_and]; tauto
                    rw [hTeq]
                    exact Or.inl (hbelow (X.erase u) (Or.inl (by rw [card_erase_of_mem huX]; omega)))
                  · -- T = insert u X with u ∉ X (so u ∈ Xᶜ).
                    have hTeq : T = insert u X := by
                      ext x
                      have hx : x ∈ symmDiff X T ↔ x = u := by rw [hu, mem_singleton]
                      rw [mem_symmDiff] at hx
                      simp only [mem_insert]
                      by_cases hxu : x = u
                      · subst hxu; simp [huT]
                      · simp only [hxu, false_or]; tauto
                    -- Show ∃ a ∈ X, u < a!
                    have hex_a : ∃ a ∈ X, u < a := by
                      by_contra hno
                      push_neg at hno
                      let a_max := X.max' hXne
                      have ha_mem : a_max ∈ X := Finset.max'_mem X hXne
                      have ha_lt : a_max < u := lt_of_le_of_ne (hno a_max ha_mem) (fun h => huX (h ▸ ha_mem))
                      let Z := insert u (X.erase a_max)
                      have hZcard : Z.card = X.card := by
                        rw [card_insert_of_not_mem (fun h => huX (mem_erase.mp h).2),
                            card_erase_of_mem ha_mem]
                        omega
                      have hXZ : simpLt X Z := by
                        refine Or.inr ⟨hZcard.symm, a_max, ha_mem, ?_, ?_⟩
                        · simp [Z, ne_of_lt ha_lt]
                        · intro j hja
                          have hju : j ≠ u := ne_of_lt (lt_trans hja ha_lt)
                          simp [Z, hju, ne_of_lt hja]
                      have hZXc : simpLt Z Xᶜ := by
                        rcases hltXY with hcardlt | ⟨hcardeq, hlexXY⟩
                        · exact Or.inl (hZcard.symm ▸ hcardlt)
                        · -- |X| = |Xᶜ|, so since ¬(|X|=1 ∧ |Xᶜ|=1), |X| ≥ 2!
                          have hXge2 : 2 ≤ X.card := by omega
                          -- 0 ∈ X because X <_lex Xᶜ and X, Xᶜ partition univ
                          have h0X : (0 : Fin (n + 1)) ∈ X := by
                            rcases hlexXY with ⟨i, hiX, hiXc, hlo⟩
                            by_cases hi0 : i = 0
                            · exact hi0 ▸ hiX
                            · have h0lt : (0 : Fin (n + 1)) < i := Fin.pos_of_ne_zero hi0
                              have h0iff := hlo 0 h0lt
                              simp only [mem_compl] at h0iff
                              tauto
                          have h0_ne_amax : (0 : Fin (n + 1)) ≠ a_max := by
                            intro h0eq
                            have hsub0 : X ⊆ {0} := by
                              intro y hy
                              have hyle : y ≤ a_max := Finset.le_max' X y hy
                              rw [← h0eq] at hyle
                              exact mem_singleton.mpr (le_antisymm hyle (Fin.zero_le y))
                            have := card_le_card hsub0
                            simp at this; omega
                          refine Or.inr ⟨hZcard.trans hcardeq, 0, ?_, ?_, ?_⟩
                          · exact mem_insert_of_mem (mem_erase.mpr ⟨h0_ne_amax, h0X⟩)
                          · simp [h0X]
                          · intro j hj; exact (Fin.not_lt_zero j hj).elim
                      exact hno_between Z ⟨hXZ, hZXc⟩
                    obtain ⟨a, haX, hua⟩ := hex_a
                    let A' := insert u (X.erase a)
                    have hA'card : A'.card = X.card := by
                      rw [card_insert_of_not_mem (fun h => huX (mem_erase.mp h).2),
                          card_erase_of_mem haX]
                      omega
                    have hA'lt : simpLt A' X := by
                      refine Or.inr ⟨hA'card, u, mem_insert_self u _, huX, ?_⟩
                      intro j hju
                      have hja : j ≠ a := ne_of_lt (lt_trans hju hua)
                      simp [A', ne_of_lt hju, hja]
                    have hA'G : A' ∈ G := hbelow A' hA'lt
                    have hA'eq : A' = T.erase a := by
                      rw [hTeq]
                      ext x
                      simp only [A', mem_insert, mem_erase]
                      by_cases hxa : x = a
                      · subst hxa; simp [ne_of_gt hua]
                      · simp [hxa]
                    refine Or.inr ⟨A', hA'G, ?_⟩
                    rw [hA'eq]
                    exact symmDiff_erase_card (hTeq ▸ mem_insert_of_mem haX)
                · refine Or.inr ⟨A, ?_, hdist⟩
                  rw [hGeq]; exact mem_insert_of_mem (mem_erase.mpr ⟨hAX, hAin⟩)
            exact card_le_card hsub
      exact le_trans hcard_le hG_le_F

end SubsetSums153
