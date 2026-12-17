import Profile
namespace H17Proof
open Finset

lemma enoughFive : Enough 9 5 :=
  step (n := 5) (step (n := 3) (step (n := 2)
    (step start (by decide) (by decide)) (by decide) (by decide))
    (by decide) (by decide)) (by decide) (by decide)

lemma testFive {x : ℕ} {f : ℕ → ℤ} (lo : 6 ≤ f x % 128) (hi : f x % 128 ≤ 122) :
    CountTest 5 {x} f := by
  have aux : ∀ S : Finset ℕ, S ⊆ {x} → S = ∅ ∨ S = {x} := by
    intro S hs
    by_cases h : x ∈ S
    · exact Or.inr (Subset.antisymm hs (singleton_subset_iff.mpr h))
    · exact Or.inl (eq_empty_iff_forall_not_mem.mpr fun i hi =>
        h ((mem_singleton.mp (hs hi)) ▸ hi))
  intro a b ha hb X Y hx hy e
  rcases aux X hx with rfl|rfl <;> rcases aux Y hy with rfl|rfl <;>
    simp only [sum_empty,sum_singleton] at e <;> constructor <;> first | rfl | omega

lemma fivePlusOne {A : Finset ℕ} {u : ℤ} (sep : Sep A (liftOdd u))
    (big : 9 ≤ (bucket A u 1).card) (x : ℕ) (hx : x ∈ A)
    (lo : 6 ≤ liftOdd u x % 128) (hi : liftOdd u x % 128 ≤ 122) : Goal A := by
  let C := A.filter (fun i => liftOdd u i % 128 = 1)
  have hC : C ⊆ A := filter_subset _ _
  have res : ∀ i ∈ C, liftOdd u i % 128 = 1 := fun i hi => (mem_filter.mp hi).2
  have size : 9 ≤ C.card := by
    have sub : bucket A u 1 ⊆ C.image (liftOdd u) := by
      intro z hz
      obtain ⟨hm,hr⟩ := mem_filter.mp hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hi,hr⟩)
    exact big.trans ((card_le_card sub).trans card_image_le)
  have dis : Disjoint C {x} := by
    rw [disjoint_singleton_right]
    intro hm
    have := res x hm
    omega
  exact countCase u _ (fun i _ => liftSigns u i) hC (singleton_subset_iff.mpr hx)
    dis (fun i hi j hj => sep i (hC hi) j (hC hj)) res size enoughFive
    (by simp) (testFive lo hi)

lemma heavySplit {A : Finset ℕ} {u : ℤ}
    (hc : A.card = 17) (sep : Sep A (liftOdd u))
    (rangeH : ∀ i ∈ A, (liftOdd u i % 128) % 2 = 1 ∧ liftOdd u i % 128 ≤ 63)
    (big : 9 ≤ (bucket A u 1).card) :
    Goal A ∨ (bucket A u 1).card + (bucket A u 3).card + (bucket A u 5).card = 17 := by
  by_cases h : ∃ x ∈ A, 6 ≤ liftOdd u x % 128
  · obtain ⟨x,hx,lo⟩ := h
    exact Or.inl (fivePlusOne sep big x hx lo ((rangeH x hx).2.trans (by decide)))
  right
  have same : bucket A u 1 ∪ bucket A u 3 ∪ bucket A u 5 = A.image (liftOdd u) := by
    ext z
    simp only [bucket,mem_union,mem_filter]
    constructor
    · intro e
      rcases e with (e|e)|e <;> exact e.1
    · intro e
      obtain ⟨x,hx,rfl⟩ := mem_image.mp e
      have hr := rangeH x hx
      have small : ¬6 ≤ liftOdd u x % 128 := fun l => h ⟨x,hx,l⟩
      have m := mem_image_of_mem (liftOdd u) hx
      rw [or_assoc]
      by_cases a : liftOdd u x % 128 = 1
      · exact Or.inl ⟨m,a⟩
      by_cases b : liftOdd u x % 128 = 3
      · exact Or.inr (Or.inl ⟨m,b⟩)
      exact Or.inr (Or.inr ⟨m,by omega⟩)
  have dis (r s : ℤ) (hne : r % 128 ≠ s % 128) : Disjoint (bucket A u r) (bucket A u s) := by
    apply disjoint_left.mpr
    intro z hr hs
    exact hne ((mem_filter.mp hr).2.symm.trans (mem_filter.mp hs).2)
  have eq := congrArg Finset.card same
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dis 1 5 (by decide),dis 3 5 (by decide)⟩),
      card_union_of_disjoint (dis 1 3 (by decide)),card_image_of_injOn
        (show Set.InjOn (liftOdd u) ↑A from fun i hi j hj => sep i hi j hj),hc] at eq
  exact eq
end H17Proof

