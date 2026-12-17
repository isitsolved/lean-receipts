import ThreeResult
open Finset
namespace H17Proof

theorem H17_small_support (A : Finset ℕ) (hc : A.card = 17)
    (odd : ∀ i ∈ A, 0 < i ∧ i % 2 = 1)
    (small : (support A 1).card ≤ 3) :
    ∃ B : Finset ℕ, B ⊆ A ∧ B.card = 6 ∧
      ∀ S T : Finset ℕ, S ⊆ B → T ⊆ B → S.sum id = T.sum id → S = T := by
  by_cases three : (support A 1).card = 3
  · exact H17_three A hc odd three
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  apply H17_two A hc odd
  have hm : residue 1 a ∈ support A 1 := mem_image_of_mem _ ha
  have aux (i j : ℕ) (hi : i ∈ A) (e : residue 1 i = residue 1 j) :
      i ∈ peers A j := mem_filter.mpr ⟨hi,(classEq (by decide : (1:ℤ)%2=1) i j).mp e⟩
  by_cases h : ∃ b ∈ A, residue 1 b ≠ residue 1 a
  · obtain ⟨b,hb,ne⟩ := h
    have sub : {residue 1 b, residue 1 a} ⊆ support A 1 :=
      insert_subset (mem_image_of_mem _ hb) (singleton_subset_iff.mpr hm)
    have eq := eq_of_subset_of_card_le sub (by rw [card_pair ne]; omega)
    refine ⟨b,hb,a,ha,?_⟩
    intro i hi
    have m : residue 1 i ∈ support A 1 := mem_image_of_mem _ hi
    rw [← eq,mem_insert,mem_singleton] at m
    exact mem_union.mpr (m.imp (aux i b hi) (aux i a hi))
  · refine ⟨a,ha,a,ha,?_⟩
    intro i hi
    exact mem_union_left _ (aux i a hi (Classical.byContradiction fun ne => h ⟨i,hi,ne⟩))

#print axioms H17_small_support
end H17Proof

