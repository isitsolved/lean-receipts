import Frankl78.MatchingTangentsV51

/-! Two distinct triples disjoint from an eight-set on twelve points
determine the eight-set: it is the complement of their union. Counting
the exceptional rows this way saves charge when there are few triples. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2400000

theorem twelve_full_cut_v51 (R : Root F) (hn : (activeGround F).card=12)
    (hspan : R.k≤R.h+8) (h0 : (crownPairsActualV24 F).card=0) :
    ∀ A∈actualCrownV23 F,11≤A.card := by
  intro A ha
  rcases Finset.mem_insert.mp ha with he|hi
  · rw [he]; omega
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hi
  have hm := (root_missing_rank_v23 R hspan v).2
  have hne : (missingV23 F v).card ≠ 2 := by
    intro h
    have hp : missingV23 F v∈crownPairsActualV24 F := Finset.mem_image.mpr
      ⟨v,Finset.mem_filter.mpr ⟨hv,h⟩,rfl⟩
    rw [Finset.card_eq_zero.mp h0] at hp
    simp at hp
  have hd := Finset.card_sdiff_add_card_eq_card (missing_subset_ground_v23 hv)
  unfold absenceV23
  omega

theorem twelve_shared_column_v51 (R : Root F) (hn : (activeGround F).card=12)
    (hcut : ∀ A∈actualCrownV23 F,11≤A.card) {C : Family α} (hs : C⊆crownTriplesV22 F)
    (A : Finset α) (hA : A∈F) :
    let L := C.offDiag.image (fun p=>activeGround F \ (p.1∪p.2))
    12*(∑ T∈C,cutChargeV51 (actualCrownV23 F) T A) ≤
      max 16 (3*(C.card+3))*(A.card-5) + (if A∈L then 48 else 0) := by
  let L := C.offDiag.image (fun p=>activeGround F \ (p.1∪p.2))
  let B := actualCrownV23 F
  by_cases hsmall : A.card≤7
  · have he : (∑ T∈C,cutChargeV51 B T A)=0 := by
      apply Finset.sum_eq_zero
      intro T ht
      have h3 := (Finset.mem_filter.mp (hs ht)).2
      have hu := Finset.card_union_le A T
      have hnot : A∪T∉B := fun h=>by have := hcut _ h; omega
      simp [cutChargeV51,hnot]
    rw [show (∑ T∈C,cutChargeV51 (actualCrownV23 F) T A)=0 from he,mul_zero]
    exact Nat.zero_le _
  obtain ⟨h2,h1⟩ := disjoint_triple_count_v50 R hs A hA (by omega)
  by_cases h8 : A.card=8
  · have h : (∑ T∈C,cutChargeV51 B T A) ≤ ∑ T∈C, 4*(if Disjoint A T then 1 else 0) := by
      apply Finset.sum_le_sum
      intro T ht
      have h3 := (Finset.mem_filter.mp (hs ht)).2
      have hu := Finset.card_union_add_card_inter A T
      by_cases hm : A∪T∈B
      · have := hcut _ hm
        have hd : Disjoint A T := by
          rw [Finset.disjoint_iff_inter_eq_empty,←Finset.card_eq_zero]
          omega
        simp [cutChargeV51,hm,hd]
      · simp [cutChargeV51,hm]
    rw [← Finset.mul_sum,Finset.sum_boole,Nat.cast_id] at h
    have hL : 1<(C.filter (fun T=>Disjoint A T)).card → A∈L := by
      intro hgt
      obtain ⟨X,hx,Y,hy,hne⟩ := Finset.one_lt_card.mp hgt
      obtain ⟨hx,hxd⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy,hyd⟩ := Finset.mem_filter.mp hy
      obtain ⟨hxf,hx3⟩ := Finset.mem_filter.mp (hs hx)
      obtain ⟨hyf,hy3⟩ := Finset.mem_filter.mp (hs hy)
      have hxy : 4≤(X∪Y).card := by
        by_contra! hn'
        have hx' := Finset.eq_of_subset_of_card_le (Finset.subset_union_left (s₁:=X) (s₂:=Y)) (by omega)
        have hy' := Finset.eq_of_subset_of_card_le (Finset.subset_union_right (s₁:=X) (s₂:=Y)) (by omega)
        exact hne (hx'.trans hy'.symm)
      have hsub : X∪Y⊆activeGround F := Finset.union_subset
        (crown_member_ground hxf) (crown_member_ground hyf)
      refine Finset.mem_image.mpr ⟨(X,Y),Finset.mem_offDiag.mpr ⟨hx,hy,hne⟩,?_⟩
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro x ha
        exact Finset.mem_sdiff.mpr ⟨crown_member_ground hA ha,fun hxy=>
          (Finset.mem_union.mp hxy).elim (Finset.disjoint_left.mp hxd ha)
            (Finset.disjoint_left.mp hyd ha)⟩
      have := Finset.card_sdiff_add_card_eq_card hsub
      change (activeGround F \ (X∪Y)).card ≤ A.card
      omega
    change 12*(∑ T∈C,cutChargeV51 B T A) ≤ _ + (if A∈L then 48 else 0)
    rw [h8,show (8:ℕ)-5=3 from rfl]
    by_cases hm : A∈L
    · rw [if_pos hm];omega
    · have := mt hL hm
      rw [if_neg hm];omega
  have h : (∑ T∈C,cutChargeV51 B T A) ≤ ∑ T∈C, (1+3*(if Disjoint A T then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro T _
    unfold cutChargeV51
    split_ifs <;> omega
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_boole,Nat.cast_id,
      Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at h
  have := h1 (by omega)
  apply le_trans _ (Nat.le_add_right _ _)
  rw [show (12:ℕ)=4*3 from rfl,Nat.mul_assoc,Nat.mul_comm (max _ _)]
  unfold B at h
  exact Nat.mul_le_mul (by omega) (by omega)

#print axioms twelve_shared_column_v51

theorem twelve_shared_total_v51 (R : Root F) (hn : (activeGround F).card=12)
    (hspan : R.k≤R.h+8) (hcut : ∀ A∈actualCrownV23 F,11≤A.card)
    {C : Family α} (hs : C⊆crownTriplesV22 F) :
    12*(46*C.card) ≤ 2*(max 16 (3*(C.card+3))*(∑ A∈actualResidualV25 F,(A.card-5))+
      48*(C.card*C.card-C.card)) := by
  let H := actualResidualV25 F
  let L := C.offDiag.image (fun p=>activeGround F \ (p.1∪p.2))
  have h7 : ∀ A∈actualCrownV23 F,7≤A.card := fun _ ha=>le_trans (by decide) (hcut _ ha)
  have hf : ∀ x∈activeGround F, freq H x ≤ R.k-12 := by
    intro x hx
    have := root_residual_column_cap_v25 R hspan hx
    unfold H
    omega
  have hw := weighted_sum_v51 R h7
    (fun _ ha _ hd he=>actual_crown_upward_v50 R hspan ha hd he) hs hf 0
  have hc := actual_residual_card_v25 R
  have hk := R.kBound
  have hk' := root_k_ge_32_v50 R
  have hsize := R.size
  have hl : (46+(18*(R.k-12)+13))*C.card ≤ (8*H.card+15)*C.card :=
    Nat.mul_le_mul_right _ (by unfold H; omega)
  rw [Nat.add_mul,Nat.add_mul (8*_)] at hl
  let Q := ∑ A∈H,∑ T∈C,cutChargeV51 (actualCrownV23 F) T A
  have hlo : 46*C.card≤2*Q := by
    dsimp only [Q,H,actualResidualV25] at hl ⊢
    omega
  have hcost : 12*Q ≤ max 16 (3*(C.card+3))*(∑ A∈H,(A.card-5))+
      48*(C.card*C.card-C.card) := by
    have hh := Finset.sum_le_sum (s:=H) (fun A ha=> twelve_shared_column_v51
      R hn hcut hs A (Finset.mem_sdiff.mp ha).1)
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.sum_filter,
      Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hh
    have hsub : H.filter (fun A=>A∈L) ⊆ L := fun _ h=>(Finset.mem_filter.mp h).2
    have hcap : (H.filter (fun A=>A∈L)).card ≤ C.card*C.card-C.card :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.offDiag_card C).le)
    exact hh.trans (Nat.add_le_add_left (by rw [Nat.mul_comm 48];exact Nat.mul_le_mul_right 48 hcap) _)
  dsimp only [H] at hcost
  omega

#print axioms twelve_shared_total_v51
end Frankl78
