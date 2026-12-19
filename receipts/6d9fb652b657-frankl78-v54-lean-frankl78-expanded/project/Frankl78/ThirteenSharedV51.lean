import Frankl78.ThirteenAllV51

/-! There are at most S eight-sets which leave the residual by joining a
fixed triple, where S counts the missing pairs. Every nine-set disjoint from
two triples must equal the complement of their union. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3000000

def shortTripleCostV51 (a : ℕ) := if a=1 then 4 else 16
noncomputable def shortTripleHitV51 (F : Family α) (T A : Finset α) : ℕ :=
  if A.card=8 ∧ A∪T∈actualCrownV23 F then 1 else 0

theorem thirteen_shared_column_v51 (R : Root F) (hn : (activeGround F).card=13)
    (hspan : R.k≤R.h+8) {C : Family α} (hs : C⊆crownTriplesV22 F)
    (A : Finset α) (hA : A∈F) :
    let L := C.offDiag.image (fun p=>activeGround F \ (p.1∪p.2))
    4*(∑ T∈C,cutChargeV51 (actualCrownV23 F) T A) ≤
      (C.card+3)*(A.card-5) + (if A∈L then 12 else 0) +
      shortTripleCostV51 C.card*(∑ T∈C,shortTripleHitV51 F T A) := by
  let L := C.offDiag.image (fun p=>activeGround F \ (p.1∪p.2))
  let B := actualCrownV23 F
  by_cases hsmall : A.card≤7
  · have he : (∑ T∈C,cutChargeV51 B T A)=0 := by
      apply Finset.sum_eq_zero
      intro T ht
      have h3 := (Finset.mem_filter.mp (hs ht)).2
      have hu := Finset.card_union_le A T
      have hnot : A∪T∉B := fun h=>by have := crown_row_size_v30 R hspan h; omega
      simp [cutChargeV51,hnot]
    rw [show (∑ T∈C,cutChargeV51 (actualCrownV23 F) T A)=0 from he,mul_zero]
    exact Nat.zero_le _
  by_cases h8 : A.card=8
  · have h : (∑ T∈C,cutChargeV51 (actualCrownV23 F) T A) ≤
        ∑ T∈C,4*shortTripleHitV51 F T A := by
      apply Finset.sum_le_sum
      intro T _
      unfold cutChargeV51 shortTripleHitV51
      simp only [h8,true_and]
      split_ifs <;> omega
    rw [←Finset.mul_sum] at h
    have hh : (∑ T∈C,shortTripleHitV51 F T A) ≤ C.card := by
      unfold shortTripleHitV51
      rw [Finset.sum_boole,Nat.cast_id]
      exact Finset.card_filter_le _ _
    unfold shortTripleCostV51
    rw [show A.card-5=3 by omega]
    split_ifs <;> omega
  obtain ⟨h2,h1⟩ := disjoint_triple_count_v50 R hs A hA (by omega)
  have hL : 1<(C.filter (fun T=>Disjoint A T)).card → A∈L := by
    intro hgt
    have h9 : A.card=9 := by
      by_contra hne
      have := h1 (by omega)
      omega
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
  have h : (∑ T∈C,cutChargeV51 B T A) ≤ ∑ T∈C, (1+3*(if Disjoint A T then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro T _
    unfold cutChargeV51
    split_ifs <;> omega
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_boole,Nat.cast_id,
      Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at h
  apply le_trans _ (Nat.le_add_right _ _)
  change 4*(∑ T∈C,cutChargeV51 B T A) ≤ _ + (if A∈L then 12 else 0)
  have hh := Nat.mul_le_mul_left (C.card+3) (show 4≤A.card-5 by omega)
  by_cases hmem : A∈L
  · rw [if_pos hmem];omega
  have := mt hL hmem
  rw [if_neg hmem]
  omega

theorem thirteen_short_hits_v51 (R : Root F) (hn : (activeGround F).card=13)
    (hspan : R.k≤R.h+8) {T : Finset α} (ht : T.card=3) :
    (∑ A∈actualResidualV25 F,shortTripleHitV51 F T A) ≤ (crownPairsActualV24 F).card := by
  let H := actualResidualV25 F
  let K := H.filter (fun A=>A.card=8)
  have hk : ∀ A∈K,A∈F ∧ A.card=8 := by
    intro A ha
    obtain ⟨hm,h8⟩ := Finset.mem_filter.mp ha
    exact ⟨(Finset.mem_sdiff.mp hm).1,h8⟩
  have hp := thirteen_pair_limit_v51 hn hk T
  rw [ht] at hp
  change _ ≤ (crownPairsActualV24 F).card*1 at hp
  rw [mul_one] at hp
  unfold shortTripleHitV51
  rw [Finset.sum_boole,Nat.cast_id]
  apply le_trans _ hp
  apply Finset.card_le_card
  intro A ha
  obtain ⟨hm,h8,he⟩ := Finset.mem_filter.mp ha
  have hh := crown_row_size_v30 R hspan he
  have hu := Finset.card_union_le A T
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm,h8⟩,by rw [Finset.union_comm];exact he,
    by rw [Finset.union_comm];omega⟩

#print axioms thirteen_shared_column_v51
#print axioms thirteen_short_hits_v51

theorem thirteen_shared_total_v51 (R : Root F) (hn : (activeGround F).card=13)
    (hspan : R.k≤R.h+8) {C : Family α} (hs : C⊆crownTriplesV22 F) :
    4*((132-2*R.k)*C.card) ≤
      2*((C.card+3)*(∑ A∈actualResidualV25 F,(A.card-5))+
      12*(C.card*C.card-C.card)+shortTripleCostV51 C.card*(C.card*(crownPairsActualV24 F).card)) := by
  let H := actualResidualV25 F
  let L := C.offDiag.image (fun p=>activeGround F \ (p.1∪p.2))
  have h7 : ∀ A∈actualCrownV23 F,7≤A.card := by
    intro A ha
    have := crown_row_size_v30 R hspan ha
    omega
  have hf : ∀ x∈activeGround F, freq H x ≤ R.k-13 := by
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
  have hl : ((132-2*R.k)+(18*(R.k-13)+13))*C.card ≤ (8*H.card+15)*C.card :=
    Nat.mul_le_mul_right _ (by unfold H; omega)
  rw [Nat.add_mul,Nat.add_mul (8*_)] at hl
  let Q := ∑ A∈H,∑ T∈C,cutChargeV51 (actualCrownV23 F) T A
  have hlo : (132-2*R.k)*C.card≤2*Q := by
    dsimp only [Q,H,actualResidualV25] at hl ⊢
    omega
  have hhit : (∑ A∈H,∑ T∈C,shortTripleHitV51 F T A) ≤ C.card*(crownPairsActualV24 F).card := by
    rw [Finset.sum_comm]
    have hh := Finset.sum_le_sum (s:=C) (fun T ht=> thirteen_short_hits_v51 R hn hspan
      (Finset.mem_filter.mp (hs ht)).2)
    rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hh
    exact hh
  have hcost : 4*Q ≤ (C.card+3)*(∑ A∈H,(A.card-5))+
      12*(C.card*C.card-C.card)+shortTripleCostV51 C.card*(C.card*(crownPairsActualV24 F).card) := by
    have hh := Finset.sum_le_sum (s:=H) (fun A ha=> thirteen_shared_column_v51
      R hn hspan hs A (Finset.mem_sdiff.mp ha).1)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,
      ←Finset.mul_sum,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hh
    have hsub : H.filter (fun A=>A∈L) ⊆ L := fun _ h=>(Finset.mem_filter.mp h).2
    have hcap : (H.filter (fun A=>A∈L)).card ≤ C.card*C.card-C.card :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.offDiag_card C).le)
    exact hh.trans (Nat.add_le_add
      (Nat.add_le_add_left (by rw [Nat.mul_comm 12];exact Nat.mul_le_mul_right 12 hcap) _)
      (Nat.mul_le_mul_left _ hhit))
  dsimp only [H] at hcost
  omega

#print axioms thirteen_shared_total_v51
end Frankl78
