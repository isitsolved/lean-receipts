import Frankl78.SourceTangentV53

/-! A triple must meet enough rows within four ranks of the top.
For two triples the exceptional common complement is paid for by
their extra intersection in the weighted fibre inequality. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2700000

theorem matching_pair_v53 (R : Root F) (hspan : R.k≤R.h+8)
    (hn : 13≤(activeGround F).card) (hk : (activeGround F).card≤R.k)
    {C : Family α} (hs : C⊆crownTriplesV22 F)
    (hshort : ∀ T∈C,(∑ A∈actualResidualV25 F,
      (if A.card+5=(activeGround F).card ∧ A∪T∈actualCrownV23 F then 1 else 0 : ℕ))
      ≤(crownPairsActualV24 F).card) :
    let n := (activeGround F).card
    let m := ((actualResidualV25 F).filter (fun A=>n≤A.card+4)).card
    let S := (crownPairsActualV24 F).card
    (1≤C.card → 5*n+1≤R.k+4*m+4*S) ∧
    (2≤C.card → 10*n+2≤2*R.k+5*m+8*S) := by
  intro n m S
  let G := actualResidualV25 F
  let B := actualCrownV23 F
  let c := cutChargeV51 B
  let f := fun (T A : Finset α)=>if A.card+5=n ∧ A∪T∈B then 1 else 0
  have h7 : ∀ A∈B,7≤A.card := by
    intro A h
    have := crown_row_size_v30 R hspan h
    omega
  have hrow : ∀ T∈C,∀ W∈C,10*n+2+5*(if T=W then 0 else (W∩T).card) ≤
      2*R.k+2*(∑ A∈G,c T A) := by
    intro T ht W hw
    obtain ⟨htF,h3⟩ := Finset.mem_filter.mp (hs ht)
    obtain ⟨hwF,hw3⟩ := Finset.mem_filter.mp (hs hw)
    have h := weighted_fibre_v51 R h7 (fun _ ha _ hd he=>actual_crown_upward_v50 R hspan ha hd he) htF h3
    have hsize : G.card+n=2*R.k := by
      have := actual_residual_card_v25 R
      have := R.size
      unfold G n
      omega
    have hcap : (∑ x∈T,freq G x) ≤ ∑ _x∈T,(R.k-n) := by
      apply Finset.sum_le_sum
      intro x hx
      have := root_residual_column_cap_v25 R hspan (crown_member_ground htF hx)
      unfold G n
      omega
    rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,h3] at hcap
    have hTG : T∈G := Finset.mem_sdiff.mpr ⟨htF,fun h=>by have := h7 T h;omega⟩
    have hWG : W∈G := Finset.mem_sdiff.mpr ⟨hwF,fun h=>by have := h7 W h;omega⟩
    have hwgt : 3+(if T=W then 0 else (W∩T).card) ≤
        ∑ A∈G,(if A.card=3 then (A∩T).card else 0) := by
      rw [← Finset.sum_erase_add _ _ hTG,if_pos h3,Finset.inter_self,h3]
      by_cases he : T=W
      · rw [if_pos he]; omega
      rw [if_neg he,Nat.add_comm]
      apply Nat.add_le_add_right
      have hw' : W∈G.erase T := Finset.mem_erase.mpr ⟨Ne.symm he,hWG⟩
      rw [← Finset.sum_erase_add _ _ hw',if_pos hw3]
      omega
    unfold n G c B actualResidualV25 at *
    omega
  have hcost : ∀ T∈C,∀ A∈G,c T A ≤ 4*(if n≤A.card+4 then 1 else 0)+4*f T A := by
    intro T ht A _
    have h3 := (Finset.mem_filter.mp (hs ht)).2
    have h : A∪T∈B → n≤A.card+5 := by
      intro h
      have := Finset.card_union_le A T
      have := crown_row_size_v30 R hspan h
      unfold n
      omega
    unfold c cutChargeV51 f
    by_cases he : A∪T∈B
    · specialize h he
      simp only [he,if_true,and_true]
      split_ifs <;> omega
    simp [he]
  constructor
  · intro ha
    obtain ⟨T,ht⟩ := Finset.card_pos.mp ha
    have h := hrow T ht T ht
    rw [if_pos rfl] at h
    have hsum := Finset.sum_le_sum (hcost T ht)
    rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_boole,Nat.cast_id,←Finset.mul_sum] at hsum
    have hhit : (∑ A∈G,f T A)≤S := hshort T ht
    unfold m G at *
    omega
  intro ha
  obtain ⟨T,ht,W,hw,hne⟩ := Finset.one_lt_card.mp ha
  obtain ⟨htF,ht3⟩ := Finset.mem_filter.mp (hs ht)
  obtain ⟨hwF,hw3⟩ := Finset.mem_filter.mp (hs hw)
  change T.card=3 at ht3
  change W.card=3 at hw3
  have ht0 := hrow T ht W hw
  have hw0 := hrow W hw T ht
  rw [if_neg hne,Finset.inter_comm] at ht0
  rw [if_neg (Ne.symm hne)] at hw0
  let V := activeGround F \ (T∪W)
  have hu : 4≤(T∪W).card := by
    by_contra! h
    exact hne ((Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega : (T∪W).card≤T.card)).trans
      (Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega : (T∪W).card≤W.card)).symm)
  have hv : V.card+(T∪W).card=n := Finset.card_sdiff_add_card_eq_card
    (Finset.union_subset (crown_member_ground htF) (crown_member_ground hwF))
  have hii := Finset.card_union_add_card_inter T W
  have h : ∀ A∈G,c T A+c W A ≤ 5*(if n≤A.card+4 then 1 else 0)+
      4*f T A+4*f W A+(if A=V then 2*(T∩W).card else 0) := by
    intro A ha
    by_cases hl : n≤A.card+4
    · rw [if_pos hl]
      have h3 : Disjoint A T → Disjoint A W → A=V ∧ (T∩W).card=2 := by
        intro hT hW
        have hsub : A⊆V := by
          intro x hx
          refine Finset.mem_sdiff.mpr ⟨crown_member_ground (Finset.mem_sdiff.mp ha).1 hx,?_⟩
          intro h
          rcases Finset.mem_union.mp h with h|h
          · exact Finset.disjoint_left.mp hT hx h
          exact Finset.disjoint_left.mp hW hx h
        have := Finset.card_le_card hsub
        exact ⟨Finset.eq_of_subset_of_card_le hsub (by omega),by omega⟩
      unfold c cutChargeV51
      by_cases htD : Disjoint A T
      · by_cases hwD : Disjoint A W
        · obtain ⟨hEq,h2⟩ := h3 htD hwD
          rw [if_pos hEq,h2]
          split_ifs <;> omega
        split_ifs <;> omega
      split_ifs <;> omega
    have h1 := hcost T ht A ha
    have h2 := hcost W hw A ha
    rw [if_neg hl] at h1 h2 ⊢
    omega
  have hsum := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ←Finset.mul_sum,Finset.sum_boole,Nat.cast_id,←Finset.mul_sum,←Finset.mul_sum,
    Finset.sum_ite_eq'] at hsum
  have hhit : (∑ A∈G,f T A)≤S := hshort T ht
  have hhit' : (∑ A∈G,f W A)≤S := hshort W hw
  unfold m G at *
  split_ifs at hsum <;> omega

#print axioms matching_pair_v53
end Frankl78
