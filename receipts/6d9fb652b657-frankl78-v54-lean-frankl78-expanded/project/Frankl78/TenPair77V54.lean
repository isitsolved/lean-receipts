import Frankl78.TenTangentsV53
namespace Frankl78.D10V53
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3500000

theorem pair77 (R : Root F) (hn : (activeGround F).card=13)
    {B Z : Family α} {M : Finset α} {l r : ℕ} (hm : M.card≤10) (hs : Z⊆F)
    (hu' : ∀ A∈Z,A⊆M) (hB : ∀ A∈B,11≤A.card) (hr : (B.filter (fun A=>A.card=11)).card≤r)
    (hup : ∀ A∈B,∀ D∈F,A⊆D → D∈B) (hf : ∀ x∈activeGround F,freq (F \ B) x ≤ 25+l)
    (hg : (F \ B).card=63+l) (ha : 2≤(crownTriplesV22 Z).card) :
    let e := ∑ A∈(F \ B) \ Z,(A.card-5)
    ∃ w u : ℕ,56≤10*l+5*w+4*u ∧ u≤2*r ∧ 8*w+3*u≤2*e ∧ (r≤1→4*w+3*u≤e) := by
  intro e
  let n := (activeGround F).card
  let G := F \ B
  let X := G \ Z
  let C := crownTriplesV22 Z
  have hc : C ⊆ crownTriplesV22 F := by
    intro T ht
    obtain ⟨h,h3⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hs h,h3⟩
  let c := cutChargeV51 B
  let f := fun (T A : Finset α)=>if A.card=8 ∧ A∪T∈B then 1 else 0
  have h7 : ∀ A∈B,7≤A.card := fun _ h=>Nat.le_trans (by decide : 7≤11) (hB _ h)
  have hrow : ∀ T∈C,∀ W∈C,56+5*(if T=W then 0 else (W∩T).card) ≤
      10*l+2*(∑ A∈X,c T A) := by
    intro T ht W hw
    obtain ⟨htF,h3⟩ := Finset.mem_filter.mp (hc ht)
    obtain ⟨hwF,hw3⟩ := Finset.mem_filter.mp (hc hw)
    have h := weighted_fibre_v51 R h7 hup htF h3
    have hzero : (∑ A∈X,c T A)=(∑ A∈G,c T A) := by
      unfold X
      rw [Finset.sdiff_eq_filter,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro A hA
      by_cases ha : A∈Z
      · have hnot : A∪T∉B := by
          intro h
          have := hB _ h
          have := Finset.card_le_card (Finset.union_subset (hu' _ ha) (hu' _ (Finset.mem_filter.mp ht).1))
          omega
        simp [ha,c,cutChargeV51,hnot]
      simp [ha]
    have hcap : (∑ x∈T,freq G x) ≤ ∑ _x∈T,(25+l) :=
      Finset.sum_le_sum fun _ hx=>hf _ (crown_member_ground htF hx)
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
    rw [hzero]
    unfold G c at *
    omega
  obtain ⟨T,ht,W,hw,hne⟩ := Finset.one_lt_card.mp ha
  change T∈C at ht
  change W∈C at hw
  obtain ⟨htF,ht3⟩ := Finset.mem_filter.mp (hc ht)
  obtain ⟨hwF,hw3⟩ := Finset.mem_filter.mp (hc hw)
  change T.card=3 at ht3
  change W.card=3 at hw3
  have ht0 := hrow T ht W hw
  have hw0 := hrow W hw T ht
  rw [if_neg hne,Finset.inter_comm] at ht0
  rw [if_neg (Ne.symm hne)] at hw0
  let V := activeGround F \ (T∪W)
  have hu : 4≤(T∪W).card := by
    apply Nat.le_of_not_gt
    intro h
    have hT : T=T∪W := Finset.eq_of_subset_of_card_le Finset.subset_union_left (by rw [ht3];exact Nat.le_of_lt_succ h)
    have hW : W=T∪W := Finset.eq_of_subset_of_card_le Finset.subset_union_right (by rw [hw3];exact Nat.le_of_lt_succ h)
    exact hne (hT.trans hW.symm)
  have hv : V.card+(T∪W).card=n := Finset.card_sdiff_add_card_eq_card
    (Finset.union_subset (crown_member_ground htF) (crown_member_ground hwF))
  have hii := Finset.card_union_add_card_inter T W
  let w := (X.filter (fun A=>13≤A.card+4)).card
  let u := ∑ A∈X,(f T A+f W A)
  have hcost : ∀ D : Finset α,D.card=3 → ∀ A∈X,c D A ≤
      4*(if 13≤A.card+4 then 1 else 0)+4*f D A := by
    intro D hD A _
    have h : A∪D∈B → 8≤A.card := by
      intro h
      have := Finset.card_union_le A D
      have := hB _ h
      omega
    unfold c cutChargeV51 f
    by_cases he : A∪D∈B
    · specialize h he
      simp only [he,if_true,and_true]
      split_ifs <;> omega
    simp [he]
  have h : ∀ A∈X,c T A+c W A ≤ 5*(if 13≤A.card+4 then 1 else 0)+
      4*f T A+4*f W A+(if A=V then 2*(T∩W).card else 0) := by
    intro A ha
    by_cases hl : 13≤A.card+4
    · rw [if_pos hl]
      have h3 : Disjoint A T → Disjoint A W → A=V ∧ (T∩W).card=2 := by
        intro hT hW
        have hsub : A⊆V := by
          intro x hx
          refine Finset.mem_sdiff.mpr ⟨crown_member_ground (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha).1).1 hx,?_⟩
          intro h
          rcases Finset.mem_union.mp h with h|h
          · exact Finset.disjoint_left.mp hT hx h
          exact Finset.disjoint_left.mp hW hx h
        have := Finset.card_le_card hsub
        unfold n at hv
        exact ⟨Finset.eq_of_subset_of_card_le hsub (by omega),by omega⟩
      unfold c cutChargeV51
      by_cases htD : Disjoint A T
      · by_cases hwD : Disjoint A W
        · obtain ⟨hEq,h2⟩ := h3 htD hwD
          rw [if_pos hEq,h2]
          split_ifs <;> omega
        split_ifs <;> omega
      split_ifs <;> omega
    have h1 := hcost T ht3 A ha
    have h2 := hcost W hw3 A ha
    rw [if_neg hl] at h1 h2 ⊢
    omega
  have hsum := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ←Finset.mul_sum,Finset.sum_boole,Nat.cast_id,←Finset.mul_sum,←Finset.mul_sum,
    Finset.sum_ite_eq'] at hsum
  have hs : (∑ A∈X,f T A)+∑ A∈X,f W A=u := (Finset.sum_add_distrib).symm
  have hr' : ∀ D : Finset α, D.card=3 → (∑ A∈X,f D A)≤r := by
    intro D hD
    let L := X.filter (fun A=>A.card=8)
    have h := thirteen_short_branch_v53 hB hr (C:=L) (k:=8)
      (fun _ h=>(Finset.mem_filter.mp h).2) D (by omega)
    unfold f
    rw [Finset.sum_boole,Nat.cast_id]
    apply le_trans _ h
    apply Finset.card_le_card
    intro A ha
    obtain ⟨hm,h8,he⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm,h8⟩,by rw [Finset.union_comm];exact he⟩
  have hhit := hr' T ht3
  have hhit' := hr' W hw3
  have hwEq : w=(∑ A∈X,(if 13≤A.card+4 then 1 else 0 : ℕ)) := by
    unfold w
    rw [Finset.sum_boole,Nat.cast_id]
  refine ⟨w,u,?_,by omega,?_,?_⟩
  · unfold w
    split_ifs at hsum <;> omega
  · unfold u e
    rw [hwEq,
        Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro A _
    unfold f
    split_ifs <;> omega
  intro hr1
  unfold u e
  rw [hwEq,
        Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro A _
  have h8 : A.card=8 → A∪T∈B → A∪W∈B → False := by
    intro h8 h1 h2
    have h3 := Finset.card_union_add_card_inter A T
    have h4 := Finset.card_union_add_card_inter A W
    have := hB _ h1
    have := hB _ h2
    have h5 := Finset.card_le_one.mp (hr.trans hr1) _ (Finset.mem_filter.mpr ⟨h1,by omega⟩)
      _ (Finset.mem_filter.mpr ⟨h2,by omega⟩)
    have htD : Disjoint A T := by rw [Finset.disjoint_iff_inter_eq_empty,←Finset.card_eq_zero];omega
    have hwD : Disjoint A W := by rw [Finset.disjoint_iff_inter_eq_empty,←Finset.card_eq_zero];omega
    apply hne
    ext x
    by_cases hx : x∈A
    · simp [Finset.disjoint_left.mp htD hx,Finset.disjoint_left.mp hwD hx]
    simpa [hx] using (show x∈A∪T ↔ x∈A∪W by rw [h5])
  unfold f
  split_ifs <;> first | omega | (exfalso; exact h8 (by omega) (by tauto) (by tauto))
#print axioms pair77
end Frankl78.D10V53
