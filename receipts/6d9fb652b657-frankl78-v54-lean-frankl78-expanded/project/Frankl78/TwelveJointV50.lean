import Frankl78.TwelveSharpV50

/-! Combine ordered pairs and exceptional fibres on the same physical row.
Rows of size seven support at most 140 ordered pairs and 40 charge units.
Rows of size eight support at most 70 ordered pairs and 104 units. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 4000000

theorem quad_joint_column_v50 {C : Family α}
    (hc : ∀ T∈C,T∈F ∧ T.card=4) (A : Finset α) (hA : A∈F)
    (hn : (activeGround F).card=12) :
    quadCapV49 A.card + 3*(∑ T∈C,quadExactV50 T A) + 101*(if 5≤A.card then 1 else 0)
      ≤ 121*(A.card-4) := by
  let D := activeGround F \ A
  have hd : D.card + A.card = 12 :=
    (Finset.card_sdiff_add_card_eq_card (crown_member_ground hA)).trans hn
  have hsub : C.filter (fun T=>Disjoint A T) ⊆ D.powersetCard 4 := by
    intro T ht
    obtain ⟨hm,hdis⟩ := Finset.mem_filter.mp ht
    obtain ⟨hf,h4⟩ := hc T hm
    exact Finset.mem_powersetCard.mpr ⟨fun _ h => Finset.mem_sdiff.mpr
      ⟨crown_member_ground hf h,fun ha=>Finset.disjoint_left.mp hdis ha h⟩,h4⟩
  have hcap := Finset.card_le_card hsub
  rw [Finset.card_powersetCard] at hcap
  by_cases hsmall : A.card<7
  · have he : (∑ T∈C,quadExactV50 T A) = 0 := by
      apply Finset.sum_eq_zero
      intro T ht
      have h4 := (hc T ht).2
      have := Finset.card_union_le A T
      have h : ¬12≤(A∪T).card+1 := by omega
      simp [quadExactV50,h]
    unfold quadCapV49
    split_ifs <;> omega
  by_cases hh : A.card=7
  · have h : (∑ T∈C,quadExactV50 T A) ≤ ∑ T∈C, 8*(if Disjoint A T then 1 else 0) := by
      apply Finset.sum_le_sum
      intro T ht
      have h4 := (hc T ht).2
      have hu := Finset.card_union_add_card_inter A T
      have he : 12≤(A∪T).card+1 → Disjoint A T := by
        intro h
        rw [Finset.disjoint_iff_inter_eq_empty,←Finset.card_eq_zero]
        omega
      unfold quadExactV50
      by_cases e : 12 ≤ (A∪T).card+1
      · rw [if_pos (he e)]; split_ifs <;> omega
      · simp [e]
    rw [← Finset.mul_sum,Finset.sum_boole,Nat.cast_id] at h
    rw [show D.card=5 by omega] at hcap
    change (C.filter (fun T => Disjoint A T)).card ≤ 5 at hcap
    unfold quadCapV49
    split_ifs <;> omega
  have he := quad_exact_column_v50 hc A hA hn
  unfold quadCapV49
  split_ifs <;> omega

theorem quad_joint_row_v50 (R : Root F) (hs : R.k ≤ R.h+4)
    (hn : (activeGround F).card=12) (hk : R.k≤32)
    {T : Finset α} (hT : T∈F) (ht : T.card=4) :
    20 ≤ ∑ A∈ordinaryResidual F, quadExactV50 T A := by
  let G := ordinaryResidual F
  have hc := ordinary_residual_count R hs
  have hf := R.size
  have hi := quad_high_exact_v50 R (by omega) hT ht
  rw [hn] at hi
  unfold quadExactV50
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,Finset.sum_boole,
       Finset.sum_boole,Nat.cast_id,Nat.cast_id]
  have hh : (∑ x∈T,(freq G x+(activeGround F).card)) ≤ ∑ _x∈T,R.k := by
    apply Finset.sum_le_sum
    intro x hx
    exact (ordinary_residual_freq R hs (crown_member_ground hT hx)).le.trans (root_cap R x)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,
      nsmul_eq_mul,Nat.cast_id,ht] at hh
  dsimp only [G] at hh ⊢
  dsimp only at hi
  omega


theorem quad_joint_cut_v50 (R : Root F) (hn : (activeGround F).card=12)
    (hs : R.k≤R.h+4) (hk : R.k≤32)
    (hb : ordinaryCrown (activeGround F) ⊆ F.erase ∅)
    (h9 : ∀ A∈ordinaryCrown (activeGround F), 9≤A.card) :
    let B := ordinaryCrown (activeGround F)
    let G := (F.erase ∅) \ B
    let b := (G.filter (fun A => A.card=4)).card
    let E := ∑ A∈G, (A.card-4)
    let N := (G.filter (fun A => 5 ≤ A.card)).card
    b^2 + 59*b + 101*N ≤ 121*E := by
  let B := ordinaryCrown (activeGround F)
  let S := F.erase (∅ : Finset α)
  let G := S \ B
  let f := quadBlockV49 G
  have sub : G ⊆ F := Finset.Subset.trans Finset.sdiff_subset (Finset.erase_subset _ _)
  have hd : ∀ A∈S,∀ D∈S,A≠D→Disjoint (f A) (f D) := by
    intro A hA D hD hn
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact hn ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2)
  have hpair : S.biUnion f=quadPairsV49 G := by
    ext p
    constructor
    · intro hp
      obtain ⟨A,hA,hp⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.mem_filter.mp hp).1
    · intro hp
      have hpp := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      obtain ⟨ha,h4⟩ := Finset.mem_filter.mp hpp.1
      obtain ⟨hd,_⟩ := Finset.mem_filter.mp hpp.2
      have hR := R.minimal.1.1 p.1 (sub ha) p.2 (sub hd)
      have hU : p.1 ∪ p.2 ∈ S := by
        have hlo := Finset.card_le_card (show p.1 ⊆ p.1 ∪ p.2 from Finset.subset_union_left)
        apply Finset.mem_erase.mpr
        refine ⟨?_,hR⟩
        intro he
        rw [he,Finset.card_empty] at hlo
        omega
      exact Finset.mem_biUnion.mpr ⟨p.1∪p.2,hU,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
  have hblocks := crown_disjoint_blocks_v22 S f hd
  rw [hpair] at hblocks
  have hsplit : (∑ A∈G,(f A).card) + (∑ A∈B,(f A).card) = (quadPairsV49 G).card :=
    (Finset.sum_sdiff hb).trans hblocks.symm
  have hB : (∑ A∈B,(f A).card) = 0 := by
    apply Finset.sum_eq_zero
    intro A hA
    have hlo := h9 A hA
    have h : (f A).card ≤ quadCapV49 A.card := quad_block_bound_v49 G A
    unfold quadCapV49 at h
    split_ifs at h <;> omega

  let C := quadRowsV49 G
  have hc : ∀ T∈C,T∈F ∧ T.card=4 := by
    intro T ht
    obtain ⟨h,h4⟩ := Finset.mem_filter.mp ht
    exact ⟨sub h,h4⟩
  have hrow : ∀ T∈C,20 ≤ ∑ A∈G,quadExactV50 T A := by
    intro T ht
    obtain ⟨hT,h4⟩ := hc T ht
    have he := quad_joint_row_v50 R hs hn hk hT h4
    have heg : G=(ordinaryResidual F).erase ∅ := by
      ext A; simp [G,S,B,ordinaryResidual,and_assoc,and_comm,and_left_comm]
    rw [heg]
    by_cases h0 : (∅ : Finset α)∈ordinaryResidual F
    · have hz : quadExactV50 T ∅=0 := by simp [quadExactV50,h4]
      have hsum := Finset.sum_erase_add _ (fun A=>quadExactV50 T A) h0
      simp only [hz,add_zero] at hsum
      rw [hsum]
      exact he
    · rw [Finset.erase_eq_of_not_mem h0]
      exact he
  have hr := Finset.sum_le_sum hrow
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.sum_comm] at hr
  have hsum : (∑ A∈G, ((f A).card + 3*(∑ T∈C,quadExactV50 T A) +
      101*(if 5≤A.card then 1 else 0))) ≤ ∑ A∈G,121*(A.card-4) := by
    apply Finset.sum_le_sum
    intro A ha
    have h : (f A).card ≤ quadCapV49 A.card := quad_block_bound_v49 G A
    have hu := quad_joint_column_v50 hc A (sub ha) hn
    omega
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,
      ←Finset.mul_sum,Finset.sum_boole,Nat.cast_id] at hsum
  have hp := quad_pair_count_v49 G
  unfold C at hsum hr
  change (quadRowsV49 G).card^2 + 59*(quadRowsV49 G).card +
    101*(G.filter (fun T=>5≤T.card)).card ≤ 121*(∑ A∈G,(A.card-4))
  omega

theorem joint_twelve_v50 (k a b N E : ℕ) (hk : k≤32)
    (hs : a+b+N+13=2*k) (he : E+92≤a+4*k) (hle : N≤E)
    (ht : a^2≤a+2*b+10*N)
    (hq : b^2≤47*E+b)
    (hh : 4*(a*(60-k)) ≤ max 11 (a+3)*(E-N))
    (hu : b^2 + 59*b + 101*N ≤ 121*E) : False := by
  have ha := integer_tangent_v49 a 17
  have hb := integer_tangent_v49 b 38
  have hl := Nat.mul_le_mul_left a (show 28 ≤ 60-k by omega)
  have h0 : a≤19 := by omega
  have h1 : a≤8 := by
    by_contra! h
    rw [max_eq_right (by omega)] at hh
    have hE := Nat.mul_le_mul_left (a+3) (show E-N≤55 by omega)
    omega
  rw [max_eq_left (by omega)] at hh
  have h21 := integer_tangent_v49 b 21
  have h31 := integer_tangent_v49 b 31
  have h39 := integer_tangent_v49 b 39
  have h2 : 2≤a := by omega
  by_cases hx : a=2 <;> omega

theorem root_twelve_joint_v50 (R : Root F) (hn : (activeGround F).card=12)
    (hs : R.k≤R.h+4) (hk : R.k≤32) : False := by
    have hspan := hs
    clear hs
    let U := activeGround F
    let B := ordinaryCrown U
    let G := (F.erase ∅) \ B
    let C := crownTriplesV22 G
    let L := max 11 (C.card+3)
    have h10 : 10 ≤ U.card := by unfold U; omega
    have hg : ordinaryResidual F ⊆ F := Finset.sdiff_subset
    have hs : C ⊆ crownTriplesV22 F := by
      intro T ht
      obtain ⟨hm,h3⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hm).1).2,h3⟩

    have hl : C.card+3 ≤ L := le_max_right _ _
    have hp : (U.card-8)*8 ≤ L*(U.card-9) := by
      have h12 : U.card=12 := hn
      unfold L
      rw [h12]
      norm_num
      omega
    have hh := charge_sum_v50 R hs hg (n:=U.card) rfl h10 hl hp
      (fun _ ht=>charge_row_v50 R hspan (Finset.mem_filter.mp (hs ht)).1 (Finset.mem_filter.mp (hs ht)).2)
    have hdiff : (∑ A∈ordinaryResidual F,(A.card-5)) + (G.filter (fun A=>5≤A.card)).card =
        ∑ A∈G,(A.card-4) := by
      have heg : G=(ordinaryResidual F).erase ∅ := by
        ext A; simp [G,B,U,ordinaryResidual,and_assoc,and_comm,and_left_comm]
      have he : (∑ A∈ordinaryResidual F,(A.card-5)) = ∑ A∈G,(A.card-5) := by
        rw [heg]
        by_cases h0 : (∅ : Finset α)∈ordinaryResidual F
        · simpa using (Finset.sum_erase_add _ (fun A : Finset α=>A.card-5) h0).symm
        · rw [Finset.erase_eq_of_not_mem h0]
      rw [he]
      have ht : (∑ A∈G, ((A.card-5) + (if 5≤A.card then 1 else 0))) =
          ∑ A∈G,(A.card-4) := by
        apply Finset.sum_congr rfl
        intro A _
        split <;> omega
      rwa [Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id] at ht
    obtain ⟨hb,h9,hc,hr⟩ := ordinary_cut_large_v49 R h10 hspan
    have hu := quad_joint_cut_v50 R hn hspan hk hb h9
    obtain ⟨hs',he,hle,ht⟩ := cut_triple_v49 R _ hb
    have hz : (∑ A∈B,highFeeV49 A)=0 := by
      apply Finset.sum_eq_zero
      intro A ha
      have := h9 A ha
      unfold highFeeV49
      split <;> omega
    rw [hz,add_zero] at ht
    obtain ⟨hq,hq'⟩ := root_quad_cut_v49 R _ hb h9
    have hI : crownRankSum F ≤ U.card*R.k := by
      rw [crown_incidence_identity (U:=U) (fun _ ht=>crown_member_ground ht)]
      simpa using (Finset.sum_le_sum (s:=U) (fun x _=>root_cap R x))
    rw [show (∑ A∈ordinaryResidual F,(A.card-5)) =
        (∑ A∈G,(A.card-4))-(G.filter (fun A=>5≤A.card)).card by omega] at hh

    dsimp only [C,G,B,U,L] at hh hI
    rw [hn] at hh hc hr hI
    norm_num at hh hr
    exact joint_twelve_v50 R.k _ _ _ _ hk (by omega) (by omega) hle ht hq hh hu

#print axioms root_twelve_joint_v50
end Frankl78
