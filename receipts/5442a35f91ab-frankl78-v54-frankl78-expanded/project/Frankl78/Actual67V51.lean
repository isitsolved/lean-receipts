import Frankl78.MainV50
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 4000000
theorem root_quad_exact_cut_v51 (R : Root F)
    (B : Family α) (hb : B ⊆ F.erase ∅) (h9 : ∀ A∈B, 9≤A.card) :
    let G := (F.erase ∅) \ B
    let b := (G.filter (fun A => A.card=4)).card
    let E := ∑ A∈G, (A.card-4)
    let N := (G.filter (fun A => 5 ≤ A.card)).card
    3*b^2 ≤ 140*E + 3*b ∧
    b^2 ≤ 140*N + b := by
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
  have hG : 3*(∑ A∈G,(f A).card) ≤ 140*(∑ A∈G, (A.card-4)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro A _
    have h : (f A).card ≤ quadCapV49 A.card := quad_block_bound_v49 G A
    unfold quadCapV49 at h
    split_ifs at h <;> omega
  have hN : (∑ A∈G,(f A).card) ≤ 140*(G.filter (fun A => 5 ≤ A.card)).card := by
    have hs : (∑ A∈G,(f A).card) ≤ ∑ A∈G, (if 5 ≤ A.card then 140 else 0) := by
      apply Finset.sum_le_sum
      intro A _
      have h : (f A).card ≤ quadCapV49 A.card := quad_block_bound_v49 G A
      unfold quadCapV49 at h
      split_ifs at h ⊢ <;> omega
    rw [←Finset.sum_filter] at hs
    simpa [Nat.mul_comm] using hs
  have hp := quad_pair_count_v49 G
  change 3*(quadRowsV49 G).card^2 ≤ 140*(∑ A∈G, (A.card-4)) + 3*(quadRowsV49 G).card ∧
    (quadRowsV49 G).card^2 ≤ 140*(G.filter (fun A => 5 ≤ A.card)).card + (quadRowsV49 G).card
  omega

theorem actual_charge_row_67_v51 (R : Root F) (hn : (activeGround F).card=11)
    (hk : R.k=33) (hspan : R.k ≤ R.h+8) {T : Finset α} (hT : T∈F) (ht : T.card=3) :
    22 ≤ ∑ A∈actualResidualV25 F, actualChargeV50 F T A := by
  have hall := actual_fibre_bound_v50 R hspan hT ht
  dsimp only at hall
  have hc := actual_residual_card_v25 R
  have hf := R.size
  have hs : (∑ x∈T, freq (actualResidualV25 F) x) ≤ ∑ _x∈T,(22:ℕ) := by
    apply Finset.sum_le_sum
    intro x hx
    have := root_residual_column_cap_v25 R hspan (crown_member_ground hT hx)
    omega
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,ht] at hs
  omega

theorem actual_double_count_67_v51 (R : Root F) (hn : (activeGround F).card=11)
    (hk : R.k=33) (hspan : R.k ≤ R.h+8) :
    let G := (F.erase ∅) \ actualCrownV23 F
    let a := (crownTriplesV22 G).card
    44*a ≤ max 16 (a+6) * (∑ A∈G, (A.card-5)) := by
  let G := (F.erase ∅) \ actualCrownV23 F
  let C := crownTriplesV22 G
  have hg : actualResidualV25 F ⊆ F := Finset.sdiff_subset
  have hs : C ⊆ crownTriplesV22 F := by
    intro T ht
    obtain ⟨hm,h3⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hm).1).2,h3⟩
  have hh := actual_charge_sum_v50 R hn hspan hs hg (m:=22)
    (fun T ht=>actual_charge_row_67_v51 R hn hk hspan (Finset.mem_filter.mp (hs ht)).1
      (Finset.mem_filter.mp (hs ht)).2)
  have heg : G=(actualResidualV25 F).erase ∅ := by
    ext A
    simp [G,actualResidualV25,and_assoc,and_left_comm,and_comm]
  have he : (∑ A∈actualResidualV25 F,(A.card-5)) = ∑ A∈G,(A.card-5) := by
    rw [heg]
    by_cases h0 : (∅ : Finset α)∈actualResidualV25 F
    · simpa using (Finset.sum_erase_add _ (fun A : Finset α=>A.card-5) h0).symm
    · rw [Finset.erase_eq_of_not_mem h0]
  rw [he] at hh
  change 44*C.card ≤ max 16 (C.card+6)*(∑ A∈G, (A.card-5))
  omega

theorem actual_67_arith_v51 (a b N E : ℕ)
    (hs : a+b+N=54) (he : E≤a+22) (hle : N≤E)
    (hex : b^2+50*N≤70*E+b) (ht : a^2≤a+2*b+10*N) (hq : 3*b^2≤140*E+3*b) (hq' : b^2≤140*N+b)
    (hc : 44*a≤max 16 (a+6)*(E-N)) : False := by
  have hb := integer_tangent_v49 b 38
  have hb2 := integer_tangent_v49 b 34
  have hb3 := integer_tangent_v49 b 36
  have ha := integer_tangent_v49 a 12
  by_cases h : a≤10
  · rw [max_eq_left (by omega)] at hc
    interval_cases a <;> norm_num at ht <;> omega
  rw [max_eq_right (by omega)] at hc
  have h4 : E-N≤27 := by omega
  have := hc.trans (Nat.mul_le_mul_left _ h4)
  omega

theorem root_eleven_67_v51 (R : Root F) (hn : (activeGround F).card=11)
    (hk : R.k=33) : R.h ≤ 24 := by
  by_contra! h
  have hspan : R.k ≤ R.h+8 := by omega
  have h5 : R.h+5 ≤ R.k := by
    by_contra! he
    have := (ordinary_tight_v50 R (by omega)).2 hn
    omega
  have hc := actual_double_count_67_v51 R hn hk hspan
  let B := actualCrownV23 F
  let G := (F.erase ∅) \ B
  have h9 : ∀ A∈B, 9≤A.card := by
    intro A hA
    rcases Finset.mem_insert.mp hA with he|hm
    · rw [he,hn]; omega
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hm
    have hm := (root_missing_rank_v23 R hspan v).2
    have hd := Finset.card_sdiff_add_card_eq_card (missing_subset_ground_v23 hv)
    unfold absenceV23
    omega
  have hb : B ⊆ F.erase ∅ := by
    intro A hA
    refine Finset.mem_erase.mpr ⟨?_,root_actual_crown_subset_v23 R hA⟩
    exact Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by have := h9 A hA; omega))
  have hcard : B.card = 12 := by rw [show B.card=_ from root_actual_crown_card_v23 R,hn]
  obtain ⟨hs,he,hle,ht⟩ := cut_triple_v49 R B hb
  have hz : (∑ A∈B,highFeeV49 A)=0 := by
    apply Finset.sum_eq_zero
    intro A ha
    have := h9 A ha
    unfold highFeeV49
    split <;> omega
  rw [hz,add_zero] at ht
  obtain ⟨hq,hq'⟩ := root_quad_exact_cut_v51 R B hb h9
  have hi := min_loss_v50 R
  have hm := matching_loss_v50 R hspan
  rw [hn,hk] at hi hm
  change 5*11^2 + crownRankSum F ≤ 11*33+5*crownRankSum B at hm
  have hd : (∑ A∈G,(A.card-5)) =
      (∑ A∈G,(A.card-4))-(G.filter (fun A=>5≤A.card)).card := by
    have hh : (∑ A∈G, ((A.card-5) + (if 5≤A.card then 1 else 0))) =
        ∑ A∈G,(A.card-4) := by
      apply Finset.sum_congr rfl
      intro A _
      split <;> omega
    rw [Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id] at hh
    omega
  change 44*(crownTriplesV22 G).card ≤
    max 16 ((crownTriplesV22 G).card+6)*(∑ A∈G,(A.card-5)) at hc
  rw [hd] at hc
  exact actual_67_arith_v51 _ _ _ _ (by omega) (by omega) hle (root_quad_cut_v49 R B hb h9).2 ht hq hq' hc

#print axioms root_eleven_67_v51
end Frankl78
