import Frankl78.FourteenPairV53
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3200000
theorem fourteen_quad_high_v53 {C : Family α}
    (hc : ∀ T∈C,T∈F ∧ T.card=4) (A : Finset α) (hA : A∈F)
    (hn : (activeGround F).card=14) (h9 : 10≤A.card) :
    (∑ T∈C,quadCutV51 (actualCrownV23 F) T A) ≤ 128 := by
  let D := activeGround F \ A
  have hd : D.card + A.card = 14 :=
    (Finset.card_sdiff_add_card_eq_card (crown_member_ground hA)).trans hn
  have hsub : C.filter (fun T=>Disjoint A T) ⊆ D.powersetCard 4 := by
    intro T ht
    obtain ⟨hm,hdis⟩ := Finset.mem_filter.mp ht
    obtain ⟨hf,h4⟩ := hc T hm
    exact Finset.mem_powersetCard.mpr ⟨fun _ h => Finset.mem_sdiff.mpr
      ⟨crown_member_ground hf h,fun ha=>Finset.disjoint_left.mp hdis ha h⟩,h4⟩
  have hcap := Finset.card_le_card hsub
  rw [Finset.card_powersetCard] at hcap
  have hi : (C.filter (fun T=>(A∩T).card=1)).card ≤ A.card*(D.card.choose 3) := by
    let g : Finset α → Finset α × Finset α := fun T => (T∩A,T\A)
    rw [←Finset.card_powersetCard,←Nat.choose_one_right A.card,←Finset.card_powersetCard,
      ←Finset.card_product]
    apply Finset.card_le_card_of_injOn g
    · intro T ht
      obtain ⟨hm,h1⟩ := Finset.mem_filter.mp ht
      obtain ⟨hf,h4⟩ := hc T hm
      have h1' : (T∩A).card=1 := by rw [Finset.inter_comm,h1]
      have hsub : T\A⊆D := by
        intro x hx
        obtain ⟨hx,hxA⟩ := Finset.mem_sdiff.mp hx
        exact Finset.mem_sdiff.mpr ⟨crown_member_ground hf hx,hxA⟩
      have hsize := Finset.card_sdiff_add_card_inter T A
      exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right,h1'⟩,
        Finset.mem_powersetCard.mpr ⟨hsub,by change (T\A).card=3; omega⟩⟩
    · intro X hx Y hy he
      have h1 : X∩A=Y∩A := congrArg Prod.fst he
      have h2 : X\A=Y\A := congrArg Prod.snd he
      calc
        X = X\A ∪ X∩A := (Finset.sdiff_union_inter _ _).symm
        _ = Y\A ∪ Y∩A := by rw [h1,h2]
        _ = Y := Finset.sdiff_union_inter _ _
  have h : (∑ T∈C,quadCutV51 (actualCrownV23 F) T A) ≤ ∑ T∈C,
      (8*(if Disjoint A T then 1 else 0) + 3*(if (A∩T).card=1 then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro T _
    have he : Disjoint A T ↔ (A∩T).card=0 :=
      Finset.disjoint_iff_inter_eq_empty.trans Finset.card_eq_zero.symm
    unfold quadCutV51
    simp only [he]
    split_ifs <;> omega
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,Finset.sum_boole,
    Finset.sum_boole,Nat.cast_id,Nat.cast_id] at h
  have hc4 : D.card≤4 := by omega
  have hc1 : D.card.choose 4 ≤ 1 := by interval_cases D.card <;> decide
  have h40 : A.card*(D.card.choose 3) ≤ 40 := by
    rw [show A.card=14-D.card by omega]
    interval_cases D.card <;> decide
  omega

theorem fourteen_quad_column_v53 (R : Root F) (hn : (activeGround F).card=14)
    (hspan : R.k ≤ R.h+8) {C : Family α}
    (hs : ∀ T∈C,T∈F ∧ T.card=4) (A : Finset α) (hA : A∈F) :
    (∑ T∈C,quadCutV51 (actualCrownV23 F) T A) ≤ 26*(A.card-5) := by
  let B := actualCrownV23 F
  have h11 : ∀ T, A∪T∈B → 12≤(A∪T).card := by
    intro T h
    have := crown_row_size_v30 R hspan h
    omega
  by_cases hl : A.card≤7
  · have he : (∑ T∈C,quadCutV51 B T A)=0 := by
      apply Finset.sum_eq_zero
      intro T ht
      have h4 := (hs T ht).2
      have hu := Finset.card_union_le A T
      have hnot : A ∪ T ∉ B := fun h=>by have := h11 T h; omega
      simp [quadCutV51,hnot]
    exact he.le.trans (Nat.zero_le _)
  have hp := fourteen_pair_count_v53 R hn hspan hs A hA
  by_cases h7 : A.card=8
  · rw [h7] at hp
    change (C.filter (fun T=>A∪T∈B ∧ (A∪T).card=12)).card ≤ min 3 (crownPairsActualV24 F).card * 1 at hp
    have h : (∑ T∈C, quadCutV51 B T A) ≤
        ∑ T∈C, (if A∪T∈B ∧ (A∪T).card=12 then 8 else 0 : ℕ) := by
      apply Finset.sum_le_sum
      intro T ht
      have h4 := (hs T ht).2
      have hu := Finset.card_union_le A T
      by_cases hm : A∪T∈B
      · have := h11 T hm
        simp only [quadCutV51,hm,show (A∪T).card=12 by omega, true_and, if_true]
        split_ifs <;> omega
      · simp [quadCutV51,hm]
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
    change (∑ T∈C,quadCutV51 B T A) ≤ _
    omega
  by_cases h8 : A.card=9
  · rw [h8] at hp
    change (C.filter (fun T=>A∪T∈B ∧ (A∪T).card=12)).card ≤ min 2 (crownPairsActualV24 F).card * 9 at hp
    let D := activeGround F \ A
    have hd : D.card + A.card = 14 :=
      (Finset.card_sdiff_add_card_eq_card (crown_member_ground hA)).trans hn
    have hsub : C.filter (fun T=>Disjoint A T) ⊆ D.powersetCard 4 := by
      intro T ht
      obtain ⟨hm,hdis⟩ := Finset.mem_filter.mp ht
      obtain ⟨hf,h4⟩ := hs T hm
      exact Finset.mem_powersetCard.mpr ⟨fun _ h => Finset.mem_sdiff.mpr
        ⟨crown_member_ground hf h,fun ha=>Finset.disjoint_left.mp hdis ha h⟩,h4⟩
    have hcap := Finset.card_le_card hsub
    rw [Finset.card_powersetCard,show D.card=5 by omega] at hcap
    change _ ≤ 5 at hcap
    have h : (∑ T∈C, quadCutV51 B T A) ≤ ∑ T∈C,
        (8*(if Disjoint A T then 1 else 0) +
         3*(if A∪T∈B ∧ (A∪T).card=12 then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro T ht
      have h4 := (hs T ht).2
      have hu := Finset.card_union_add_card_inter A T
      have he : Disjoint A T ↔ (A∩T).card=0 :=
        Finset.disjoint_iff_inter_eq_empty.trans Finset.card_eq_zero.symm
      by_cases hm : A∪T∈B
      · simp only [quadCutV51,hm,true_and,he]
        split_ifs <;> omega
      · simp [quadCutV51,hm]
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,Finset.sum_boole,
      Finset.sum_boole,Nat.cast_id,Nat.cast_id] at h
    change (∑ T∈C,quadCutV51 B T A) ≤ _
    omega
  have hh := fourteen_quad_high_v53 hs A hA hn (by omega)
  omega

theorem six_quad_fourteen_v53 (R : Root F) (hn : (activeGround F).card=14)
    (hspan : R.k ≤ R.h+8) {C : Family α}
    (hs : ∀ T∈C,T∈F ∧ T.card=4) {M : ℕ} (h20 : 18≤M)
    (hhi : 3*C.card+5≤4*M) (hlo : 40+27*min 2 (crownPairsActualV24 F).card≤3*M)
    (A : Finset α) (hA : A∈F) :
    (∑ T∈C,quadCutV51 (actualCrownV23 F) T A) ≤ M*(A.card-6) := by
  let B := actualCrownV23 F
  have h11 : ∀ T, A∪T∈B → 12≤(A∪T).card := by
    intro T h
    have := crown_row_size_v30 R hspan h
    omega
  by_cases hl : A.card≤7
  · have he : (∑ T∈C,quadCutV51 B T A)=0 := by
      apply Finset.sum_eq_zero
      intro T ht
      have h4 := (hs T ht).2
      have hu := Finset.card_union_le A T
      have hnot : A ∪ T ∉ B := fun h=>by have := h11 T h; omega
      simp [quadCutV51,hnot]
    exact he.le.trans (Nat.zero_le _)
  have hp := fourteen_pair_count_v53 R hn hspan hs A hA
  by_cases h7 : A.card=8
  · rw [h7] at hp
    change (C.filter (fun T=>A∪T∈B ∧ (A∪T).card=12 )).card ≤ min 3 (crownPairsActualV24 F).card*1 at hp
    have h : (∑ T∈C, quadCutV51 B T A) ≤
        ∑ T∈C, (if A∪T∈B ∧ (A∪T).card=12 then 8 else 0 : ℕ) := by
      apply Finset.sum_le_sum
      intro T ht
      have h4 := (hs T ht).2
      have hu := Finset.card_union_le A T
      by_cases hm : A∪T∈B
      · have := h11 T hm
        simp only [quadCutV51,hm,show (A∪T).card=12 by omega, true_and, if_true]
        split_ifs <;> omega
      · simp [quadCutV51,hm]
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
    change (∑ T∈C,quadCutV51 B T A) ≤ _
    rw [h7,show (8:ℕ)-6=2 from rfl]
    omega
  clear hp
  have hp := fourteen_pair_count_v53 R hn hspan hs A hA
  by_cases h8 : A.card=9
  · rw [h8] at hp
    change (C.filter (fun T=>A∪T∈B ∧ (A∪T).card=12)).card ≤ min 2 (crownPairsActualV24 F).card * 9 at hp
    let D := activeGround F \ A
    have hd : D.card + A.card = 14 :=
      (Finset.card_sdiff_add_card_eq_card (crown_member_ground hA)).trans hn
    have hsub : C.filter (fun T=>Disjoint A T) ⊆ D.powersetCard 4 := by
      intro T ht
      obtain ⟨hm,hdis⟩ := Finset.mem_filter.mp ht
      obtain ⟨hf,h4⟩ := hs T hm
      exact Finset.mem_powersetCard.mpr ⟨fun _ h => Finset.mem_sdiff.mpr
        ⟨crown_member_ground hf h,fun ha=>Finset.disjoint_left.mp hdis ha h⟩,h4⟩
    have hcap := Finset.card_le_card hsub
    rw [Finset.card_powersetCard,show D.card=5 by omega] at hcap
    change _ ≤ 5 at hcap
    have h : (∑ T∈C, quadCutV51 B T A) ≤ ∑ T∈C,
        (8*(if Disjoint A T then 1 else 0) +
         3*(if A∪T∈B ∧ (A∪T).card=12 then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro T ht
      have h4 := (hs T ht).2
      have hu := Finset.card_union_add_card_inter A T
      have he : Disjoint A T ↔ (A∩T).card=0 :=
        Finset.disjoint_iff_inter_eq_empty.trans Finset.card_eq_zero.symm
      by_cases hm : A∪T∈B
      · simp only [quadCutV51,hm,true_and,he]
        split_ifs <;> omega
      · simp [quadCutV51,hm]
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,Finset.sum_boole,
      Finset.sum_boole,Nat.cast_id,Nat.cast_id] at h
    change (∑ T∈C,quadCutV51 B T A) ≤ _
    rw [h8,show (9:ℕ)-6=3 from rfl]
    omega
  have hi := sparse_cost_v51 (v:=quadCutV51) (B:=B) (w:=3) (K:=4) hs (fun _ _=>rfl) A hA (by omega)
  change _ ≤ 3*C.card+5 at hi
  exact hi.trans (hhi.trans (by rw [Nat.mul_comm 4];exact Nat.mul_le_mul_left M (by omega)))

theorem fourteen_pent_column_v53 (R : Root F) (hn : (activeGround F).card=14)
    (hspan : R.k ≤ R.h+8) {C : Family α}
    (hs : ∀ T∈C,T∈F ∧ T.card=5) {M : ℕ} (h14 : 81≤M)
    (hhi : 4*C.card+5≤M) (hlo : 81+48*min 3 (crownPairsActualV24 F).card≤M)
    (A : Finset α) (hA : A∈F) :
    3*(∑ T∈C,pentCutV51 (actualCrownV23 F) T A) ≤ M*(A.card-6) := by
  let B := actualCrownV23 F
  have h11 : ∀ T, A∪T∈B → 12≤(A∪T).card := by
    intro T h
    have := crown_row_size_v30 R hspan h
    omega
  by_cases hl : A.card≤6
  · have he : (∑ T∈C,pentCutV51 B T A)=0 := by
      apply Finset.sum_eq_zero
      intro T ht
      have h4 := (hs T ht).2
      have hu := Finset.card_union_le A T
      have hnot : A ∪ T ∉ B := fun h=>by have := h11 T h; omega
      simp [pentCutV51,hnot]
    rw [show (∑ T∈C,pentCutV51 (actualCrownV23 F) T A)=0 from he,mul_zero]
    omega
  have hp := fourteen_pair_count_v53 R hn hspan hs A hA
  by_cases h7 : A.card=7
  · rw [h7] at hp
    change (C.filter (fun T=>A∪T∈B ∧ (A∪T).card=12)).card ≤ min 3 (crownPairsActualV24 F).card * 1 at hp
    have h : (∑ T∈C, pentCutV51 B T A) ≤
        ∑ T∈C, (if A∪T∈B ∧ (A∪T).card=12 then 9 else 0 : ℕ) := by
      apply Finset.sum_le_sum
      intro T ht
      have h4 := (hs T ht).2
      have hu := Finset.card_union_le A T
      by_cases hm : A∪T∈B
      · have := h11 T hm
        simp only [pentCutV51,hm,show (A∪T).card=12 by omega, true_and, if_true]
        split_ifs <;> omega
      · simp [pentCutV51,hm]
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
    change 3*(∑ T∈C,pentCutV51 B T A) ≤ _
    rw [h7,show (7:ℕ)-6=1 from rfl]
    omega
  clear hp
  have hp := fourteen_pair_count_v53 R hn hspan hs A hA
  by_cases h8 : A.card=8
  · rw [h8] at hp
    change (C.filter (fun T=>A∪T∈B ∧ (A∪T).card=12)).card ≤ min 3 (crownPairsActualV24 F).card * 8 at hp
    let D := activeGround F \ A
    have hd : D.card + A.card = 14 :=
      (Finset.card_sdiff_add_card_eq_card (crown_member_ground hA)).trans hn
    have hsub : C.filter (fun T=>Disjoint A T) ⊆ D.powersetCard 5 := by
      intro T ht
      obtain ⟨hm,hdis⟩ := Finset.mem_filter.mp ht
      obtain ⟨hf,h4⟩ := hs T hm
      exact Finset.mem_powersetCard.mpr ⟨fun _ h => Finset.mem_sdiff.mpr
        ⟨crown_member_ground hf h,fun ha=>Finset.disjoint_left.mp hdis ha h⟩,h4⟩
    have hcap := Finset.card_le_card hsub
    rw [Finset.card_powersetCard,show D.card=6 by omega] at hcap
    change _ ≤ 6 at hcap
    have h : (∑ T∈C, pentCutV51 B T A) ≤ ∑ T∈C,
        (9*(if Disjoint A T then 1 else 0) +
         4*(if A∪T∈B ∧ (A∪T).card=12 then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro T ht
      have h4 := (hs T ht).2
      have hu := Finset.card_union_add_card_inter A T
      have he : Disjoint A T ↔ (A∩T).card=0 :=
        Finset.disjoint_iff_inter_eq_empty.trans Finset.card_eq_zero.symm
      by_cases hm : A∪T∈B
      · simp only [pentCutV51,hm,true_and,he]
        split_ifs <;> omega
      · simp [pentCutV51,hm]
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,Finset.sum_boole,
      Finset.sum_boole,Nat.cast_id,Nat.cast_id] at h
    change 3*(∑ T∈C,pentCutV51 B T A) ≤ _
    rw [h8,show (8:ℕ)-6=2 from rfl]
    omega
  have hi := sparse_cost_v51 (v:=pentCutV51) (B:=B) (w:=4) (K:=5) hs (fun _ _=>rfl) A hA (by omega)
  change _ ≤ 4*C.card+5 at hi
  rw [Nat.mul_comm M]
  exact Nat.mul_le_mul (by omega) (hi.trans hhi)


#print axioms fourteen_quad_column_v53
#print axioms six_quad_fourteen_v53
#print axioms fourteen_pent_column_v53

theorem fourteen_mixed_quad_v53 (R : Root F) (hn : (activeGround F).card=14)
    (hspan : R.k≤R.h+8) {C : Family α} (hs : ∀ T∈C,T∈F ∧ T.card=4)
    (K : ℕ) (hk : C.card≤K) (htop : K≤41) :
    let H := actualResidualV25 F
    let Q := ∑ A∈H,∑ T∈C,quadCutV51 (actualCrownV23 F) T A
    let m := (H.filter (fun A=>14≤A.card+4)).card
    Q+(125-3*K)*m≤26*(∑ A∈H,(A.card-5)) := by
  intro H Q m
  let B := actualCrownV23 F
  have h : ∀ A∈H,(∑ T∈C,quadCutV51 B T A)+
      (125-3*K)*(if 14≤A.card+4 then 1 else 0)≤26*(A.card-5) := by
    intro A ha
    have hA := (Finset.mem_sdiff.mp ha).1
    by_cases h9 : 14≤A.card+4
    · rw [if_pos h9,mul_one]
      have hi := sparse_cost_v51 (v:=quadCutV51) (B:=B) (w:=3) (K:=4) hs (fun _ _=>rfl) A hA (by omega)
      change _ ≤ 3*C.card+5 at hi
      omega
    rw [if_neg h9,mul_zero,add_zero]
    exact fourteen_quad_column_v53 R hn hspan hs A hA
  have hh := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_boole,Nat.cast_id,←Finset.mul_sum] at hh
  exact hh
#print axioms fourteen_mixed_quad_v53
end Frankl78
