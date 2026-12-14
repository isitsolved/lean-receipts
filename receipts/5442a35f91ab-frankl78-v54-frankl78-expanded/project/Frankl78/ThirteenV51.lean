import Frankl78.MainV50

/-! A sharper four-set charge. Only disjoint or one-point intersections
may contribute. The one-point intersections are encoded by a singleton
and a triple in the complement. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 4000000

def quadExactV51 (T A : Finset α) : ℕ :=
  3*(if 13≤(A∪T).card+1 ∧ (A∩T).card≤1 then 1 else 0) +
  5*(if 13≤(A∪T).card+1 ∧ Disjoint A T then 1 else 0)

theorem quad_exact_column_v51 {C : Family α}
    (hc : ∀ T∈C,T∈F ∧ T.card=4) (A : Finset α) (hA : A∈F)
    (hn : (activeGround F).card=13) :
    (∑ T∈C,quadExactV51 T A) ≤ 29*(A.card-5) := by
  let D := activeGround F \ A
  have hd : D.card + A.card = 13 :=
    (Finset.card_sdiff_add_card_eq_card (crown_member_ground hA)).trans hn
  have hsub : C.filter (fun T=>Disjoint A T) ⊆ D.powersetCard 4 := by
    intro T ht
    obtain ⟨hm,hdis⟩ := Finset.mem_filter.mp ht
    obtain ⟨hf,h4⟩ := hc T hm
    exact Finset.mem_powersetCard.mpr ⟨fun _ h => Finset.mem_sdiff.mpr
      ⟨crown_member_ground hf h,fun ha=>Finset.disjoint_left.mp hdis ha h⟩,h4⟩
  have hcap := Finset.card_le_card hsub
  rw [Finset.card_powersetCard] at hcap
  by_cases hsmall : A.card<8
  · have he : (∑ T∈C,quadExactV51 T A) = 0 := by
      apply Finset.sum_eq_zero
      intro T ht
      have h4 := (hc T ht).2
      have := Finset.card_union_le A T
      have h : ¬13≤(A∪T).card+1 := by omega
      simp [quadExactV51,h]
    omega
  by_cases hh : A.card=8
  · have h : (∑ T∈C,quadExactV51 T A) ≤ ∑ T∈C, 8*(if Disjoint A T then 1 else 0) := by
      apply Finset.sum_le_sum
      intro T ht
      have h4 := (hc T ht).2
      have hu := Finset.card_union_add_card_inter A T
      have he : 13≤(A∪T).card+1 → Disjoint A T := by
        intro h
        rw [Finset.disjoint_iff_inter_eq_empty,←Finset.card_eq_zero]
        omega
      unfold quadExactV51
      by_cases e : 13 ≤ (A∪T).card+1
      · rw [if_pos (he e)]; split_ifs <;> omega
      · simp [e]
    rw [← Finset.mul_sum,Finset.sum_boole,Nat.cast_id] at h
    rw [show D.card=5 by omega] at hcap
    change (C.filter (fun T => Disjoint A T)).card ≤ 5 at hcap
    omega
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
  have h : (∑ T∈C,quadExactV51 T A) ≤ ∑ T∈C,
      (8*(if Disjoint A T then 1 else 0) + 3*(if (A∩T).card=1 then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro T _
    have he : Disjoint A T ↔ (A∩T).card=0 :=
      Finset.disjoint_iff_inter_eq_empty.trans Finset.card_eq_zero.symm
    unfold quadExactV51
    simp only [he]
    split_ifs <;> omega
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,Finset.sum_boole,
    Finset.sum_boole,Nat.cast_id,Nat.cast_id] at h
  have hc4 : D.card≤4 := by omega
  have hc1 : D.card.choose 4 ≤ 1 := by interval_cases D.card <;> decide
  have h36 : A.card*(D.card.choose 3) ≤ 36 := by
    rw [show A.card=13-D.card by omega]
    interval_cases D.card <;> decide
  omega

theorem quad_exact_sum_v51 {C G : Family α}
    (hc : ∀ T∈C,T∈F ∧ T.card=4) (hg : G⊆F) (hn : (activeGround F).card=13)
    (hf : ∀ T∈C,32 ≤ ∑ A∈G,quadExactV51 T A) :
    (C.card*32) ≤ 29*(∑ A∈G, (A.card-5)) := by
  have h := Finset.sum_le_sum hf
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.sum_comm] at h
  apply h.trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun A ha=>quad_exact_column_v51 hc A (hg ha) hn)

theorem quad_exact_row_v51 (R : Root F) (hs : R.k ≤ R.h+4)
    (hn : (activeGround F).card=13) (hk : R.k≤32)
    {T : Finset α} (hT : T∈F) (ht : T.card=4) :
    32 ≤ ∑ A∈ordinaryResidual F, quadExactV51 T A := by
  let G := ordinaryResidual F
  have hc := ordinary_residual_count R hs
  have hf := R.size
  have hi := quad_high_exact_v50 R (by omega) hT ht
  rw [hn] at hi
  unfold quadExactV51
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

theorem thirteen_arith_v51 (a b N E : ℕ)
    (hs : a+b+N=50) (he : E≤a+47) (hle : N≤E)
    (hh : 5*(a*33) ≤ max 10 (a+3)*(E-N))
    (hu : b*32 ≤ 29*(E-N)) : False := by
  by_cases h : a≤7
  · rw [max_eq_left (by omega)] at hh
    omega
  rw [max_eq_right (by omega)] at hh
  have := hh.trans (Nat.mul_le_mul_left _ (show E-N≤97 by omega))
  omega

theorem root_thirteen_v51 (R : Root F) (hn : (activeGround F).card=13)
    (hs : R.k≤R.h+4) (hk : R.k=32) : False := by
    have hspan := hs
    clear hs
    let U := activeGround F
    let B := ordinaryCrown U
    let G := (F.erase ∅) \ B
    let C := crownTriplesV22 G
    let L := max 10 (C.card+3)
    have h10 : 10 ≤ U.card := by unfold U; omega
    have hg : ordinaryResidual F ⊆ F := Finset.sdiff_subset
    have hs : C ⊆ crownTriplesV22 F := by
      intro T ht
      obtain ⟨hm,h3⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hm).1).2,h3⟩

    have hl : C.card+3 ≤ L := le_max_right _ _
    have hp : (U.card-8)*8 ≤ L*(U.card-9) := by
      have h12 : U.card=13 := hn
      unfold L
      rw [h12]
      norm_num
      omega
    let W := G.filter (fun T => T.card=4)
    have hw : ∀ T∈W,T∈F ∧ T.card=4 := by
      intro T hT
      obtain ⟨hm,h4⟩ := Finset.mem_filter.mp hT
      exact ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hm).1).2,h4⟩
    have hu := quad_exact_sum_v51 hw hg hn
      (fun T ht=>quad_exact_row_v51 R hspan hn hk.le (hw T ht).1 (hw T ht).2)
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
    obtain ⟨hs',he,hle,_⟩ := cut_triple_v49 R _ hb
    have hI : crownRankSum F ≤ U.card*R.k := by
      rw [crown_incidence_identity (U:=U) (fun _ ht=>crown_member_ground ht)]
      simpa using (Finset.sum_le_sum (s:=U) (fun x _=>root_cap R x))
    rw [show (∑ A∈ordinaryResidual F,(A.card-5)) =
        (∑ A∈G,(A.card-4))-(G.filter (fun A=>5≤A.card)).card by omega] at hh hu

    dsimp only [C,G,B,U,L,W] at hh hI hu
    rw [hn] at hh hc hr hI
    norm_num at hh hr
    rw [hk] at hh
    exact thirteen_arith_v51 _ _ _ _ (by omega) (by omega) hle hh hu

#print axioms root_thirteen_v51
end Frankl78
