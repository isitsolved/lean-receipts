import Frankl78.TwelveV50

/-! A sharper four-set charge. Only disjoint or one-point intersections
may contribute. The one-point intersections are encoded by a singleton
and a triple in the complement. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 4000000

def quadExactV50 (T A : Finset α) : ℕ :=
  3*(if 12≤(A∪T).card+1 ∧ (A∩T).card≤1 then 1 else 0) +
  5*(if 12≤(A∪T).card+1 ∧ Disjoint A T then 1 else 0)

theorem quad_exact_column_v50 {C : Family α}
    (hc : ∀ T∈C,T∈F ∧ T.card=4) (A : Finset α) (hA : A∈F)
    (hn : (activeGround F).card=12) :
    3*(∑ T∈C,quadExactV50 T A) ≤ 104*(A.card-5) := by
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
    omega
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
  have h : (∑ T∈C,quadExactV50 T A) ≤ ∑ T∈C,
      (8*(if Disjoint A T then 1 else 0) + 3*(if (A∩T).card=1 then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro T _
    have he : Disjoint A T ↔ (A∩T).card=0 :=
      Finset.disjoint_iff_inter_eq_empty.trans Finset.card_eq_zero.symm
    unfold quadExactV50
    simp only [he]
    split_ifs <;> omega
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,Finset.sum_boole,
    Finset.sum_boole,Nat.cast_id,Nat.cast_id] at h
  have hc4 : D.card≤4 := by omega
  have hc1 : D.card.choose 4 ≤ 1 := by interval_cases D.card <;> decide
  have h32 : A.card*(D.card.choose 3) ≤ 32 := by
    rw [show A.card=12-D.card by omega]
    interval_cases D.card <;> decide
  omega

theorem quad_exact_sum_v50 {C G : Family α}
    (hc : ∀ T∈C,T∈F ∧ T.card=4) (hg : G⊆F) (hn : (activeGround F).card=12)
    (hf : ∀ T∈C,24 ≤ ∑ A∈G,quadExactV50 T A) :
    3*(C.card*24) ≤ 104*(∑ A∈G, (A.card-5)) := by
  have h := Finset.sum_le_sum hf
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.sum_comm] at h
  apply (Nat.mul_le_mul_left 3 h).trans
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum (fun A ha=>quad_exact_column_v50 hc A (hg ha) hn)

theorem quad_exact_row_v50 (R : Root F) (hs : R.k ≤ R.h+4)
    (hn : (activeGround F).card=12) (hk : R.k≤31)
    {T : Finset α} (hT : T∈F) (ht : T.card=4) :
    24 ≤ ∑ A∈ordinaryResidual F, quadExactV50 T A := by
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

theorem sharp_twelve_v50 (k a b N E : ℕ) (hk : k≤31)
    (hs : a+b+N+13=2*k) (he : E+92≤a+4*k) (hle : N≤E)
    (ht : a^2≤a+2*b+10*N)
    (hq : b^2≤47*E+b)
    (hh : 4*(a*(60-k)) ≤ max 11 (a+3)*(E-N))
    (hu : 3*(b*24) ≤ 104*(E-N)) : False := by
  have ha := integer_tangent_v49 a 17
  have hb := integer_tangent_v49 b 38
  have hl := Nat.mul_le_mul_left a (show 29 ≤ 60-k by omega)
  have h0 : a≤19 := by omega
  have h1 : a≤8 := by
    by_contra! h
    rw [max_eq_right (by omega)] at hh
    have hE := Nat.mul_le_mul_left (a+3) (show E-N≤51 by omega)
    omega
  rw [max_eq_left (by omega)] at hh
  have hb0 : b≤43 := by omega
  have hb1 : a≤3 := by omega
  have hb2 : b≤41 := by omega
  have hb3 : a≤2 := by omega
  have hb4 : b≤40 := by omega
  omega

theorem root_twelve_sharp_v50 (R : Root F) (hn : (activeGround F).card=12)
    (hs : R.k≤R.h+4) (hk : R.k≤31) : False := by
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
    let W := G.filter (fun T => T.card=4)
    have hw : ∀ T∈W,T∈F ∧ T.card=4 := by
      intro T hT
      obtain ⟨hm,h4⟩ := Finset.mem_filter.mp hT
      exact ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hm).1).2,h4⟩
    have hu := quad_exact_sum_v50 hw hg hn
      (fun T ht=>quad_exact_row_v50 R hspan hn hk (hw T ht).1 (hw T ht).2)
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
        (∑ A∈G,(A.card-4))-(G.filter (fun A=>5≤A.card)).card by omega] at hh hu

    dsimp only [C,G,B,U,L,W] at hh hI hu
    rw [hn] at hh hc hr hI
    norm_num at hh hr
    exact sharp_twelve_v50 R.k _ _ _ _ hk (by omega) (by omega) hle ht hq hh hu

#print axioms root_twelve_sharp_v50
end Frankl78
