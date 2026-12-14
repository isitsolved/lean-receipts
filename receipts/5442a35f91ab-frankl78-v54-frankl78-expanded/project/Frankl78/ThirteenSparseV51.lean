import Frankl78.ThirteenMatchingV51
import Frankl78.MainV50

/-! On thirteen points a union of size eleven in the actual crown omits a matching
edge. The omitted edge and the intersection with the fixed row determine the
other set. This simultaneously counts the exceptional triples and quads. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 1500000

theorem thirteen_pair_limit_v51 (hn : (activeGround F).card=13)
    {C : Family α} {r : ℕ}
    (hs : ∀ T∈C,T∈F ∧ T.card=r) (A : Finset α) :
    (C.filter (fun T=>A∪T∈actualCrownV23 F ∧ (A∪T).card=11)).card ≤
      (crownPairsActualV24 F).card * A.card.choose (A.card+r-11) := by
  let U := activeGround F
  let D := U \ A
  let K := (crownPairsActualV24 F).filter (fun B => B ⊆ D)
  have hk : K.card ≤ (crownPairsActualV24 F).card := Finset.card_filter_le _ _
  apply le_trans _ (Nat.mul_le_mul_right _ hk)
  rw [←Finset.card_powersetCard,←Finset.card_product]
  let g : Finset α → Finset α × Finset α := fun T => (U \ (A∪T),T∩A)
  apply Finset.card_le_card_of_injOn g
  · intro T ht
    obtain ⟨htC,hmem,h11⟩ := Finset.mem_filter.mp ht
    have hr := (hs T htC).2
    apply Finset.mem_product.mpr
    constructor
    · change U \ (A ∪ T) ∈ K
      rcases Finset.mem_insert.mp hmem with eq|hi
      · rw [eq] at h11
        omega
      obtain ⟨v,hv,hvAT⟩ := Finset.mem_image.mp hi
      let B := missingV23 F v
      have hb : B ⊆ U := missing_subset_ground_v23 hv
      have hEq : U \ B = A ∪ T := hvAT
      have hh := Finset.card_sdiff_add_card_eq_card hb
      rw [hEq, show U.card=13 from hn] at hh
      have h2 : B.card=2 := by omega
      have he : U \ (A∪T) = B := by
        rw [←hEq]
        ext x
        have : x∈B → x∈U := fun h => hb h
        simp only [Finset.mem_sdiff]
        tauto
      have hBD : B ⊆ D := by
        rw [←he]
        exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.subset_union_left
      rw [he]
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨v,Finset.mem_filter.mpr ⟨hv,h2⟩,rfl⟩,hBD⟩
    · change T∩A∈A.powersetCard (A.card+r-11)
      have hu := Finset.card_union_add_card_inter A T
      refine Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right,?_⟩
      rw [Finset.inter_comm]
      omega
  · intro X hx Y hy he
    have h1 : U \ (A∪X) = U \ (A∪Y) := congrArg Prod.fst he
    have h2 : X∩A=Y∩A := congrArg Prod.snd he
    ext x
    have hxu : x∈X → x∈U := fun h=>crown_member_ground (hs X (Finset.mem_filter.mp hx).1).1 h
    have hyu : x∈Y → x∈U := fun h=>crown_member_ground (hs Y (Finset.mem_filter.mp hy).1).1 h
    have hh1 := Finset.ext_iff.mp h1 x
    have hh2 := Finset.ext_iff.mp h2 x
    simp only [Finset.mem_sdiff,Finset.mem_union,Finset.mem_inter] at hh1 hh2
    tauto


theorem sparse_cost_v51 {B C : Family α} {r w K : ℕ}
    (hc : ∀ T∈C,T∈F ∧ T.card=r)
    {v : Family α → Finset α → Finset α → ℕ}
    (hv : ∀ T A, v B T A = w*(if A∪T∈B ∧ (A∩T).card≤1 then 1 else 0) +
        5*(if A∪T∈B ∧ Disjoint A T then 1 else 0))
    (A : Finset α) (hA : A∈F) (hK : (activeGround F).card ≤ A.card+K) :
    (∑ T∈C,v B T A) ≤ w*C.card+5*K.choose r := by
  let D := activeGround F \ A
  have hd : D.card+A.card=(activeGround F).card :=
    Finset.card_sdiff_add_card_eq_card (crown_member_ground hA)
  have hdis : C.filter (fun T=>Disjoint A T) ⊆ D.powersetCard r := by
    intro T ht
    obtain ⟨hm,h⟩ := Finset.mem_filter.mp ht
    obtain ⟨hf,hr⟩ := hc T hm
    exact Finset.mem_powersetCard.mpr ⟨fun _ hx=>Finset.mem_sdiff.mpr
      ⟨crown_member_ground hf hx,fun ha=>Finset.disjoint_left.mp h ha hx⟩,hr⟩
  have hcap := Finset.card_le_card hdis
  rw [Finset.card_powersetCard] at hcap
  have hsmall' := hcap.trans (Nat.choose_le_choose r (show D.card≤K by omega))
  have hb : (∑ T∈C,v B T A) ≤ ∑ T∈C,(w+5*(if Disjoint A T then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro T _
    rw [hv]
    by_cases h : A∪T∈B
    · simp only [h,true_and]; split_ifs <;> omega
    · simp [h]
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,←Finset.mul_sum,
    Finset.sum_boole,Nat.cast_id,Nat.mul_comm C.card] at hb
  omega

theorem sparse_triple_thirteen_v51 (R : Root F) (hn : (activeGround F).card=13)
    (hone : (crownPairsActualV24 F).card≤1) (hspan : R.k ≤ R.h+8) {C : Family α} (hs : C ⊆ crownTriplesV22 F)
    (A : Finset α) (hA : A∈F) :
    4*(∑ T∈C,actualChargeV50 F T A) ≤ (C.card+6)*(A.card-5) := by
  by_cases hsmall : A.card≤7
  · have he : (∑ T∈C,actualChargeV50 F T A) = 0 := by
      apply Finset.sum_eq_zero
      intro T ht
      have h3 := (Finset.mem_filter.mp (hs ht)).2
      have hu := Finset.card_union_le A T
      have hnot : A ∪ T ∉ actualCrownV23 F := by
        intro h
        have := crown_row_size_v30 R hspan h
        omega
      unfold actualChargeV50
      rw [if_neg hnot]
    rw [he,mul_zero]
    exact Nat.zero_le _
  by_cases ha : A.card=8
  · have hp := thirteen_pair_limit_v51 hn (C:=C) (r:=3)
      (fun _ h=>Finset.mem_filter.mp (hs h)) A
    rw [ha] at hp
    change _ ≤ (crownPairsActualV24 F).card * 1 at hp
    have h : (∑ T∈C, actualChargeV50 F T A) ≤
        ∑ T∈C, (if A∪T∈actualCrownV23 F ∧ (A∪T).card=11 then 4 else 0 : ℕ) := by
      apply Finset.sum_le_sum
      intro T ht
      have h3 := (Finset.mem_filter.mp (hs ht)).2
      have hu := Finset.card_union_le A T
      by_cases hm : A∪T∈actualCrownV23 F
      · have := crown_row_size_v30 R hspan hm
        simp only [actualChargeV50, hm, show (A∪T).card=11 by omega, and_self, if_true]
        split <;> omega
      · simp [actualChargeV50,hm]
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
    rw [ha,show (8:ℕ)-5=3 from rfl]
    omega
  have h2 := (disjoint_triple_count_v50 R hs A hA (by omega)).1
  have h : (∑ T∈C,actualChargeV50 F T A) ≤ ∑ T∈C, (1 + 3*(if Disjoint A T then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro T _
    unfold actualChargeV50
    split_ifs <;> omega
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_boole,Nat.cast_id,
      Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at h
  rw [Nat.mul_comm (C.card+6)]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem sparse_quad_thirteen_v51 (R : Root F) (hn : (activeGround F).card=13)
    (hspan : R.k ≤ R.h+8) {C : Family α}
    (hs : ∀ T∈C,T∈F ∧ T.card=4) {M : ℕ} (h14 : 14≤M)
    (hhi : 3*C.card+5≤4*M) (hlo : 40+24*(crownPairsActualV24 F).card≤3*M)
    (A : Finset α) (hA : A∈F) :
    (∑ T∈C,quadCutV51 (actualCrownV23 F) T A) ≤ M*(A.card-5) := by
  let B := actualCrownV23 F
  have h11 : ∀ T, A∪T∈B → 11≤(A∪T).card := by
    intro T h
    have := crown_row_size_v30 R hspan h
    omega
  by_cases hl : A.card≤6
  · have he : (∑ T∈C,quadCutV51 B T A)=0 := by
      apply Finset.sum_eq_zero
      intro T ht
      have h4 := (hs T ht).2
      have hu := Finset.card_union_le A T
      have hnot : A ∪ T ∉ B := fun h=>by have := h11 T h; omega
      simp [quadCutV51,hnot]
    exact he.le.trans (Nat.zero_le _)
  have hp := thirteen_pair_count_v51 R hn hspan hs A hA
  by_cases h7 : A.card=7
  · rw [h7] at hp
    change (C.filter (fun T=>A∪T∈B ∧ (A∪T).card=11)).card ≤ 3 at hp
    have h : (∑ T∈C, quadCutV51 B T A) ≤
        ∑ T∈C, (if A∪T∈B ∧ (A∪T).card=11 then 8 else 0 : ℕ) := by
      apply Finset.sum_le_sum
      intro T ht
      have h4 := (hs T ht).2
      have hu := Finset.card_union_le A T
      by_cases hm : A∪T∈B
      · have := h11 T hm
        simp only [quadCutV51,hm,show (A∪T).card=11 by omega, true_and, if_true]
        split_ifs <;> omega
      · simp [quadCutV51,hm]
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
    change (∑ T∈C,quadCutV51 B T A) ≤ _
    rw [h7,show (7:ℕ)-5=2 from rfl]
    omega
  clear hp
  have hp := thirteen_pair_limit_v51 hn hs A
  by_cases h8 : A.card=8
  · rw [h8] at hp
    change (C.filter (fun T=>A∪T∈B ∧ (A∪T).card=11)).card ≤ (crownPairsActualV24 F).card * 8 at hp
    let D := activeGround F \ A
    have hd : D.card + A.card = 13 :=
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
         3*(if A∪T∈B ∧ (A∪T).card=11 then 1 else 0)) := by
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
    rw [h8,show (8:ℕ)-5=3 from rfl]
    omega
  have hi := sparse_cost_v51 (v:=quadCutV51) (B:=B) (w:=3) (K:=4) hs (fun _ _=>rfl) A hA (by omega)
  change _ ≤ 3*C.card+5 at hi
  exact hi.trans (hhi.trans (by rw [Nat.mul_comm 4];exact Nat.mul_le_mul_left M (by omega)))

#print axioms sparse_triple_thirteen_v51
#print axioms sparse_quad_thirteen_v51
end Frankl78
