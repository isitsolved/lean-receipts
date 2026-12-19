import Frankl78.HighPairV53
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3000000

/-- The first rank capable of reaching a deleted row only contributes
disjoint partners. At higher ranks, at most one partner is disjoint. -/
theorem high_cost_v53 {B C : Family α} {r w : ℕ}
    (hcut : ∀ X∈B,(activeGround F).card ≤ X.card+1)
    (hc : ∀ T∈C,T∈F ∧ T.card=r)
    {v : Family α → Finset α → Finset α → ℕ}
    (hv : ∀ T A, v B T A = w*(if A∪T∈B ∧ (A∩T).card≤1 then 1 else 0) +
        5*(if A∪T∈B ∧ Disjoint A T then 1 else 0))
    (A : Finset α) (hA : A∈F) (p M l : ℕ)
    (h1 : p*((w+5)*min (r+1) C.card) ≤ M*((activeGround F).card-r-1-l))
    (h2 : p*(w*C.card+5) ≤ M*((activeGround F).card-r-l)) :
    p*(∑ T∈C,v B T A) ≤ M*(A.card-l) := by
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
  by_cases hsmall : A.card+r+1 < (activeGround F).card
  · have hz : (∑ T∈C,v B T A)=0 := by
      apply Finset.sum_eq_zero
      intro T ht
      have he : A∪T∉B := by
        intro h
        have := hcut _ h
        have := (hc T ht).2
        have := Finset.card_union_le A T
        omega
      simp [hv,he]
    rw [hz,mul_zero]
    omega
  by_cases heq : A.card+r+1 = (activeGround F).card
  · have hb : (∑ T∈C,v B T A) ≤ ∑ T∈C,(w+5)*(if Disjoint A T then 1 else 0) := by
      apply Finset.sum_le_sum
      intro T ht
      have hu : A∪T∈B → Disjoint A T := by
        intro h
        have := hcut _ h
        have := (hc T ht).2
        have := Finset.card_union_add_card_inter A T
        rw [Finset.disjoint_iff_inter_eq_empty,←Finset.card_eq_zero]
        omega
      rw [hv]
      by_cases h : A∪T∈B
      · simp only [h,hu h,true_and,if_true,mul_one]; split_ifs <;> omega
      · simp [h]
    rw [←Finset.mul_sum,Finset.sum_boole,Nat.cast_id] at hb
    rw [show D.card = r+1 by omega,Nat.choose_succ_self_right] at hcap
    exact (Nat.mul_le_mul_left _ (hb.trans (Nat.mul_le_mul_left _ (le_min hcap (Finset.card_filter_le _ _))))).trans
      (h1.trans (Nat.mul_le_mul_left _ (by omega)))
  have hsmall' : D.card.choose r ≤ 1 := by
    by_cases h : D.card=r
    · simp [h]
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    omega
  have hb : (∑ T∈C,v B T A) ≤ ∑ T∈C,(w+5*(if Disjoint A T then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro T _
    rw [hv]
    by_cases h : A∪T∈B
    · simp only [h,true_and]; split_ifs <;> omega
    · simp [h]
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,←Finset.mul_sum,
    Finset.sum_boole,Nat.cast_id,Nat.mul_comm C.card] at hb
  have h : (∑ T∈C,v B T A) ≤ w*C.card+5 := by omega
  exact (Nat.mul_le_mul_left _ h).trans (h2.trans (Nat.mul_le_mul_left _ (by omega)))


theorem high_joint_v53 (R : Root F) (hs : R.k≤R.h+4)
    (hn : (activeGround F).card=14 ∨ (activeGround F).card=15 ∨ (activeGround F).card=16)
    {C : Family α} (hc : ∀ T∈C,T∈F ∧ T.card=4)
    (ha : 1≤(crownTriplesV22 (ordinaryResidual F)).card) :
    let n := (activeGround F).card
    let G := ordinaryResidual F
    let B := ordinaryCrown (activeGround F)
    let u := 40*(n-10)-(3*C.card+5)*(n-11)
    let Q := ∑ A∈G,∑ T∈C,quadCutV51 B T A
    let E := ∑ A∈G,(A.card-6)
    (n-10)*(5*n-38)≤4*E ∧
      ((3*C.card+5)*(n-11)≤40*(n-10) → 4*(n-11)*Q + u*(5*n-38)≤160*E) := by
  intro n G B u Q E
  obtain ⟨T,ht⟩ := Finset.card_pos.mp ha
  obtain ⟨htG,ht3⟩ := Finset.mem_filter.mp ht
  have htF : T∈F := (Finset.mem_sdiff.mp htG).1
  have ht0 := charge_row_v50 R hs htF ht3
  have hcap := R.kBound
  have hT : 5*n-38≤∑ A∈G,chargeV50 n T A := by unfold n G;omega
  have hcut : ∀ X∈B,n≤X.card+1 := fun _ hx=>ordinary_member_min_v51 hx
  have h4 : ∀ A∈G, chargeV50 n T A ≤ 4 := by
    intro A _
    unfold chargeV50
    split_ifs <;> omega
  have h0 : ∀ A∈G,A.card+4<n → chargeV50 n T A=0 := by
    intro A _ hm
    have := Finset.card_union_le A T
    unfold chargeV50
    rw [if_neg (by omega)]
  constructor
  · apply (Nat.mul_le_mul_left (n-10) hT).trans
    unfold E
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro A ha
    by_cases he : A.card+4<n
    · rw [h0 A ha he,mul_zero];omega
    exact Nat.mul_le_mul (by omega) (h4 A ha) |>.trans (Nat.mul_comm (A.card-6) 4).le
  intro hK
  apply (Nat.add_le_add_left (Nat.mul_le_mul_left u hT) (4*(n-11)*Q)).trans
  unfold E Q
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro A ha
  have hAF := (Finset.mem_sdiff.mp ha).1
  by_cases he : A.card+4<n
  · rw [h0 A ha he,mul_zero,add_zero]
    apply high_cost_v53 (v:=quadCutV51) (w:=3) hcut hc (fun _ _=>rfl) A hAF
    · unfold n
      rcases hn with h|h|h <;> rw [h] <;> norm_num <;> omega
    · unfold n at hK ⊢
      rcases hn with h|h|h <;> rw [h] at hK ⊢ <;> norm_num at * <;> omega
  have hU : (∑ X∈C,quadCutV51 B X A)≤3*C.card+5 := by
    let D := activeGround F \ A
    have hd : D.card+A.card=n := Finset.card_sdiff_add_card_eq_card (crown_member_ground hAF)
    have hdis : C.filter (fun X=>Disjoint A X) ⊆ {D} := by
      intro X hx
      obtain ⟨hX,hdx⟩ := Finset.mem_filter.mp hx
      obtain ⟨hf,hr⟩ := hc X hX
      exact Finset.mem_singleton.mpr (Finset.eq_of_subset_of_card_le
        (fun _ hy=>Finset.mem_sdiff.mpr ⟨crown_member_ground hf hy,fun h=>Finset.disjoint_left.mp hdx h hy⟩)
        (by omega))
    have hw := Finset.card_le_card hdis
    rw [Finset.card_singleton] at hw
    have hb : (∑ X∈C,quadCutV51 B X A) ≤ ∑ X∈C,(3+5*(if Disjoint A X then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro X _
      unfold quadCutV51
      by_cases h : A∪X∈B
      · simp only [h,true_and]; split_ifs <;> omega
      simp [h]
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,←Finset.mul_sum,
      Finset.sum_boole,Nat.cast_id] at hb
    omega
  apply (Nat.add_le_add (Nat.mul_le_mul_left _ hU) (Nat.mul_le_mul_left _ (h4 A ha))).trans
  unfold u n at *
  rcases hn with h|h|h <;> rw [h] at he hK ⊢ <;> norm_num at he hK ⊢ <;> omega
#print axioms high_joint_v53
end Frankl78
