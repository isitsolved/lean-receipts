import Frankl78.High73RootsV51
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3500000

/-- On a support of at least fourteen points, two triples can both receive
the maximum charge from a row of rank n-4 only at their common complement. -/
theorem pair_high_v53 (R : Root F) (hs : R.k≤R.h+4) (hn : 14≤(activeGround F).card)
    (ha : 2≤(crownTriplesV22 (ordinaryResidual F)).card) :
    let n := (activeGround F).card
    2*(5*n-R.k)≤(∑ A∈ordinaryResidual F,(A.card-6))+4 := by
  intro n
  let G := ordinaryResidual F
  obtain ⟨T,ht,W,hw,hne⟩ := Finset.one_lt_card.mp ha
  obtain ⟨ht',ht3⟩ := Finset.mem_filter.mp ht
  obtain ⟨hw',hw3⟩ := Finset.mem_filter.mp hw
  have htF : T∈F := (Finset.mem_sdiff.mp ht').1
  have hwF : W∈F := (Finset.mem_sdiff.mp hw').1
  have ht0 := charge_row_v50 R hs htF ht3
  have hw0 := charge_row_v50 R hs hwF hw3
  let V := activeGround F \ (T∪W)
  have hu : 4≤(T∪W).card := by
    by_contra! h
    exact hne ((Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega : (T∪W).card≤T.card)).trans
      (Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega : (T∪W).card≤W.card)).symm)
  have hv : V.card+4≤n := by
    have := Finset.card_sdiff_add_card_eq_card
      (Finset.union_subset (crown_member_ground htF) (crown_member_ground hwF))
    unfold V n
    omega
  have h : ∀ A∈G, chargeV50 n T A + chargeV50 n W A ≤ (A.card-6)+
      4*(if A=V then 1 else 0) := by
    intro A ha
    have hAF := (Finset.mem_sdiff.mp ha).1
    have h1 := Finset.card_union_add_card_inter A T
    have h2 := Finset.card_union_add_card_inter A W
    have h3 : Disjoint A T → Disjoint A W → n≤A.card+4 → A=V := by
      intro hT hW hA
      have hsub : A⊆V := by
        intro x hx
        refine Finset.mem_sdiff.mpr ⟨crown_member_ground hAF hx,?_⟩
        intro h
        rcases Finset.mem_union.mp h with h|h
        · exact Finset.disjoint_left.mp hT hx h
        exact Finset.disjoint_left.mp hW hx h
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    have h4 : ¬Disjoint A T → 1≤(A∩T).card := by
      rw [Finset.disjoint_iff_inter_eq_empty,←Finset.card_eq_zero]; omega
    have h5 : ¬Disjoint A W → 1≤(A∩W).card := by
      rw [Finset.disjoint_iff_inter_eq_empty,←Finset.card_eq_zero]; omega
    change 14≤n at hn
    by_cases htD : Disjoint A T
    · by_cases hwD : Disjoint A W
      · specialize h3 htD hwD
        by_cases hle : n≤A.card+4
        · specialize h3 hle
          unfold chargeV50; split_ifs <;> omega
        unfold chargeV50; split_ifs <;> omega
      specialize h5 hwD
      unfold chargeV50; split_ifs <;> omega
    specialize h4 htD
    unfold chargeV50
    split_ifs <;> omega
  have hsum := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_boole,Nat.cast_id] at hsum
  have hsmall : (G.filter (fun A=>A=V)).card≤1 := Finset.card_le_one.mpr (by
    intro X hx Y hy
    exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  unfold n G at *
  omega
#print axioms pair_high_v53
end Frankl78
