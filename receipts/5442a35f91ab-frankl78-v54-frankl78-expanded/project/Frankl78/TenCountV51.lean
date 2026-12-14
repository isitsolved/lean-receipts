import Frankl78.TenFibreV51

/-! In the trimmed residual, charges from rows of size at most five
inject into crown members of size eight for each fixed triple.
For any larger row at most two triples can be disjoint from it. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3000000

noncomputable def heavyRowsV51 (F : Family α) : Family α :=
  (trimmedResidualV51 F).filter (fun A=>5<A.card)

theorem trimmed_shortfall_v51 (R : Root F) (hn : (activeGround F).card=10) :
    2*(shortRowsV51 F).card + (eightRowsV51 F).card + crownRankSum (actualCrownV23 F) ≤ 100 := by
  let B := actualCrownV23 F
  let U := activeGround F
  have ht : U∈B := Finset.mem_insert_self _ _
  have hU : U.card=10 := hn
  have hc : B.card=11 := (root_actual_crown_card_v23 R).trans (by omega)
  have hshort : B.filter (fun A=>A.card<8) = shortRowsV51 F := by
    ext A
    simp only [B,shortRowsV51,trimmedCrownV51,Finset.mem_filter,Finset.mem_sdiff,not_and]
    constructor
    · exact fun h => ⟨h.1,fun _ => not_le.mpr h.2⟩
    · exact fun h => ⟨h.1,lt_of_not_ge (h.2 h.1)⟩
  have hsum : (∑ A∈B, (2*(if A.card<8 then 1 else 0) +
      (if A.card=8 then 1 else 0) + A.card)) ≤ ∑ A∈B,(9+(if U=A then 1 else 0 : ℕ)) := by
    apply Finset.sum_le_sum
    intro A hA
    by_cases he : U=A
    · subst A
      simp [hU]
    have hs : A⊆U := crown_member_ground (root_actual_crown_subset_v23 R hA)
    have h9 : A.card<U.card := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨hs,Ne.symm he⟩)
    split_ifs <;> omega
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
      ←Finset.mul_sum,Finset.sum_boole,Finset.sum_boole,Finset.sum_const,
      nsmul_eq_mul,Nat.cast_id,Nat.cast_id,Nat.cast_id,Finset.sum_ite_eq,if_pos ht,hc,hshort] at hsum
  exact hsum

theorem trimmed_light_v51 {T : Finset α} (ht : T.card=3) :
    let L := (trimmedResidualV51 F).filter (fun A=>¬5<A.card)
    (∑ A∈L,trimmedChargeV51 F T A) ≤ 4*(eightRowsV51 F).card := by
  let L := (trimmedResidualV51 F).filter (fun A=>¬5<A.card)
  let D := L.filter (fun A=>A∪T∈trimmedCrownV51 F)
  have hd : ∀ A∈D, A∪T∈eightRowsV51 F ∧ Disjoint A T := by
    intro A hA
    obtain ⟨ha,hc⟩ := Finset.mem_filter.mp hA
    have hl := (Finset.mem_filter.mp ha).2
    obtain ⟨hb,h8⟩ := Finset.mem_filter.mp hc
    have hu := Finset.card_union_add_card_inter A T
    exact ⟨Finset.mem_filter.mpr ⟨hb,by omega⟩,Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.card_eq_zero.mp (by omega))⟩
  have hcnt : D.card ≤ (eightRowsV51 F).card := by
    apply Finset.card_le_card_of_injOn (fun A=>A∪T) (fun A hA=>(hd A hA).1)
    intro A ha B hb he
    change A∪T=B∪T at he
    ext x
    constructor
    · intro hx
      have hh : x∈B∪T := he ▸ Finset.mem_union_left T hx
      exact (Finset.mem_union.mp hh).resolve_right (Finset.disjoint_left.mp (hd A ha).2 hx)
    · intro hx
      have hh : x∈A∪T := he.symm ▸ Finset.mem_union_left T hx
      exact (Finset.mem_union.mp hh).resolve_right (Finset.disjoint_left.mp (hd B hb).2 hx)
  have hi : (∑ A∈L,trimmedChargeV51 F T A) ≤
      ∑ A∈L, 4*(if A∪T ∈ trimmedCrownV51 F then 1 else 0) := by
    apply Finset.sum_le_sum
    intro A _
    unfold trimmedChargeV51
    split_ifs <;> omega
  rw [←Finset.mul_sum,Finset.sum_boole,Nat.cast_id] at hi
  exact hi.trans (Nat.mul_le_mul_left 4 hcnt)

theorem trimmed_heavy_count_v51 :
    let G := (F.erase ∅) \ actualCrownV23 F
    (heavyRowsV51 F).card + (G.filter (fun A=>5≤A.card)).card ≤
      (∑ A∈G,(A.card-4)) + (shortRowsV51 F).card := by
  let G := (F.erase ∅) \ actualCrownV23 F
  have hs : heavyRowsV51 F ⊆ G.filter (fun A=>5<A.card) ∪ shortRowsV51 F := by
    intro A hA
    obtain ⟨ha,h5⟩ := Finset.mem_filter.mp hA
    obtain ⟨hf,ht⟩ := Finset.mem_sdiff.mp ha
    by_cases hB : A∈actualCrownV23 F
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hB,ht⟩)
    have he : A≠∅ := Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega))
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨he,hf⟩,hB⟩,h5⟩)
  have hc := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have he : (∑ A∈G, ((if 5<A.card then 1 else 0 : ℕ) + (if 5≤A.card then 1 else 0))) ≤
      ∑ A∈G,(A.card-4) := by
    apply Finset.sum_le_sum
    intro A _
    split_ifs <;> omega
  rw [Finset.sum_add_distrib,Finset.sum_boole,Finset.sum_boole,Nat.cast_id,Nat.cast_id] at he
  change (heavyRowsV51 F).card + (G.filter (fun A=>5≤A.card)).card ≤
      (∑ A∈G,(A.card-4)) + (shortRowsV51 F).card
  omega

theorem trimmed_heavy_charge_v51 (R : Root F) (hn : (activeGround F).card=10)
    (hk : R.k=32) {C : Family α} (hs : C⊆crownTriplesV22 F) :
    C.card * (18-5*(shortRowsV51 F).card-4*(eightRowsV51 F).card) ≤
      (heavyRowsV51 F).card * (C.card+6) := by
  have hr : ∀ T∈C, 18-5*(shortRowsV51 F).card-4*(eightRowsV51 F).card ≤
      ∑ A∈heavyRowsV51 F,trimmedChargeV51 F T A := by
    intro T hT
    obtain ⟨ht,h3⟩ := Finset.mem_filter.mp (hs hT)
    have h1 := trimmed_row_v51 R hn hk ht h3
    have h2 := trimmed_light_v51 (F:=F) h3
    have h3 := Finset.sum_filter_add_sum_filter_not (trimmedResidualV51 F)
      (fun A=>5<A.card) (trimmedChargeV51 F T)
    unfold heavyRowsV51
    dsimp only at h2
    omega
  have hc : ∀ A∈heavyRowsV51 F, (∑ T∈C,trimmedChargeV51 F T A) ≤ C.card+6 := by
    intro A hA
    obtain ⟨ha,h5⟩ := Finset.mem_filter.mp hA
    have hf := (Finset.mem_sdiff.mp ha).1
    have h2 := (disjoint_triple_count_v50 R hs A hf (by omega)).1
    have hi : (∑ T∈C,trimmedChargeV51 F T A) ≤ ∑ T∈C, (1+3*(if Disjoint A T then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro T _
      unfold trimmedChargeV51
      split_ifs <;> omega
    rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_boole,Nat.cast_id,
      Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hi
    omega
  have hlo := Finset.sum_le_sum hr
  rw [Finset.sum_comm,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hlo
  have hhi := Finset.sum_le_sum hc
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hhi
  exact hlo.trans hhi

#print axioms trimmed_heavy_charge_v51
end Frankl78
