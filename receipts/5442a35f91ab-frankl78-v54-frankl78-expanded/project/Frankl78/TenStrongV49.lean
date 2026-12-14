import Frankl78.FourVariableV49
import Frankl78.TenBudgetV49

namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}

theorem source_four_variable_v49 (R : Root F) {z : α} (hz : Active F z)
    (hd : (rootVarying F z).card=4) (hj : (rootCommon F z).card=5) :
    freq F z + 15 ≤ R.k := by
  by_contra! hn
  have hb : lower F z ∩ upper F z ⊆ fullTrace (lower F z) (rootCommon F z) := by
    intro B hB
    obtain ⟨hBA,hBH⟩ := Finset.mem_inter.mp hB
    exact Finset.mem_filter.mpr ⟨hBA,fun q hq => (root_common_mem.mp hq).2.2 B hBH⟩
  have h5 := le_trans (root_pairs R z hz) (Finset.card_le_card hb)
  let J := rootCommon F z
  let V := rootVarying F z
  let A := lower F z
  let C := (crownTriplesV22 F).filter (fun T => T ⊆ V)
  let G := fullTrace A J
  obtain ⟨Q,hQ⟩ := exists_common_thresholds R.minimal.1.1 R.emptyMember z J
  let S := selected J Q
  let P := properUnselected A J Q
  have hc : ∀ q∈J, q≠z ∧ ∀ T∈upper F z, q∈T := by
    intro q hq
    exact ⟨(root_common_mem.mp hq).1,(root_common_mem.mp hq).2.2⟩
  obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0 < J.card from hj.symm ▸ (by decide : 0 < 5))
  have hqB := actual_common_trace_budget R.minimal.1 R.supportMinimal hz R.k R.size J hc Q hQ hq
  rw [upper_card] at hqB
  change freq F z+(rootCommon F z).card+G.card+freq P q≤R.k+1 at hqB
  let t := R.k+1 - (freq F z + (rootCommon F z).card + G.card)
  have ht : t + (freq F z + (rootCommon F z).card + G.card) = R.k+1 :=
    Nat.sub_add_cancel (by omega)
  have hbudget : ∀ q∈J, freq P q≤t := by
    intro q hq
    have h := actual_common_trace_budget R.minimal.1 R.supportMinimal hz R.k R.size J hc Q hQ hq
    rw [upper_card] at h
    change freq F z+(rootCommon F z).card+G.card+freq P q≤R.k+1 at h
    omega
  have hp : P.card ≤ (rootCommon F z).card*t := source_unselected_count_v23 hbudget
  have hv : V.card = 4 := hd
  have hC : C.card ≤ 2 := no_three_in_four_v49 R hv
  have hS : S.card ≤ (rootCommon F z).card := Finset.card_image_le
  have hG : G.card = (fullTrace (lower F z) (rootCommon F z)).card := rfl
  have hsub : A ⊆ ((G ∪ S) ∪ P) ∪ insert ∅ (insert V C) := by
    intro T htA
    by_cases hJ : J ⊆ T
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htA,hJ⟩)))
    by_cases hs : T ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hs))
    by_cases hne : (T ∩ J).Nonempty
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨htA,hne,hJ,hs⟩))
    apply Finset.mem_union_right
    obtain ⟨hf,hz⟩ := Finset.mem_filter.mp htA
    have htv : T ⊆ V := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
        ⟨fun e => hz (e ▸ hx),crown_member_ground hf hx⟩,?_⟩
      exact fun hj => hne ⟨x,Finset.mem_inter.mpr ⟨hx,hj⟩⟩
    by_cases h0 : T = ∅
    · exact Finset.mem_insert.mpr (Or.inl h0)
    apply Finset.mem_insert.mpr
    right
    apply Finset.mem_insert.mpr
    by_cases h3 : T.card=3
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hf,h3⟩,htv⟩)
    have hmin := root_nonempty_rank_three R hf h0
    exact Or.inl (Finset.eq_of_subset_of_card_le htv (by omega))
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_union_le (G ∪ S) P
  have h3 := Finset.card_union_le G S
  have h4 := Finset.card_insert_le (∅ : Finset α) (insert V C)
  have h5' := Finset.card_insert_le V C
  have hl := Finset.card_filter_add_card_filter_not (s:=F) (fun T => z∈T)
  change freq F z + A.card = F.card at hl
  have hsize := R.size
  have h25 := root_k_ge_25_v48 R
  rw [hj] at hp
  omega

theorem ten_local_three_v49 (R : Root F) (hn : (activeGround F).card=10)
    {p : α} (hp : p∈activeGround F) :
    3*(impSuccV23 F p).card + freq F p ≤ R.k := by
  have ha := mem_activeGround.mp hp
  rw [source_common_eq_v23 ha]
  have hc := root_cap R p
  by_cases hj : 1≤(rootCommon F p).card
  · have hb := source_cost_v48 R ha hj
    have hi := root_dimension_identity ha
    have hpow : freq F p ≤ 2^(rootVarying F p).card := by
      rw [←upper_card,←Finset.card_powerset]
      apply Finset.card_le_card_of_injOn (fun T => T ∩ rootVarying F p)
      · intro T hT
        exact Finset.mem_powerset.mpr Finset.inter_subset_right
      · exact fun _ hT _ hU h => root_upper_projection_inj hT hU h
    have h13 := root_min_frequency R
    have hleast := R.zLeast p ha
    have hh : R.h=freq F R.z := upper_card F R.z
    have hd : 4≤(rootVarying F p).card := by
      by_contra! h
      have h8 : 2^(rootVarying F p).card ≤ 8 :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (show (rootVarying F p).card ≤ 3 by omega)
      omega
    by_cases h4 : 5≤(rootCommon F p).card
    · have hs := source_four_variable_v49 R ha (by omega) (by omega)
      omega
    by_cases h2 : 2≤(rootCommon F p).card
    · have hs := source_cost_three_v49 R ha h2 (by omega)
      omega
    · omega
  · omega

theorem ten_three_v49 (R : Root F) (hn : (activeGround F).card=10) :
    actualCrownV23 F ⊆ F.erase ∅ ∧ (∀ A∈actualCrownV23 F,6≤A.card) ∧
    (actualCrownV23 F).card=11 ∧ crownRankSum (actualCrownV23 F) ≤ 100 ∧
    300 + crownRankSum F ≤ 10*R.k + 3*crownRankSum (actualCrownV23 F) := by
  classical
  let U := activeGround F
  have hU : U.card=10 := hn
  have h6 : ∀ A∈actualCrownV23 F,6≤A.card := by
    intro A hA
    rcases Finset.mem_insert.mp hA with rfl|h
    · omega
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
      exact absence_rank_six_v49 R hv
  have hb : actualCrownV23 F ⊆ F.erase ∅ := by
    intro A hA
    exact Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp
      (Finset.card_pos.mp (by have := h6 A hA; omega)),root_actual_crown_subset_v23 R hA⟩
  have hc : (actualCrownV23 F).card=11 := by rw [root_actual_crown_card_v23 R,hn]
  have hr : crownRankSum (actualCrownV23 F)=∑ x∈U,freq (actualCrownV23 F) x :=
    crown_incidence_identity (fun _ hx => crown_member_ground (root_actual_crown_subset_v23 R hx))
  have hf : crownRankSum F=∑ x∈U,freq F x :=
    crown_incidence_identity (fun _ hx => crown_member_ground hx)
  have hd := Finset.sum_congr (s₁:=U) rfl (fun _ hx => root_crown_freq_v23 R hx)
  rw [Finset.sum_add_distrib,←hr,Finset.sum_const,hU,nsmul_eq_mul,Nat.cast_id] at hd
  have h := Finset.sum_le_sum (s:=U) (fun _ hx => ten_local_three_v49 R hn hx)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←hf,Finset.sum_const,hU,
    nsmul_eq_mul,Nat.cast_id] at h
  exact ⟨hb,h6,hc,by omega,by omega⟩

#print axioms ten_three_v49
end Frankl78
