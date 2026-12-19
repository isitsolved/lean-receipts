import Frankl78.ElevenGapColumnV51
import Frankl78.MatchingTangentsV51

namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2000000

theorem gap_source_budget_v51 (R : Root F) (hn : (activeGround F).card=11)
    (hk : R.k=35) (hh : R.h=26) (hj : R.j=1) :
    (∀ x∈activeGround F,freq (actualResidualV25 F) x ≤ 24) ∧
    crownRankSum (actualResidualV25 F)+4*(crownSourcesV25 F).card+4≤264 := by
  classical
  let S := crownSourcesV25 F
  let H := actualResidualV25 F
  let U := activeGround F
  have hz := mem_activeGround.mpr R.zActive
  have hs : S⊆U := fun _ h=>(mem_crown_source_v25.mp h).1
  have hf : ∀ x∈U, freq H x+(if x∈S then 4 else 0)+(if x=R.z then 4 else 0)≤24 := by
    intro x hx
    have he := actual_residual_freq_v25 R hx
    have ha := mem_activeGround.mp hx
    have hc := root_cap R x
    unfold H S
    by_cases h : x=R.z
    · subst x
      rw [source_common_eq_v23 R.zActive,←(upper_card F R.z)] at he
      change freq (actualResidualV25 F) R.z+(activeGround F).card=R.h+R.j at he
      split_ifs <;> omega
    rw [if_neg h]
    by_cases hm : x∈crownSourcesV25 F
    · have hp := Finset.card_pos.mpr (mem_crown_source_v25.mp hm).2
      rw [source_common_eq_v23 ha] at he hp
      have hb := source_cost_v48 R ha hp
      rw [if_pos hm]
      omega
    have hz' : (impSuccV23 F x).card=0 := by
      by_contra! hne
      exact hm (mem_crown_source_v25.mpr ⟨hx,Finset.card_pos.mp (by omega)⟩)
    rw [if_neg hm]
    omega
  constructor
  · intro x hx
    have := hf x hx
    change freq H x≤24
    omega
  have hsum := Finset.sum_le_sum hf
  have hr := crown_incidence_identity (G:=H) (U:=U)
    (fun T hT=>crown_member_ground (Finset.mem_sdiff.mp hT).1)
  have hz4 : (∑ x∈U,(if x=R.z then 4 else 0 : ℕ))=4 := by
    simpa only [Finset.mem_singleton,Finset.card_singleton,Nat.mul_one] using
      (crown_sum_indicator_v25 (Finset.singleton_subset_iff.mpr hz) 4)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,crown_sum_indicator_v25 hs,
      ←hr,hz4,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,show U.card=11 from hn] at hsum
  exact hsum

theorem gap_charge_v51 (R : Root F) (hn : (activeGround F).card=11)
    (hk : R.k=35) (hj : R.j=1)
    (h9 : ∀ A∈actualCrownV23 F,9≤A.card)
    (hf : ∀ x∈activeGround F,freq (actualResidualV25 F) x ≤ 24)
    {C : Family α} (hs : C⊆crownTriplesV22 F) (i : ℕ) :
    27*C.card+5*(2*i+1)*3*C.card ≤ 55*(i*(i+1))+
      max (if (crownSourcesV25 F).card≤1 then 8 else 32) (C.card+6)*
      (∑ A∈actualResidualV25 F,(A.card-5)) := by
  let H := actualResidualV25 F
  let B := actualCrownV23 F
  have h7 : ∀ A∈B,7≤A.card := fun _ h=> le_trans (by decide) (h9 _ h)
  have hup : ∀ A∈B,∀ D∈F,A⊆D → D∈B := by
    intro A ha D hd hsub
    by_contra h
    have hD := actual_residual_rank_v50 R (Finset.mem_sdiff.mpr ⟨hd,h⟩)
    have hA := h9 _ ha
    have he : A=D := Finset.eq_of_subset_of_card_le hsub (by omega)
    exact h (he ▸ ha)
  have hw := weighted_sum_v51 R h7 hup hs hf i
  have hq : 2*(∑ A∈H,∑ T∈C,cutChargeV51 B T A) ≤
      max (if (crownSourcesV25 F).card≤1 then 8 else 32) (C.card+6)*(∑ A∈H,(A.card-5)) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun A ha=>gap_charge_column_v51 R hn hj h9 hs A (Finset.mem_sdiff.mp ha).1
  have hcard : (F \ B).card=59 := by
    have := actual_residual_card_v25 R
    have := R.size
    change (actualResidualV25 F).card=59
    omega
  rw [hcard,hn] at hw
  dsimp only [H,B,actualResidualV25] at hq hw ⊢
  omega

#print axioms gap_source_budget_v51
#print axioms gap_charge_v51
end Frankl78
