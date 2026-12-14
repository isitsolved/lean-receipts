import Frankl78.NineTransferV49
import Frankl78.TenBudgetV49
import Frankl78.QuadActualV49

namespace Frankl78
set_option maxHeartbeats 3000000
variable {α : Type*} [DecidableEq α] {F : Family α}

theorem ten_final_v49 (k S a b N E : Nat)
    (hs : a+b+N+11=2*k) (he : 5*E+280+8*S≤5*a+10*k) (hn : N≤E)
    (ht : 3*a^2≤3*a+6*b+30*N+10*S)
    (hq : b^2+50*N ≤70*E+70*S+b) : 29≤k := by
  by_contra! hh
  have ha := integer_tangent_v49 a 14
  have hb := integer_tangent_v49 b 26
  have hc := integer_tangent_v49 b 25
  have hb' : 51*b ≤ b^2+651 := by omega
  have hh1 : 1600+42*S ≤ 120*a+1 := by omega
  have h14 : 14≤a := by omega
  have hp := Nat.mul_le_mul_right a h14
  rw [←pow_two] at hp
  omega

theorem high_fee_bound_v49 (R : Root F) (hn : (activeGround F).card=10)
    (B : Family α) (hb : B ⊆ F.erase ∅) (hc : B.card=11)
    {S : Nat} (hr : crownRankSum B+S=100) (htop : activeGround F∈B) :
    3*(∑ A∈B,highFeeV49 A) ≤ 10*S := by
  let U := activeGround F
  have hcard : (B.erase U).card + 1 = B.card := Finset.card_erase_add_one htop
  have hu : U.card=10 := hn
  have hzero : highFeeV49 U = 0 := by simp [highFeeV49,hu]
  have hsum := Finset.sum_erase_add B highFeeV49 htop
  have hrank := Finset.sum_erase_add B Finset.card htop
  change (∑ A∈B.erase U,highFeeV49 A) + highFeeV49 U = _ at hsum
  change (∑ A∈B.erase U,A.card) + U.card = crownRankSum B at hrank
  have hi : (∑ A∈B.erase U,(3*highFeeV49 A + 10*A.card)) ≤ ∑ _A∈B.erase U,(90:Nat) := by
    apply Finset.sum_le_sum
    intro A hA
    obtain ⟨hne,ha⟩ := Finset.mem_erase.mp hA
    have hsub : A⊆U := crown_member_ground (Finset.mem_erase.mp (hb ha)).2
    have hlt : A.card<U.card := Finset.card_lt_card ⟨hsub,fun h => hne (Finset.Subset.antisymm hsub h)⟩
    unfold highFeeV49
    split <;> omega
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul,Nat.cast_id] at hi
  omega

theorem root_ten_k_v49 (R : Root F) (hn : (activeGround F).card=10) : 29≤R.k := by
  let B := actualCrownV23 F
  obtain ⟨hb,_,hc,h100,hinc⟩ := ten_budget_v49 R hn
  let S := 100-crownRankSum B
  have hr : crownRankSum B + S=100 := Nat.add_sub_of_le h100
  have htop : activeGround F ∈ B := Finset.mem_insert_self _ _
  have hcost := high_fee_bound_v49 R hn B hb hc hr htop
  have hq := root_quad_actual_v49 R hn B hb hc hr htop
  obtain ⟨hs,he,hle,ht⟩ := cut_triple_v49 R B hb
  change B.card=11 at hc
  change 1300+5*crownRankSum F ≤ 50*R.k + 13*crownRankSum B at hinc
  exact ten_final_v49 R.k S (crownTriplesV22 ((F.erase ∅) \ B)).card _ _ _
    (by omega) (by omega) hle (by omega) hq

#print axioms root_ten_k_v49
end Frankl78
