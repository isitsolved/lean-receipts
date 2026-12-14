import Frankl78.FiftyEightV50
import Frankl78.TenStrongV49
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3000000

theorem min_loss_v50 (R : Root F) :
    crownRankSum F + (R.k - R.h) ≤ (activeGround F).card * R.k := by
  let U := activeGround F
  have hz : R.z ∈ U := mem_activeGround.mpr R.zActive
  have h := Finset.sum_le_sum (s:=U.erase R.z) (fun x _=>root_cap R x)
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
  have he := Finset.sum_erase_add U (freq F) hz
  have hh : R.h=freq F R.z := upper_card F R.z
  have hle := root_h_bounds R
  rw [crown_incidence_identity (U:=U) (fun _ ht=>crown_member_ground ht)]
  change _ ≤ U.card * R.k
  rw [←Finset.card_erase_add_one hz,Nat.add_mul,one_mul]
  omega

theorem matching_loss_v50 (R : Root F) (hs : R.k≤R.h+8) :
    5*(activeGround F).card^2 + crownRankSum F ≤
      (activeGround F).card*R.k + 5*crownRankSum (actualCrownV23 F) := by
  let U := activeGround F
  have hlocal : ∀ p∈U, 5*(impSuccV23 F p).card + freq F p ≤ R.k := by
    intro p hp
    have ha := mem_activeGround.mp hp
    have h1 := (root_matching_v24 R hs).2.1 p ha
    by_cases he : (impSuccV23 F p).Nonempty
    · obtain ⟨v,hv⟩ := he
      have hgap := root_imp_gap_v23 R ha (mem_impSucc_v23.mp hv).2
      have := root_cap R v
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.card_empty]
      simpa using root_cap R p
  have hr : crownRankSum (actualCrownV23 F)=∑ x∈U,freq (actualCrownV23 F) x :=
    crown_incidence_identity (fun _ hx => crown_member_ground (root_actual_crown_subset_v23 R hx))
  have hf : crownRankSum F=∑ x∈U,freq F x :=
    crown_incidence_identity (fun _ hx => crown_member_ground hx)
  have hd := Finset.sum_congr (s₁:=U) rfl (fun _ hx => root_crown_freq_v23 R hx)
  change _ = ∑ _x∈U,U.card at hd
  rw [Finset.sum_add_distrib,←hr,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,←pow_two] at hd
  have h := Finset.sum_le_sum hlocal
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←hf,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
  unfold U at *
  omega

theorem ten_small_arith_v50 (a b E N S D : ℕ)
    (hs : a+b+N=49) (hb : E+D≤a+4+S) (hn : N≤E)
    (ht : 3*a^2≤3*a+6*b+30*N+10*S)
    (hq : b^2+50*N≤70*E+70*S+b)
    (hl : 3*S≤D) (hl' : D≤8 → 5*S≤D) (h5 : 5≤D) : False := by
  have ha := integer_tangent_v49 a 14
  have ha' := integer_tangent_v49 a 15
  have hb' := integer_tangent_v49 b 26
  have hc := integer_tangent_v49 b 25
  have hd := integer_tangent_v49 b 22
  have hf := integer_tangent_v49 b 20
  have hg := integer_tangent_v49 b 21
  have hu := integer_tangent_v49 b 16
  have ht' : 51*b ≤ b^2+651 := by omega
  have h15 : a≤15 := by omega
  interval_cases a <;> norm_num at ht <;> omega

theorem root_ten_31_v50 (R : Root F) (hn : (activeGround F).card=10) : 31≤R.k := by
  by_contra! h
  have hk : R.k=30 := by have := root_ten_thirty_v49 R hn; omega
  have h5 : R.h+5≤R.k := by
    by_contra! he
    have := (ordinary_tight_v50 R (by omega)).1 hn
    omega
  let B := actualCrownV23 F
  obtain ⟨hb,_,hc,h100,hinc⟩ := ten_three_v49 R hn
  let S := 100-crownRankSum B
  let D := 300-crownRankSum F
  have hmin := min_loss_v50 R
  rw [hn] at hmin
  have hm : D≤8 → 5*S≤D := by
    intro h
    unfold D at h
    have hv := matching_loss_v50 R (by omega)
    rw [hn] at hv
    unfold S B D
    norm_num at hv
    omega
  have hr : crownRankSum B+S=100 := Nat.add_sub_of_le h100
  have htop : activeGround F ∈ B := Finset.mem_insert_self _ _
  have hcost := high_fee_bound_v49 R hn B hb hc hr htop
  have hq := root_quad_actual_v49 R hn B hb hc hr htop
  obtain ⟨hs,he,hle,ht⟩ := cut_triple_v49 R B hb
  dsimp only [B,S,D] at *
  exact ten_small_arith_v50 (crownTriplesV22 ((F.erase ∅) \ actualCrownV23 F)).card _ _ _ _ _ (by omega) (by omega) hle (by omega) hq
    (by omega) hm (by omega)
#print axioms root_ten_31_v50
end Frankl78
