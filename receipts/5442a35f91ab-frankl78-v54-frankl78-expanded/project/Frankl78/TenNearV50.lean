import Frankl78.TenSmallV50
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 4000000

theorem mid_near_v50 (R : Root F) (hn : (activeGround F).card=10)
    (B : Family α) (hb : B⊆F.erase ∅) (hc : B.card=11) (hr : crownRankSum B=99)
    (htop : activeGround F∈B)
    (hle : let G := (F.erase ∅) \ B
           (∑ A∈G,(A.card-4))≤(G.filter (fun A => 5≤A.card)).card) :
    (F.filter (fun T => 6≤T.card ∧ T.card≤8)).card≤1 := by
  let U := activeGround F
  let G := (F.erase ∅) \ B
  let D := B.erase U
  have hbc : D.card + 1 = B.card := Finset.card_erase_add_one htop
  have hbr : (∑ A∈D,A.card) + U.card = crownRankSum B :=
    Finset.sum_erase_add B Finset.card htop
  have hu : U.card=10 := hn
  have hh : (∑ A∈D, (A.card+(if A.card≤8 then 1 else 0 : Nat))) ≤ ∑ _A∈D,(9:Nat) := by
    apply Finset.sum_le_sum
    intro A ha
    obtain ⟨hne,hA⟩ := Finset.mem_erase.mp ha
    have hsub : A⊆U := crown_member_ground (Finset.mem_erase.mp (hb hA)).2
    have hlt : A.card<U.card := Finset.card_lt_card ⟨hsub,fun h => hne (Finset.Subset.antisymm hsub h)⟩
    split <;> omega
  rw [Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hh
  have he : (∑ A∈G, ((if 5≤A.card then 1 else 0 : Nat)+(if 6≤A.card then 1 else 0))) ≤
      ∑ A∈G,(A.card-4) := by
    apply Finset.sum_le_sum
    intro A _
    split_ifs <;> omega
  simp only [Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id] at he
  change (∑ A∈G,(A.card-4))≤(G.filter (fun A => 5≤A.card)).card at hle
  have hsub : F.filter (fun T => 6≤T.card ∧ T.card≤8) ⊆
      (G.filter (fun T => 6≤T.card)) ∪ (D.filter (fun T => T.card≤8)) := by
    intro A ha
    obtain ⟨hA,h6,h8⟩ := Finset.mem_filter.mp ha
    by_cases hm : A∈B
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨by intro h;rw [h] at h8;omega,hm⟩,h8⟩)
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_erase.mpr ⟨by intro h;rw [h,Finset.card_empty] at h6;omega,hA⟩,hm⟩,h6⟩)
  have hi := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

theorem ten_31_arith_v50 (a b E N S D : ℕ)
    (hs : a+b+N=51) (hb : E+D≤a+6+S) (hn : N≤E)
    (ht : 3*a^2≤3*a+6*b+30*N+10*S)
    (hq : b^2+50*N≤70*E+70*S+b)
    (hl : 3*S≤D) (hl' : D≤8 → 5*S≤D) (h5 : 5≤D) : S=1 ∧ E=N ∧ 16≤b := by
  have ha := integer_tangent_v49 a 14
  have ha' := integer_tangent_v49 a 15
  have hb' := integer_tangent_v49 b 26
  have hc := integer_tangent_v49 b 25
  have hd := integer_tangent_v49 b 22
  have hf := integer_tangent_v49 b 20
  have hg := integer_tangent_v49 b 21
  have hu := integer_tangent_v49 b 16
  have ht' : 51*b ≤ b^2+651 := by omega
  have h17 : a≤17 := by omega
  have h13 : 12≤a := by omega
  interval_cases a <;> norm_num at ht <;> omega

theorem root_ten_32_v50 (R : Root F) (hn : (activeGround F).card=10) : 32≤R.k := by
  by_contra! h
  have hk : R.k=31 := by have := root_ten_31_v50 R hn; omega
  have h5 : R.h+5≤R.k := by
    by_contra! he
    have := (ordinary_tight_v50 R (by omega)).1 hn
    omega
  let B := actualCrownV23 F
  obtain ⟨hb,_,hc,h100,hinc⟩ := ten_three_v49 R hn
  let S := 100-crownRankSum B
  let D := 310-crownRankSum F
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
  obtain ⟨h1,h2,h3⟩ := ten_31_arith_v50 (crownTriplesV22 ((F.erase ∅) \ actualCrownV23 F)).card _ _ _ _ _ (by omega) (by omega) hle (by omega) hq
    (by omega) hm (by omega)
  have hmid := mid_near_v50 R hn _ hb hc (by omega) htop h2.le
  have hgf : ((F.erase ∅) \ actualCrownV23 F) ⊆ F :=
    Finset.Subset.trans Finset.sdiff_subset (Finset.erase_subset _ _)
  have := root_quad_diameter_v49 R hn hgf hmid
  omega
#print axioms root_ten_32_v50
end Frankl78
