import Frankl78.TenTransferV49
import Frankl78.QuadDiameterV49
namespace Frankl78
set_option maxHeartbeats 3000000
variable {α : Type*} [DecidableEq α] {F : Family α}

theorem ten_eq_v49 (S a b N E : Nat)
    (hs : a+b+N=47) (he : 5*E+8*S≤5*a+10) (hn : N≤E)
    (ht : 3*a^2≤3*a+6*b+30*N+10*S)
    (hq : b^2+50*N ≤70*E+70*S+b) : S=0 ∧ 16≤b ∧ E≤N+1 := by
  have ha := integer_tangent_v49 a 14
  have ha' := integer_tangent_v49 a 13
  have hb := integer_tangent_v49 b 26
  have hc := integer_tangent_v49 b 25
  have hd := integer_tangent_v49 b 20
  have hf := integer_tangent_v49 b 21
  have hg := integer_tangent_v49 b 23
  have hb' : 51*b ≤ b^2+651 := by omega
  have ha1 : 13≤a := by omega
  have ha2 : a≤14 := by
    by_contra! h
    have h' := Nat.mul_le_mul_right a h
    rw [←pow_two] at h'
    omega
  by_cases h : a=14 <;> omega

theorem mid_count_v49 (R : Root F) (hn : (activeGround F).card=10)
    (B : Family α) (hb : B⊆F.erase ∅) (hc : B.card=11) (hr : crownRankSum B=100)
    (htop : activeGround F∈B)
    (hle : let G := (F.erase ∅) \ B
           (∑ A∈G,(A.card-4))≤(G.filter (fun A => 5≤A.card)).card+1) :
    (F.filter (fun T => 6≤T.card ∧ T.card≤8)).card≤1 := by
  let U := activeGround F
  let G := (F.erase ∅) \ B
  have hu : U.card=10 := hn
  have hbc : (B.erase U).card + 1 = B.card := Finset.card_erase_add_one htop
  have hbr : (∑ A∈B.erase U,A.card) + U.card = crownRankSum B :=
    Finset.sum_erase_add B Finset.card htop
  have hh : ∀ A∈B.erase U,A.card≤9 := by
    intro A ha
    obtain ⟨hne,hA⟩ := Finset.mem_erase.mp ha
    have hsub : A⊆U := crown_member_ground (Finset.mem_erase.mp (hb hA)).2
    have hlt : A.card<U.card := Finset.card_lt_card ⟨hsub,fun h => hne (Finset.Subset.antisymm hsub h)⟩
    omega
  have hsub : F.filter (fun T => 6≤T.card ∧ T.card≤8) ⊆ G.filter (fun T => 6≤T.card) := by
    intro A ha
    obtain ⟨hA,h6,h8⟩ := Finset.mem_filter.mp ha
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨?_,hA⟩,?_⟩,h6⟩
    · intro he; rw [he,Finset.card_empty] at h6; omega
    · intro hm
      have ha' : A∈B.erase U := Finset.mem_erase.mpr ⟨by intro he; rw [he] at h8; omega,hm⟩
      have hlt : (∑ A∈B.erase U,A.card) < ∑ _A∈B.erase U,(9:Nat) :=
        Finset.sum_lt_sum hh ⟨A,ha',by omega⟩
      rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hlt
      omega
  have he : (∑ A∈G, ((if 5≤A.card then 1 else 0 : Nat)+(if 6≤A.card then 1 else 0))) ≤
      ∑ A∈G,(A.card-4) := by
    apply Finset.sum_le_sum
    intro A _
    split_ifs <;> omega
  simp only [Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id] at he
  have h1 := Finset.card_le_card hsub
  change (∑ A∈G,(A.card-4))≤(G.filter (fun A => 5≤A.card)).card+1 at hle
  omega

theorem root_ten_thirty_v49 (R : Root F) (hn : (activeGround F).card=10) : 30≤R.k := by
  by_contra! h
  have hk : R.k=29 := by have := root_ten_k_v49 R hn; omega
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
  let G := (F.erase ∅) \ B
  obtain ⟨hzero,h16,hE⟩ := ten_eq_v49 S (crownTriplesV22 ((F.erase ∅) \ B)).card _ _ _
    (by omega) (by omega) hle (by omega) hq
  have hmid := mid_count_v49 R hn B hb hc (by omega) htop hE
  have hgf : G⊆F := Finset.Subset.trans Finset.sdiff_subset (Finset.erase_subset _ _)
  have h15 := root_quad_diameter_v49 R hn hgf hmid
  exact (by decide : ¬(16:Nat)≤15) (h16.trans h15)
#print axioms root_ten_thirty_v49
end Frankl78
