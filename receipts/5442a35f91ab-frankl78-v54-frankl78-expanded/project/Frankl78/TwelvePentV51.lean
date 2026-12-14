import Frankl78.HighCostV51
import Frankl78.TwelveSharedV51

namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2000000

theorem twelve_pent_v51 (R : Root F) (hn : (activeGround F).card=12)
    (hspan : R.k≤R.h+8)
    (hh : let G := (F.erase ∅) \ actualCrownV23 F
          let N := (G.filter (fun A=>5≤A.card)).card
          let E := ∑ A∈G,(A.card-4)
          (crownPairsActualV24 F).card=0 ∧
          (crownTriplesV22 G).card+(G.filter (fun A=>A.card=4)).card≤14 ∧
          E-N≤11 ∧ E+38≤2*N) : False := by
  let G := (F.erase ∅) \ actualCrownV23 F
  let C := G.filter (fun A=>A.card=5)
  let H := actualResidualV25 F
  let N := (G.filter (fun A=>5≤A.card)).card
  let E := ∑ A∈G,(A.card-4)
  obtain ⟨h0,hh⟩ := hh
  change (crownTriplesV22 G).card+(G.filter (fun A=>A.card=4)).card≤14 ∧
    E-N≤11 ∧ E+38≤2*N at hh
  have hsmall : (pentSmallV51 H).card≤14 := by
    have hsub : pentSmallV51 H⊆crownTriplesV22 G ∪ G.filter (fun A=>A.card=4) := by
      intro A ha
      obtain ⟨hf,h3⟩ := Finset.mem_filter.mp ha
      obtain ⟨hm,hb⟩ := Finset.mem_sdiff.mp hf
      have hg : A∈G := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
        ⟨by intro he;rw [he,Finset.card_empty] at h3;omega,hm⟩,hb⟩
      rcases h3 with h|h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hg,h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hg,h⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans hh.1)
  have hc : 38≤C.card := by
    have h : (∑ A∈G, 2*(if 5≤A.card then 1 else 0)) ≤
        ∑ A∈G, ((A.card-4)+(if A.card=5 then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro A _
      split_ifs <;> omega
    rw [←Finset.mul_sum,Finset.sum_boole,Finset.sum_add_distrib,Finset.sum_boole,
      Nat.cast_id,Nat.cast_id] at h
    change 2*N≤E+C.card at h
    omega
  have hs : ∀ T∈C,T∈F ∧ T.card=5 := by
    intro T ht
    obtain ⟨hm,h5⟩ := Finset.mem_filter.mp ht
    exact ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hm).1).2,h5⟩
  have hcut := twelve_full_cut_v51 R hn hspan h0
  have hf : ∀ x∈activeGround F,freq H x ≤ R.k-12 := by
    intro x hx
    have := root_residual_column_cap_v25 R hspan hx
    unfold H
    omega
  have hw := pent_double_sum_v51 R hcut
    (fun _ ha _ hd he=>actual_crown_upward_v50 R hspan ha hd he) hs hf 15
  have hcard : H.card+12=2*R.k := by
    have := actual_residual_card_v25 R
    have := R.size
    unfold H
    omega
  have hq : 2*(∑ A∈H,∑ T∈C,pentCutV51 (actualCrownV23 F) T A) ≤ (4*C.card+5)*11 := by
    have hsum : 2*(∑ A∈H,∑ T∈C,pentCutV51 (actualCrownV23 F) T A) ≤
        (4*C.card+5)*(∑ A∈H,(A.card-5)) := by
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro A ha
      exact high_cost_v51 (F:=F) (B:=actualCrownV23 F) (v:=pentCutV51) (w:=4)
        (fun X h=>by have := hcut X h;omega) hs (fun _ _=>rfl) A (Finset.mem_sdiff.mp ha).1
        2 (4*C.card+5) 5 (by rw [hn];norm_num;omega) (by rw [hn];norm_num;omega)
    apply hsum.trans
    apply Nat.mul_le_mul_left
    rw [show (∑ A∈H,(A.card-5))=E-N from matching_excess_eq_v51 F]
    exact hh.2.1
  have hk := R.kBound
  have hk' := root_k_ge_32_v50 R
  have hcap := Nat.mul_le_mul_right C.card
    (show 25*(R.k-12)+4*(pentSmallV51 H).card+3 ≤ 9*H.card+133 by omega)
  rw [Nat.add_mul (9*H.card)] at hcap
  change 9*H.card*C.card+2*(2*15+1)*5*C.card ≤
    (25*(R.k-12)+4*(pentSmallV51 H).card+3)*C.card+2*(activeGround F).card*(15*(15+1))+
    (∑ A∈H,∑ T∈C,pentCutV51 (actualCrownV23 F) T A) at hw
  rw [hn] at hw
  omega

#print axioms twelve_pent_v51
end Frankl78
