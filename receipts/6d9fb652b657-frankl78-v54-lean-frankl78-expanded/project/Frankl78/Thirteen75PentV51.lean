import Frankl78.ThirteenPentStrongV51
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2500000

theorem thirteen_pent_75_v51 (R : Root F) (hn : (activeGround F).card=13)
    (hk : R.k=37) (hspan : R.k≤R.h+8)
    (hh : let G := (F.erase ∅) \ actualCrownV23 F
          let N := (G.filter (fun A=>5≤A.card)).card
          let E := ∑ A∈G,(A.card-4)
          2*((crownTriplesV22 G).card+(G.filter (fun A=>A.card=4)).card)+(E-N)≤44 ∧
          E-N≤22 ∧ 41≤(G.filter (fun A=>A.card=5)).card) : False := by
  let G := (F.erase ∅) \ actualCrownV23 F
  let C := G.filter (fun A=>A.card=5)
  let H := actualResidualV25 F
  let N := (G.filter (fun A=>5≤A.card)).card
  let E := ∑ A∈G,(A.card-4)
  change 2*((crownTriplesV22 G).card+(G.filter (fun A=>A.card=4)).card)+(E-N)≤44 ∧
    E-N≤22 ∧ 41≤(G.filter (fun A=>A.card=5)).card at hh
  have hsmall : 2*(pentSmallV51 H).card+(E-N)≤44 := by
    have hsub : pentSmallV51 H⊆crownTriplesV22 G ∪ G.filter (fun A=>A.card=4) := by
      intro A ha
      obtain ⟨hf,h3⟩ := Finset.mem_filter.mp ha
      obtain ⟨hm,hb⟩ := Finset.mem_sdiff.mp hf
      have hg : A∈G := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
        ⟨by intro he;rw [he,Finset.card_empty] at h3;omega,hm⟩,hb⟩
      rcases h3 with h|h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hg,h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hg,h⟩)
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  have hc : 41≤C.card := hh.2.2
  have hs : ∀ T∈C,T∈F ∧ T.card=5 := by
    intro T ht
    obtain ⟨hm,h5⟩ := Finset.mem_filter.mp ht
    exact ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hm).1).2,h5⟩
  have hcut : ∀ A∈actualCrownV23 F,11≤A.card := by
    intro A ha
    have := crown_row_size_v30 R hspan ha
    omega
  have hf : ∀ x∈activeGround F,freq H x ≤ 24 := by
    intro x hx
    have := root_residual_column_cap_v25 R hspan hx
    unfold H
    omega
  have hw := pent_double_sum_v51 R hcut
    (fun _ ha _ hd he=>actual_crown_upward_v50 R hspan ha hd he) hs hf 14
  have hcard : H.card=61 := by
    have := actual_residual_card_v25 R
    have := R.size
    unfold H
    omega
  have hq : 2*(∑ A∈H,∑ T∈C,pentCutV51 (actualCrownV23 F) T A) ≤ (4*C.card+30)*(E-N) := by
    have hsum : 2*(∑ A∈H,∑ T∈C,pentCutV51 (actualCrownV23 F) T A) ≤
        (4*C.card+30)*(∑ A∈H,(A.card-5)) := by
      rw [Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_le_sum (fun A ha=>sparse_pent_column_v51 R hn hspan hs (by omega) A
        (Finset.mem_sdiff.mp ha).1)
    apply hsum.trans
    apply Nat.mul_le_mul_left
    rw [show (∑ A∈H,(A.card-5))=E-N from matching_excess_eq_v51 F]
  have hcap := Nat.mul_le_mul_right C.card
    (show 8*(pentSmallV51 H).card+4*(E-N) ≤ 176 by omega)
  change 9*H.card*C.card+2*(2*14+1)*5*C.card ≤
    (25*24+4*(pentSmallV51 H).card+3)*C.card+2*(activeGround F).card*(14*(14+1))+
    (∑ A∈H,∑ T∈C,pentCutV51 (actualCrownV23 F) T A) at hw
  rw [hcard,hn,Nat.add_mul (25*24+_),Nat.add_mul (25*24), Nat.mul_assoc 4] at hw
  rw [Nat.add_mul,Nat.mul_assoc 8,Nat.mul_assoc 4] at hcap
  rw [Nat.add_mul,Nat.mul_assoc 4,Nat.mul_comm C.card (E-N)] at hq
  omega

#print axioms thirteen_pent_75_v51
end Frankl78
