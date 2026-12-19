import Frankl78.Thirteen75ScalarV51
import Frankl78.Thirteen75PentV51
import Frankl78.ThirteenSixV51

/-! On thirteen active points, the shared-union bound excludes every
triple. Four-set charges measured starting at rank six then force at least
41 five-sets, contradicting the weighted five-set estimate. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3000000

theorem excess_six_eq_v51 (F : Family α) :
    let G := (F.erase ∅) \ actualCrownV23 F
    (∑ A∈actualResidualV25 F,(A.card-6))+2*(G.filter (fun A=>5≤A.card)).card =
      (∑ A∈G,(A.card-4))+(G.filter (fun A=>A.card=5)).card := by
  let G := (F.erase ∅) \ actualCrownV23 F
  have he : G=(actualResidualV25 F).erase ∅ := by
    ext A
    simp [G,actualResidualV25,and_assoc,and_left_comm,and_comm]
  have heq : (∑ A∈actualResidualV25 F,(A.card-6)) = ∑ A∈G,(A.card-6) := by
    rw [he]
    by_cases h0 : (∅ : Finset α)∈actualResidualV25 F
    · simpa using (Finset.sum_erase_add _ (fun A : Finset α=>A.card-6) h0).symm
    · rw [Finset.erase_eq_of_not_mem h0]
  have hh : (∑ A∈G, ((A.card-6) + 2*(if 5≤A.card then 1 else 0))) =
      ∑ A∈G,((A.card-4)+(if A.card=5 then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro A _
    split_ifs <;> omega
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_boole,
    Finset.sum_boole,Nat.cast_id,Nat.cast_id,←heq] at hh
  exact hh

theorem root_thirteen_37_v51 (R : Root F) (hn : (activeGround F).card=13)
    (hspan : R.k≤R.h+8) (hk : R.k=37) : False := by
  let B := actualCrownV23 F
  let G := (F.erase ∅) \ B
  let C := G.filter (fun A=>A.card=4)
  have h9 : ∀ A∈B, 9≤A.card := by
    intro A hA
    have := crown_row_size_v30 R hspan hA
    omega
  have hb : B ⊆ F.erase ∅ := by
    intro A hA
    refine Finset.mem_erase.mpr ⟨?_,root_actual_crown_subset_v23 R hA⟩
    exact Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by have := h9 A hA; omega))
  have hcard : B.card = 14 := by rw [show B.card=_ from root_actual_crown_card_v23 R,hn]
  obtain ⟨hs,he,hle,ht⟩ := cut_triple_v49 R B hb
  have hz : (∑ A∈B,highFeeV49 A)=0 := by
    apply Finset.sum_eq_zero
    intro A ha
    have := h9 A ha
    unfold highFeeV49
    split <;> omega
  rw [hz,add_zero] at ht
  have hv := root_residual_sum_budget_v25 R hspan (fun _ => 0)
    (fun _ hx => by simpa using root_residual_column_cap_v25 R hspan hx)
  have hsum : crownRankSum (actualResidualV25 F)+crownRankSum B=crownRankSum F :=
    Finset.sum_sdiff (f:=Finset.card) (root_actual_crown_subset_v23 R)
  rw [hn] at hv
  have hcap : (∑ A∈G,(A.card-4)) ≤ 7*(G.filter (fun A=>5≤A.card)).card := by
    have hv : (∑ A∈G,(A.card-4)) ≤ ∑ A∈G, 7*(if 5≤A.card then 1 else 0) := by
      apply Finset.sum_le_sum
      intro A ha
      obtain ⟨hf,hb'⟩ := Finset.mem_sdiff.mp ha
      have hm' := actual_residual_rank_v50 R (A:=A)
        (Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hf).2,hb'⟩)
      split <;> omega
    rw [← Finset.mul_sum,Finset.sum_boole,Nat.cast_id] at hv
    exact hv
  have hC : ∀ T∈C,T∈F ∧ T.card=4 := by
    intro T ht'
    obtain ⟨hmem,h4⟩ := Finset.mem_filter.mp ht'
    exact ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hmem).1).2,h4⟩
  let L := crownTriplesV22 G
  have hL : L ⊆ crownTriplesV22 F := by
    intro T ht'
    obtain ⟨hmem,h3⟩ := Finset.mem_filter.mp ht'
    exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hmem).1).2,h3⟩
  let N := (G.filter (fun A=>5≤A.card)).card
  let E := ∑ A∈G,(A.card-4)
  let P := (G.filter (fun A=>A.card=5)).card
  let S := (crownPairsActualV24 F).card
  have hs' : L.card+C.card+N=60 := by
    dsimp only [L,C,N,G]
    omega
  have he' : E+4*S≤L.card+72 := by
    dsimp only [E,S,L,G]
    omega
  have hresult : L.card=0 ∧ 2*C.card+(E-N)≤44 ∧ E-N≤22 ∧
      ((S=0 ∧ C.card≤10) ∨ (S=1 ∧ C.card≤12) ∨ (S=2 ∧ C.card≤13) ∨ (S=3 ∧ C.card≤10)) := by
    refine thirteen_75_numeric_v51 _ _ _ _ _ hs' he' hle hcap ht ?_ ?_ ?_ ?_
    · intro i
      have htr := matching_triple_tangent_v51 R (by omega) (by omega) hspan hL
        (L:=43) (by omega) (actual_charge_column_thirteen_v51 R hn hspan hL) i
      rw [hn,matching_excess_eq_v51] at htr
      exact htr
    · have htr := thirteen_shared_total_v51 R hn hspan hL
      rw [hk,matching_excess_eq_v51] at htr
      exact htr
    · intro i
      have hq := matching_quad_tangent_v51 R (by omega) (by omega) hspan hC (L:=4) (J:=0)
        (by omega) (p:=1) (M:=30)
        (fun A ha=>by rw [one_mul]; exact thirteen_quad_column_v51 R hn hspan hC A ha) i
      rw [hn,matching_excess_eq_v51] at hq
      exact hq
    · intro M h14 hhi hlo i
      have hq := matching_quad_tangent_v51 R (by omega) (by omega) hspan hC (L:=4) (J:=0)
        (by omega) (p:=1) (M:=M)
        (fun A ha=>by rw [one_mul]; exact sparse_quad_thirteen_v51 R hn hspan hC h14 hhi hlo A ha) i
      rw [hn,matching_excess_eq_v51] at hq
      exact hq
  have h6 : (∑ A∈actualResidualV25 F,(A.card-6))+2*N=E+P := excess_six_eq_v51 F
  have hp : 41≤P := by
    refine thirteen_pent_count_v51 C.card N E S P (by omega) (by omega) (by omega) (by omega)
      hresult.2.2.2 ?_
    intro M hm hhi hlo i
    have hq := six_quad_tangent_v51 R (by omega) (by omega) hspan hC (L:=4) (J:=0)
      (by omega) (p:=1) (M:=M)
      (fun A ha=>by rw [one_mul]; exact six_quad_thirteen_v51 R hn hspan hC hm hhi hlo A ha) i
    change 1*(4*C.card+2*(2*i+1)*4*C.card) ≤
      1*((0+5*L.card)*C.card+2*(activeGround F).card*(i*(i+1)))+
      M*(∑ A∈actualResidualV25 F,(A.card-6)) at hq
    rw [hn,hresult.1,show (∑ A∈actualResidualV25 F,(A.card-6))=E+P-2*N by omega] at hq
    exact hq
  apply thirteen_pent_75_v51 R hn hk hspan
  change 2*(L.card+C.card)+(E-N)≤44 ∧ E-N≤22 ∧ 41≤P
  omega

#print axioms root_thirteen_37_v51
end Frankl78
