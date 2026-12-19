import Frankl78.Thirteen77PentV53
import Frankl78.Thirteen77ScalarV53

/-! The final matching case on thirteen points. Use source-adjusted
incidences and the paired triple bound before counting five-sets. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3600000

theorem root_thirteen_38_v53 (R : Root F) (hn : (activeGround F).card=13)
    (hspan : R.k≤R.h+8) (hk : R.k=38) : False := by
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
  have hs' : L.card+C.card+N=62 := by
    dsimp only [L,C,N,G]
    omega
  have he' : E+4*S≤L.card+77 := by
    dsimp only [E,S,L,G]
    omega
  let H := actualResidualV25 F
  let d := ∑ A∈H,(A.card-5)
  let m := (H.filter (fun A=>13≤A.card+4)).card
  let Q := ∑ A∈H,∑ T∈C,quadCutV51 B T A
  have hd0 : d=E-N := matching_excess_eq_v51 F
  have h6 : (∑ A∈H,(A.card-6))+2*N=E+P := excess_six_eq_v51 F
  have ha : L.card≤20 := by
    have ht' : L.card^2≤L.card+2*C.card+10*N := ht
    have := integer_tangent_v49 L.card 20
    omega
  have hd : d+4*S≤15+2*L.card+C.card := by
    change N≤E at hle
    omega
  have hd' : d≤97 := by omega
  have hshort : ∀ T∈L,(∑ A∈H,
      (if A.card+5=(activeGround F).card ∧ A∪T∈actualCrownV23 F then 1 else 0 : ℕ)) ≤ S := by
    intro T ht'
    have h := thirteen_short_hits_v51 R hn hspan (Finset.mem_filter.mp (hL ht')).2
    unfold shortTripleHitV51 at h
    rw [hn]
    simpa only [show ∀ A : Finset α,A.card+5=13 ↔ A.card=8 from fun _=>by omega] using h
  have hp := matching_pair_v53 R hspan (by omega) (by omega) hL hshort
  dsimp only at hp
  rw [hn,hk] at hp
  have h1 : 1≤L.card → 7≤m+S := by unfold m H S;omega
  have h2 : 2≤L.card → 56≤5*m+8*S := by unfold m H S;omega
  have hm : 4*m≤d := by
    have h : (∑ A∈H,4*(if 13≤A.card+4 then 1 else 0)) ≤ ∑ A∈H,(A.card-5) := by
      apply Finset.sum_le_sum
      intro A _
      split <;> omega
    rw [←Finset.mul_sum,Finset.sum_boole,Nat.cast_id] at h
    exact h
  have hm' : 3*m+62≤d+P+L.card+C.card := by
    have h : (∑ A∈H,3*(if 13≤A.card+4 then 1 else 0)) ≤ ∑ A∈H,(A.card-6) := by
      apply Finset.sum_le_sum
      intro A _
      split <;> omega
    rw [←Finset.mul_sum,Finset.sum_boole,Nat.cast_id] at h
    unfold m
    omega
  have hcardH : H.card=63 := by
    have := actual_residual_card_v25 R
    have := R.size
    unfold H
    omega
  have heq : crownTriplesV22 H=L := by
    ext T
    by_cases h : T=∅ <;> simp [L,G,H,B,actualResidualV25,crownTriplesV22,h]
  have hq : ∀ i : ℕ, 2*(2*i+1)*4*C.card+(20*i-40)*S ≤
      5*L.card*C.card+2*13*(i*(i+1))+Q := by
    intro i
    have h : 8*H.card*C.card+2*(2*i+1)*4*C.card+(20*i-40)*S ≤
        (5*(4*(R.k-(activeGround F).card))+(5*(crownTriplesV22 H).card+4))*C.card+
        2*(activeGround F).card*(i*(i+1))+Q := source_quad_v53 R hspan (by omega) hC i
    rw [hcardH,hn,hk,heq,Nat.add_mul,Nat.add_mul] at h
    omega
  have hq' : Q≤30*d := by
    unfold Q d
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun A h=>thirteen_quad_column_v51 R hn hspan hC A (Finset.mem_sdiff.mp h).1
  have hmid := thirteen_mid_v53 L.card C.card d S m Q ha hd hd' hm h1 h2
    (fun i=>by
      have h := matching_triple_tangent_v51 R (by omega) (by omega) hspan hL
        (L:=41) (by omega) (actual_charge_column_thirteen_v51 R hn hspan hL) i
      rw [hn] at h
      exact h)
    hq hq' (fun M u h14 hhi hlo hu=>thirteen_mixed_quad_v53 R hn hspan hC M u h14 hhi hlo hu)
  apply thirteen_pent_close_v53 R hn hspan hk
  refine thirteen_pent_count_v53 L.card C.card d S m Q P hm' hd h1 hmid hq ?_
  intro M h20 hhi hlo
  have hu : Q≤M*(∑ A∈H,(A.card-6)) := by
    unfold Q
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun A h=>six_quad_thirteen_v51 R hn hspan hC h20 hhi hlo A (Finset.mem_sdiff.mp h).1
  have heq' : (∑ A∈H,(A.card-6))+62=d+P+L.card+C.card := by
    change N≤E at hle
    omega
  rw [←heq',Nat.mul_add,Nat.mul_comm M 62]
  omega
#print axioms root_thirteen_38_v53
end Frankl78
