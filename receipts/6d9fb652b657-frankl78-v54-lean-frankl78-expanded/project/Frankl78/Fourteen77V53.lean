import Frankl78.FourteenCostsV53
import Frankl78.FourteenNoTripleV53
import Frankl78.FourteenSquareScalarV53

/-! On fourteen points a matching crown has no residual triples.
Applying the five-set and four-set inequalities together then contradicts
the rank budget, for both 75 and 77 family members. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3600000

theorem root_fourteen_matching_v53 (R : Root F) (hn : (activeGround F).card=14)
    (hspan : R.k≤R.h+8) (hk : R.k=37 ∨ R.k=38) : False := by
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
  have hcard : B.card = 15 := by rw [show B.card=_ from root_actual_crown_card_v23 R,hn]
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
  have hs' : L.card+C.card+N+15=2*R.k := by
    dsimp only [L,C,N,G]
    omega
  have he' : E+4*S+136≤L.card+6*R.k := by
    dsimp only [E,S,L,G]
    omega
  let H := actualResidualV25 F
  let d := ∑ A∈H,(A.card-5)
  let m := (H.filter (fun A=>14≤A.card+4)).card
  let Q := ∑ A∈H,∑ T∈C,quadCutV51 B T A
  have hd0 : d=E-N := matching_excess_eq_v51 F
  have h6 : (∑ A∈H,(A.card-6))+2*N=E+P := excess_six_eq_v51 F
  have ha : L.card≤20 := by
    have ht' : L.card^2≤L.card+2*C.card+10*N := ht
    have := integer_tangent_v49 L.card 20
    omega
  have hd : d+4*S≤31+2*L.card+C.card := by
    change N≤E at hle
    omega
  have hd' : d≤112 := by omega
  have hshort : ∀ T∈L,(∑ A∈H,
      (if A.card+5=(activeGround F).card ∧ A∪T∈actualCrownV23 F then 1 else 0 : ℕ)) ≤ S := by
    intro T ht'
    obtain ⟨hF,h3⟩ := Finset.mem_filter.mp (hL ht')
    exact fourteen_short_hits_v53 R hn hspan hF h3
  have hp := matching_pair_v53 R hspan (by omega) (by omega) hL hshort
  dsimp only at hp
  rw [hn] at hp
  have h1 : 1≤L.card → 9≤m+S := by unfold m H S;omega
  have h2 : 2≤L.card → 66≤5*m+8*S := by unfold m H S;omega
  have hm : 5*m≤d := by
    have h : (∑ A∈H,5*(if 14≤A.card+4 then 1 else 0)) ≤ ∑ A∈H,(A.card-5) := by
      apply Finset.sum_le_sum
      intro A _
      split <;> omega
    rw [←Finset.mul_sum,Finset.sum_boole,Nat.cast_id] at h
    exact h
  have hcardH : H.card+14=2*R.k := by
    have := actual_residual_card_v25 R
    have := R.size
    unfold H
    omega
  have heq : crownTriplesV22 H=L := by
    ext T
    by_cases h : T=∅ <;> simp [L,G,H,B,actualResidualV25,crownTriplesV22,h]
  have hq : ∀ i : ℕ, 12*C.card+2*(2*i+1)*4*C.card+(20*i-40)*S ≤
      5*L.card*C.card+2*14*(i*(i+1))+Q := by
    intro i
    have h : 8*H.card*C.card+2*(2*i+1)*4*C.card+(20*i-40)*S ≤
        (5*(4*(R.k-(activeGround F).card))+(5*(crownTriplesV22 H).card+4))*C.card+
        2*(activeGround F).card*(i*(i+1))+Q := source_quad_v53 R hspan (by omega) hC i
    rw [hn,heq,Nat.add_mul,Nat.add_mul] at h
    have hg := Nat.mul_le_mul_right C.card (show 12+(5*(4*(R.k-14))+4)≤8*H.card by omega)
    rw [Nat.add_mul, Nat.add_mul] at hg
    omega
  have hq' : Q≤26*d := by
    unfold Q d
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun A h=>fourteen_quad_column_v53 R hn hspan hC A (Finset.mem_sdiff.mp h).1
  have hmid := fourteen_no_triple_v53 L.card C.card d S m Q ha hd hd' hm h1 h2
    (fun i=>by
      have h := matching_triple_tangent_v51 R (by omega) (by omega) hspan hL
        (L:=51) (by omega) (actual_charge_column_fourteen_v53 R hn hspan hL) i
      rw [hn] at h
      exact h)
    hq hq' (fun K hk htop=>fourteen_mixed_quad_v53 R hn hspan hC K hk htop)
  let D := G.filter (fun A=>A.card=5)
  let e := ∑ A∈H,(A.card-6)
  let W := ∑ A∈H,∑ T∈D,pentCutV51 B T A
  have hD : ∀ T∈D,T∈F ∧ T.card=5 := by
    intro T ht'
    obtain ⟨hmem,h5⟩ := Finset.mem_filter.mp ht'
    exact ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hmem).1).2,h5⟩
  have he1 : e+4*S≤31+C.card := by
    have h : e≤d := Finset.sum_le_sum fun _ _=>by omega
    omega
  have he2 : e+30+4*S≤P+2*C.card := by
    unfold e; omega
  have ht0 : (crownTriplesV22 H).card=0 := by rw [heq,hmid.1]
  have hsmall : (pentSmallV51 H).card≤C.card := by
    apply Finset.card_le_card
    intro A ha
    obtain ⟨hf,h3⟩ := Finset.mem_filter.mp ha
    have h4 : A.card=4 := by
      rcases h3 with h|h
      · have hp : A∈crownTriplesV22 H := Finset.mem_filter.mpr ⟨hf,h⟩
        have := Finset.card_pos.mpr ⟨A,hp⟩
        omega
      exact h
    obtain ⟨hm,hb⟩ := Finset.mem_sdiff.mp hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
      ⟨by intro he;rw [he,Finset.card_empty] at h4;omega,hm⟩,hb⟩,h4⟩
  refine fourteen_square_v53 C.card P e S Q W hmid.2 he1 he2 (by omega) ?_ ?_ ?_
    (fun i=>pq_estimate_v53 R hspan hn hk hD hC ht0 hsmall i)
  · intro i
    have h := hq i
    rw [hmid.1] at h
    simpa using h
  · intro M h18 hhi hlo
    unfold Q e
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun A h=>six_quad_fourteen_v53 R hn hspan hC h18 hhi hlo A
      (Finset.mem_sdiff.mp h).1
  · unfold W e
    rw [Finset.mul_sum,Finset.mul_sum]
    have hhi : 4*D.card+5≤max (81+48*min 3 S) (4*P+5) := le_max_right _ _
    exact Finset.sum_le_sum fun A h=>fourteen_pent_column_v53 R hn hspan hD
      (by omega) hhi (le_max_left _ _) A (Finset.mem_sdiff.mp h).1
#print axioms root_fourteen_matching_v53
end Frankl78
