import Frankl78.MatchingTangentsV51
import Frankl78.TwelveTripleV51
import Frankl78.TwelveQuadV51

namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 5000000

theorem twelve_double_numeric_v51 (k a b N E S x y : ℕ) (hk : k≤38)
    (hcase : (k≤35 ∧ x=37 ∧ y=0) ∨ (2≤S ∧ x=31 ∧ y=12))
    (hs : a+b+N+13=2*k) (he : E+92+4*S≤a+4*k) (hle : N≤E) (hcap : E≤6*N)
    (ht : a^2≤a+2*b+10*N)
    (hc : ∀ i : ℕ, 3*(x*a+5*(2*i+1)*3*a) ≤
      3*(5*12*(i*(i+1)))+2*(max 12 (a+6)*(E-N)))
    (hq : ∀ i : ℕ, 1*(0*b+2*(2*i+1)*4*b) ≤
      1*((y+5*a)*b+2*12*(i*(i+1)))+41*(E-N)) : False := by
  have ha := integer_tangent_v49 a 19
  have h1 : a≤21 := by omega
  have h31 : 31≤x := by omega
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2 := hc 2
  have hc3 := hc 3
  have h10 : a≤10 := by
    by_cases h : a≤10
    · exact h
    rw [max_eq_right (by omega)] at hc3
    have h2 := Nat.mul_le_mul_left (a+6) (show E-N≤60 by omega)
    have hm := Nat.mul_le_mul_right a h31
    omega
  have h3 := hq 3
  have h7 := hq 7
  have h11 := hq 11
  clear hc hq
  rcases hcase with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩ <;>
    interval_cases a <;> norm_num at hc0 hc1 hc2 hc3 h3 h7 h11 <;> omega

#print axioms twelve_double_numeric_v51

theorem root_twelve_double_v51 (R : Root F) (hn : (activeGround F).card=12)
    (hspan : R.k≤R.h+8) (hcases : R.k≤35 ∨ 2≤(crownPairsActualV24 F).card) : False := by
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
  have hcard : B.card = 13 := by rw [show B.card=_ from root_actual_crown_card_v23 R,hn]
  obtain ⟨hs,he,hle,ht⟩ := cut_triple_v49 R B hb
  have hz : (∑ A∈B,highFeeV49 A)=0 := by
    apply Finset.sum_eq_zero
    intro A ha
    have := h9 A ha
    unfold highFeeV49
    split <;> omega
  rw [hz,add_zero] at ht
  have hi := root_residual_sum_budget_v25 R hspan (fun _ => 0)
    (fun _ hx => by simpa using root_residual_column_cap_v25 R hspan hx)
  have hsum : crownRankSum (actualResidualV25 F)+crownRankSum B=crownRankSum F :=
    Finset.sum_sdiff (f:=Finset.card) (root_actual_crown_subset_v23 R)
  rw [hn] at hi
  have hk := root_k_ge_32_v50 R
  have hd : (∑ A∈G,(A.card-5)) =
      (∑ A∈G,(A.card-4))-(G.filter (fun A=>5≤A.card)).card := by
    have hh : (∑ A∈G, ((A.card-5) + (if 5≤A.card then 1 else 0))) =
        ∑ A∈G,(A.card-4) := by
      apply Finset.sum_congr rfl
      intro A _
      split <;> omega
    rw [Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id] at hh
    omega
  have hcap : (∑ A∈G,(A.card-4)) ≤ 6*(G.filter (fun A=>5≤A.card)).card := by
    have hv : (∑ A∈G,(A.card-4)) ≤ ∑ A∈G, 6*(if 5≤A.card then 1 else 0) := by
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
  let S := (crownPairsActualV24 F).card
  have hL : L ⊆ crownTriplesV22 F := by
    intro T ht'
    obtain ⟨hmem,h3⟩ := Finset.mem_filter.mp ht'
    exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hmem).1).2,h3⟩
  have hkb := R.kBound
  obtain ⟨x,y,hcase,hLbound,hJ⟩ : ∃ x y : ℕ,
      ((R.k≤35 ∧ x=37 ∧ y=0) ∨ (2≤S ∧ x=31 ∧ y=12)) ∧
      x+13+2*R.k≤10*(activeGround F).card ∧ 0+4+4*R.k≤12*(activeGround F).card+y := by
    rcases hcases with h|h
    · exact ⟨37,0,Or.inl ⟨h,rfl,rfl⟩,by omega,by omega⟩
    · exact ⟨31,12,Or.inr ⟨h,rfl,rfl⟩,by omega,by omega⟩
  refine twelve_double_numeric_v51 R.k _ _ _ _ _ x y R.kBound hcase
    (by omega) (by unfold S; omega) hle hcap ht ?_ ?_
  · intro i
    have htr := matching_triple_tangent_v51 R (by omega) (by omega) hspan hL hLbound
      (actual_charge_column_twelve_v51 R hn hspan hL) i
    rw [hn,matching_excess_eq_v51] at htr
    exact htr
  · intro i
    have hq := matching_quad_tangent_v51 R (by omega) (by omega) hspan hC hJ
      (p:=1) (M:=41) (fun A ha=>by rw [one_mul]; exact twelve_quad_column_v51 R hn hspan hC A ha) i
    rw [hn,matching_excess_eq_v51] at hq
    exact hq

theorem root_twelve_35_v51 (R : Root F) (hn : (activeGround F).card=12)
    (hspan : R.k≤R.h+8) (hk : R.k≤35) : False :=
  root_twelve_double_v51 R hn hspan (Or.inl hk)

#print axioms root_twelve_double_v51
#print axioms root_twelve_35_v51
end Frankl78
