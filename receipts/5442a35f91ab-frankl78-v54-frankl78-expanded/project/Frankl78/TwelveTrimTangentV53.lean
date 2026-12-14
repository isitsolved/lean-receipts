import Frankl78.TwelveTrimColumnsV53
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2000000

theorem trim12_quad_tangent_v53 (R : Root F) (hn : (activeGround F).card=12)
    (hk0 : R.k=37) {C : Family α} (hs : ∀ T∈C,T∈F ∧ T.card=4) (i : ℕ) :
    let G := (F.erase ∅) \ twelveTrimCrownV53 F
    let a := (crownTriplesV22 G).card
    let N := (G.filter (fun A=>5≤A.card)).card
    let S := (twelveTenRowsV53 F).card
    let t := (twelveShortRowsV53 F).card
    2*(2*(2*i+1)*4*C.card) ≤ 2*((8+12*t+5*a)*C.card+24*(i*(i+1)))+
      ((max 70 (40+21*S))*(∑ A∈G,(A.card-5))) := by
  let G := (F.erase ∅) \ twelveTrimCrownV53 F
  let H := twelveTrimResidualV53 F
  let S := (twelveTenRowsV53 F).card
  let t := (twelveShortRowsV53 F).card
  have h9 : ∀ A∈twelveTrimCrownV53 F, 9≤A.card := fun _ ha=>Nat.le_trans (by decide : 9≤10) (Finset.mem_filter.mp ha).2
  have hf : ∀ x∈activeGround F, freq H x ≤ R.k-12+t := by
    intro x hx
    have := twelveTrim_freq_v53 R hn hx
    unfold H t
    omega
  have hw := quad_double_sum_v51 R h9
    (fun _ ha _ hd he=>twelveTrim_upward_v53 R hn ha hd he) hs hf i
  have he : G=H.erase ∅ := by
    ext A
    simp [G,H,twelveTrimResidualV53,and_assoc,and_left_comm,and_comm]
  have ht : crownTriplesV22 H=crownTriplesV22 G := by
    rw [he]
    ext T
    by_cases h : T=∅ <;> simp [crownTriplesV22,h]
  have hn5 : H.filter (fun A=>5≤A.card)=G.filter (fun A=>5≤A.card) := by
    rw [he]
    ext T
    by_cases h : T=∅ <;> simp [h]
  have heq : (∑ A∈H,(A.card-5)) = ∑ A∈G,(A.card-5) := by
    rw [he]
    by_cases h0 : (∅ : Finset α)∈H
    · simpa using (Finset.sum_erase_add _ (fun A : Finset α=>A.card-5) h0).symm
    · rw [Finset.erase_eq_of_not_mem h0]
  have hq : 2*(∑ A∈H,∑ T∈C,quadCutV51 (twelveTrimCrownV53 F) T A) ≤
      (max 70 (40+21*S))*(∑ A∈G,(A.card-5)) := by
    have h := Finset.sum_le_sum (s:=H) (fun A ha=>trim12_column_v53 R hn hs A
      (Finset.mem_sdiff.mp ha).1)
    rw [← Finset.mul_sum,← Finset.mul_sum,heq] at h
    exact h
  have hc := actual_residual_card_v25 R
  have hsize := R.size
  have htrim := twelveTrim_size_v53 R
  have hk := R.kBound
  have hk' := root_k_ge_32_v50 R
  have hl : (20*(R.k-12+t)+5*(crownTriplesV22 G).card+4)*C.card ≤
      (8*H.card + (8+12*t+5*(crownTriplesV22 G).card))*C.card :=
    Nat.mul_le_mul_right _ (by unfold H t; omega)
  change 8*H.card*C.card+2*(2*i+1)*4*C.card ≤
    (20*(R.k-12+t)+5*(crownTriplesV22 H).card+4)*C.card+_+_ at hw
  rw [ht,hn] at hw
  rw [Nat.add_mul (8*H.card)] at hl
  dsimp only [H,twelveTrimResidualV53,G,S,t] at hw hq hl ⊢
  omega

theorem trim12_three_tangent_v53 (R : Root F) (hn : (activeGround F).card=12)
    (hk0 : R.k=37) {C : Family α} (hs : C⊆crownTriplesV22 F) (i : ℕ) :
    let G := (F.erase ∅) \ twelveTrimCrownV53 F
    let a := (crownTriplesV22 G).card
    let N := (G.filter (fun A=>5≤A.card)).card
    let S := (twelveTenRowsV53 F).card
    let t := (twelveShortRowsV53 F).card
    3*(33*C.card+5*(2*i+1)*3*C.card) ≤ 3*(60*(i*(i+1))+10*t*C.card)+
       2*(max (6*S) (C.card+6)*(∑ A∈G,(A.card-5))) := by
  let G := (F.erase ∅) \ twelveTrimCrownV53 F
  let H := twelveTrimResidualV53 F
  let S := (twelveTenRowsV53 F).card
  let t := (twelveShortRowsV53 F).card
  have h9 : ∀ A∈twelveTrimCrownV53 F, 9≤A.card := fun _ ha=>Nat.le_trans (by decide : 9≤10) (Finset.mem_filter.mp ha).2
  have hf : ∀ x∈activeGround F, freq H x ≤ R.k-12+t := by
    intro x hx
    have := twelveTrim_freq_v53 R hn hx
    unfold H t
    omega
  have hw := weighted_sum_v51 R (fun _ h=>Nat.le_trans (by decide : 7≤9) (h9 _ h))
    (fun _ ha _ hd he=>twelveTrim_upward_v53 R hn ha hd he) hs hf i
  have he : G=H.erase ∅ := by
    ext A
    simp [G,H,twelveTrimResidualV53,and_assoc,and_left_comm,and_comm]
  have ht : crownTriplesV22 H=crownTriplesV22 G := by
    rw [he]
    ext T
    by_cases h : T=∅ <;> simp [crownTriplesV22,h]
  have hn5 : H.filter (fun A=>5≤A.card)=G.filter (fun A=>5≤A.card) := by
    rw [he]
    ext T
    by_cases h : T=∅ <;> simp [h]
  have heq : (∑ A∈H,(A.card-5)) = ∑ A∈G,(A.card-5) := by
    rw [he]
    by_cases h0 : (∅ : Finset α)∈H
    · simpa using (Finset.sum_erase_add _ (fun A : Finset α=>A.card-5) h0).symm
    · rw [Finset.erase_eq_of_not_mem h0]
  have hq : 3*(∑ A∈H,∑ T∈C,cutChargeV51 (twelveTrimCrownV53 F) T A) ≤
      (max (6*S) (C.card+6))*(∑ A∈G,(A.card-5)) := by
    have h := Finset.sum_le_sum (s:=H) (fun A ha=>trim12_three_v53 R hn hs A
      (Finset.mem_sdiff.mp ha).1)
    rw [← Finset.mul_sum,← Finset.mul_sum,heq] at h
    exact h
  have hc := actual_residual_card_v25 R
  have hsize := R.size
  have htrim := twelveTrim_size_v53 R

  have hh : H.card=62+t := by unfold H t;omega
  change 8*H.card*C.card+5*(2*i+1)*3*C.card ≤
    (18*(R.k-12+t)+13)*C.card+_+_ at hw
  rw [hh,hk0,hn] at hw
  dsimp only [H,twelveTrimResidualV53,G,S,t] at hw hq ⊢
  norm_num at hw
  nlinarith only [hw,hq]

#print axioms trim12_three_tangent_v53
#print axioms trim12_quad_tangent_v53
end Frankl78
