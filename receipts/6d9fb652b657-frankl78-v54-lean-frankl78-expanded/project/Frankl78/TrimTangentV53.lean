import Frankl78.TrimQuadV53
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2000000

theorem trim_quad_tangent_v53 (R : Root F) (hn : (activeGround F).card=11)
    (hk0 : 37≤R.k) {C : Family α} (hs : ∀ T∈C,T∈F ∧ T.card=4) (i : ℕ) :
    let G := (F.erase ∅) \ elevenTrimCrownV51 F
    let a := (crownTriplesV22 G).card
    let N := (G.filter (fun A=>5≤A.card)).card
    let S := (elevenNineRowsV51 F).card
    let t := (elevenShortRowsV51 F).card
    2*(2*i+1)*4*C.card ≤ (24+12*t+5*a)*C.card+22*(i*(i+1))+
      ((8*S)*N+(46+18*S)*(∑ A∈G,(A.card-5))) := by
  let G := (F.erase ∅) \ elevenTrimCrownV51 F
  let H := elevenTrimResidualV51 F
  let S := (elevenNineRowsV51 F).card
  let t := (elevenShortRowsV51 F).card
  have h9 : ∀ A∈elevenTrimCrownV51 F, 9≤A.card := fun _ ha=>(Finset.mem_filter.mp ha).2
  have hf : ∀ x∈activeGround F, freq H x ≤ R.k-11+t := by
    intro x hx
    have := elevenTrim_freq_v51 R hn hx
    unfold H t
    omega
  have hw := quad_double_sum_v51 R h9
    (fun _ ha _ hd he=>elevenTrim_upward_v51 R hn ha hd he) hs hf i
  have he : G=H.erase ∅ := by
    ext A
    simp [G,H,elevenTrimResidualV51,and_assoc,and_left_comm,and_comm]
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
  have hq : (∑ A∈H,∑ T∈C,quadCutV51 (elevenTrimCrownV51 F) T A) ≤
      (8*S)*(G.filter (fun A=>5≤A.card)).card+
      (46+18*S)*(∑ A∈G,(A.card-5)) := by
    have h := Finset.sum_le_sum (s:=H) (fun A ha=>trim_column_v53 R hn hs A
      (Finset.mem_sdiff.mp ha).1)
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_boole,
      Nat.cast_id,hn5,heq] at h
    exact h
  have hc := actual_residual_card_v25 R
  have hsize := R.size
  have htrim := elevenTrim_size_v51 R
  have hk := R.kBound
  have hk' := root_k_ge_32_v50 R
  have hl : (20*(R.k-11+t)+5*(crownTriplesV22 G).card+4)*C.card ≤
      (8*H.card + (24+12*t+5*(crownTriplesV22 G).card))*C.card :=
    Nat.mul_le_mul_right _ (by unfold H t; omega)
  change 8*H.card*C.card+2*(2*i+1)*4*C.card ≤
    (20*(R.k-11+t)+5*(crownTriplesV22 H).card+4)*C.card+_+_ at hw
  rw [ht,hn] at hw
  rw [Nat.add_mul (8*H.card)] at hl
  dsimp only [H,elevenTrimResidualV51,G,S,t] at hw hq hl ⊢
  omega

#print axioms trim_quad_tangent_v53
end Frankl78
