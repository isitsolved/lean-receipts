import Frankl78.WeightedFibreV51
import Frankl78.QuadDoubleV51
import Frankl78.MainV50

/-! Root-level versions of the two weighted intersection bounds for an
actual matching crown. The multiplier and the cost per unit of excess rank
are supplied by the local column bounds. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2200000

theorem matching_excess_eq_v51 (F : Family α) :
    let G := (F.erase ∅) \ actualCrownV23 F
    (∑ A∈actualResidualV25 F,(A.card-5)) =
      (∑ A∈G,(A.card-4))-(G.filter (fun A=>5≤A.card)).card := by
  let G := (F.erase ∅) \ actualCrownV23 F
  have he : G=(actualResidualV25 F).erase ∅ := by
    ext A
    simp [G,actualResidualV25,and_assoc,and_left_comm,and_comm]
  have heq : (∑ A∈actualResidualV25 F,(A.card-5)) = ∑ A∈G,(A.card-5) := by
    rw [he]
    by_cases h0 : (∅ : Finset α)∈actualResidualV25 F
    · simpa using (Finset.sum_erase_add _ (fun A : Finset α=>A.card-5) h0).symm
    · rw [Finset.erase_eq_of_not_mem h0]
  have hh : (∑ A∈G, ((A.card-5) + (if 5≤A.card then 1 else 0))) =
      ∑ A∈G,(A.card-4) := by
    apply Finset.sum_congr rfl
    intro A _
    split <;> omega
  rw [Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id] at hh
  dsimp only [G] at hh heq ⊢
  omega

theorem matching_triple_tangent_v51 (R : Root F) (hn : 11≤(activeGround F).card) (hnk : (activeGround F).card≤R.k)
    (hspan : R.k≤R.h+8) {C : Family α} (hs : C⊆crownTriplesV22 F)
    {p M L : ℕ} (hL : L+13+2*R.k≤10*(activeGround F).card)
    (hA : ∀ A∈F,p*(∑ T∈C,actualChargeV50 F T A) ≤ M*(A.card-5))
    (i : ℕ) :
    p*(L*C.card+5*(2*i+1)*3*C.card) ≤
    p*(5*(activeGround F).card*(i*(i+1)))+
      2*(M*(∑ A∈actualResidualV25 F,(A.card-5))) := by
  let H := actualResidualV25 F
  have h7 : ∀ A∈actualCrownV23 F, 7≤A.card := by
    intro A h
    have := crown_row_size_v30 R hspan h
    omega
  have hf : ∀ x∈activeGround F, freq H x ≤ R.k-(activeGround F).card := by
    intro x hx
    have := root_residual_column_cap_v25 R hspan hx
    unfold H
    omega
  have hw := weighted_sum_v51 R h7
    (fun _ ha _ hd he=>actual_crown_upward_v50 R hspan ha hd he) hs hf i
  have hq : p*(∑ A∈H,∑ T∈C,cutChargeV51 (actualCrownV23 F) T A) ≤
      M*(∑ A∈H,(A.card-5)) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun A ha=>hA A (Finset.mem_sdiff.mp ha).1
  have hc := actual_residual_card_v25 R
  have hsize := R.size
  have hl : (L+(18*(R.k-(activeGround F).card)+13))*C.card ≤ 8*H.card*C.card :=
    Nat.mul_le_mul_right _ (by unfold H; omega)
  rw [Nat.add_mul] at hl
  have hh : L*C.card+5*(2*i+1)*3*C.card ≤ 5*(activeGround F).card*(i*(i+1))+
      2*(∑ A∈H,∑ T∈C,cutChargeV51 (actualCrownV23 F) T A) := by
    dsimp only [H,actualResidualV25] at hl ⊢
    omega
  apply (Nat.mul_le_mul_left _ hh).trans
  rw [Nat.mul_add p _ (2*_),Nat.mul_left_comm p 2]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 hq) _

theorem matching_quad_tangent_v51 (R : Root F) (hn : 11≤(activeGround F).card) (hnk : (activeGround F).card≤R.k)
    (hspan : R.k≤R.h+8) {C : Family α} (hs : ∀ T∈C,T∈F ∧ T.card=4)
    {p M L J : ℕ} (hL : L+4+4*R.k≤12*(activeGround F).card+J)
    (hA : ∀ A∈F,p*(∑ T∈C,quadCutV51 (actualCrownV23 F) T A) ≤ M*(A.card-5))
    (i : ℕ) :
    let G := (F.erase ∅) \ actualCrownV23 F
    let a := (crownTriplesV22 G).card
    p*(L*C.card+2*(2*i+1)*4*C.card) ≤
      p*((J+5*a)*C.card+2*(activeGround F).card*(i*(i+1)))+
      M*(∑ A∈actualResidualV25 F,(A.card-5)) := by
  let G := (F.erase ∅) \ actualCrownV23 F
  let H := actualResidualV25 F
  have h9 : ∀ A∈actualCrownV23 F, 9≤A.card := by
    intro A h
    have := crown_row_size_v30 R hspan h
    omega
  have hf : ∀ x∈activeGround F, freq H x ≤ R.k-(activeGround F).card := by
    intro x hx
    have := root_residual_column_cap_v25 R hspan hx
    unfold H
    omega
  have hw := quad_double_sum_v51 R h9
    (fun _ ha _ hd he=>actual_crown_upward_v50 R hspan ha hd he) hs hf i
  have ht : crownTriplesV22 H=crownTriplesV22 G := by
    ext T
    by_cases h : T=∅ <;> simp [G,H,actualResidualV25,crownTriplesV22,h]
  have hq : p*(∑ A∈H,∑ T∈C,quadCutV51 (actualCrownV23 F) T A) ≤
      M*(∑ A∈H,(A.card-5)) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun A ha=>hA A (Finset.mem_sdiff.mp ha).1
  have hc := actual_residual_card_v25 R
  have hsize := R.size
  have hl : (L+(20*(R.k-(activeGround F).card)+5*(crownTriplesV22 G).card+4))*C.card ≤
      (8*H.card + (J+5*(crownTriplesV22 G).card))*C.card :=
    Nat.mul_le_mul_right _ (by unfold H; omega)
  change 8*H.card*C.card+2*(2*i+1)*4*C.card ≤
    (20*(R.k-(activeGround F).card)+5*(crownTriplesV22 H).card+4)*C.card+_+_ at hw
  rw [ht] at hw
  rw [Nat.add_mul L,Nat.add_mul (8*H.card)] at hl
  have hh : L*C.card+2*(2*i+1)*4*C.card ≤
      ((J+5*(crownTriplesV22 G).card)*C.card+2*(activeGround F).card*(i*(i+1)))+
      (∑ A∈H,∑ T∈C,quadCutV51 (actualCrownV23 F) T A) := by
    dsimp only [H,actualResidualV25] at hw hl ⊢
    omega
  apply (Nat.mul_le_mul_left _ hh).trans
  rw [Nat.mul_add p _ (∑ _A∈H,_)]
  exact Nat.add_le_add_left hq _

#print axioms matching_triple_tangent_v51
#print axioms matching_quad_tangent_v51
end Frankl78
