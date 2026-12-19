import Frankl78.MainV50

/-! Ordered pairs include the diagonal. Summing common incidences by
coordinates reduces the lower bound to the integer tangent for d². -/
namespace Frankl78
variable {α : Type*} [DecidableEq α]
set_option maxHeartbeats 1500000

theorem pair_intersection_sum_v51 {U : Finset α} {C : Family α}
    (hs : ∀ A∈C,A⊆U) :
    (∑ T∈C,∑ A∈C,(A∩T).card) = ∑ x∈U,(freq C x)^2 := by
  simp only [trace_incidence_v50]
  calc
    _ = ∑ T∈C,∑ x∈U, (if x∈T then freq C x else 0) := by
      apply Finset.sum_congr rfl
      intro T hT
      have he : U.filter (fun x => x∈T) = T := by
        ext x
        rw [Finset.mem_filter]
        exact ⟨And.right,fun h => ⟨hs T hT h,h⟩⟩
      rw [←Finset.sum_filter,he]
    _ = ∑ x∈U,(freq C x)^2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,pow_two]
      rfl

theorem discrete_square_v51 (d i : ℕ) :
    (2*i+1)*d ≤ i*(i+1)+d^2 := by
  by_cases h : d≤i
  · nlinarith [Nat.mul_le_mul h (show d≤i+1 by omega)]
  · nlinarith [Nat.mul_le_mul (show i+1≤d by omega) (show i≤d by omega)]

theorem joint_lower_v51 {U : Finset α} {C : Family α}
    (hs : ∀ A∈C,A⊆U) (i : ℕ) :
    (2*i+1)*crownRankSum C ≤ U.card*(i*(i+1)) + ∑ T∈C,∑ A∈C,(A∩T).card := by
  rw [pair_intersection_sum_v51 hs,crown_incidence_identity hs]
  have h := Finset.sum_le_sum (s:=U) (fun x _ => discrete_square_v51 (freq C x) i)
  rwa [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h

theorem triple_joint_lower_general_v51 {F C : Family α}
    (hs : C⊆crownTriplesV22 F) (i : ℕ) :
    (2*i+1)*3*C.card ≤ (activeGround F).card*(i*(i+1)) + ∑ T∈C,∑ A∈C,(A∩T).card := by
  have hsub : ∀ A∈C,A⊆activeGround F := fun _ h => crown_member_ground (Finset.mem_filter.mp (hs h)).1
  have h := joint_lower_v51 hsub i
  have hc : crownRankSum C=C.card*3 :=
    Finset.sum_const_nat (fun _ h => (Finset.mem_filter.mp (hs h)).2)
  rw [hc,Nat.mul_comm C.card,←Nat.mul_assoc] at h
  exact h

theorem triple_joint_lower_v51 {F C : Family α} (hn : (activeGround F).card=10)
    (hs : C⊆crownTriplesV22 F) :
    27*C.card ≤ 200 + ∑ T∈C,∑ A∈C,(A∩T).card := by
  have h := triple_joint_lower_general_v51 hs 4
  rw [hn] at h
  exact h

#print axioms triple_joint_lower_v51
end Frankl78
