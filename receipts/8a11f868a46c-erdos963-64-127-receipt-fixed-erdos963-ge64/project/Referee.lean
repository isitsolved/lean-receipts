import Erdos963_64_127

#print axioms H17
#print axioms H17Proof.H9
#print axioms Erdos963.real_abs_extract
#print axioms Erdos963.real_to_pos_nat
#print axioms Erdos963.nat_ge32
#print axioms Erdos963.Erdos963_ge64
#print axioms Erdos963.Erdos963_64_127

theorem referee963 (A : Finset ℝ) (lo : 64 ≤ A.card) (hi : A.card ≤ 127) :
    ∃ B : Finset ℝ, B ⊆ A ∧ (2 ^ B.card ≤ A.card ∧ A.card < 2 ^ (B.card + 1)) ∧
      Set.InjOn (fun s : Finset ℝ => ∑ x ∈ s, x) (↑B.powerset : Set (Finset ℝ)) := by
  obtain ⟨B, sub, card, h⟩ := Erdos963.Erdos963_64_127 A lo hi
  refine ⟨B, sub, ?_, ?_⟩
  · rw [card]
    exact ⟨lo, Nat.lt_succ_of_le hi⟩
  · intro s hs t ht eq
    exact h s t (Finset.mem_powerset.mp hs) (Finset.mem_powerset.mp ht) eq

#print axioms referee963

