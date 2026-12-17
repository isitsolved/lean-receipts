import FourResult
import MidResult
import HighPairResult
import High17Result

/-- Auxiliary theorem H17 for Erdős problem #963:
    Every set of 17 distinct positive odd integers contains a 6-element subset
    whose 64 subset sums (including the empty subset) are all distinct. -/
theorem H17 (A : Finset ℕ) (hcard : A.card = 17)
    (hodd : ∀ a ∈ A, 0 < a ∧ a % 2 = 1) :
    ∃ B : Finset ℕ, B ⊆ A ∧ B.card = 6 ∧
      (∀ S T : Finset ℕ, S ⊆ B → T ⊆ B →
        S.sum id = T.sum id → S = T) := by
  by_cases h3 : (H17Proof.support A 1).card ≤ 3
  · exact H17Proof.H17_small_support A hcard hodd h3
  by_cases h4 : (H17Proof.support A 1).card = 4
  · exact H17Proof.H17_four A hcard hodd h4
  by_cases h8 : (H17Proof.support A 1).card ≤ 8
  · exact H17Proof.H17_mid A hcard hodd (by omega) h8
  by_cases h16 : (H17Proof.support A 1).card ≤ 16
  · exact H17Proof.H17_high_pair A hcard hodd (by omega) h16
  exact H17Proof.H17_seventeen A hodd (by omega)

#print axioms H17
