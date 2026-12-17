import TripleCompute
import Verified
namespace H17Proof

theorem largeSupportWithTriple {A : Finset ℕ} {u : ℤ} (h : Constraints A u)
    (size : 10 ≤ (support A u).card) (big : 3 ≤ (bucket A u 1).card) : Goal A :=
  largeSupportWithTriple_of checkWithMin h size big

/-- Every hypothetical exception also has at most two elements per occupied
    class when its support has size at least ten. -/
theorem remainingRefined (A : Finset ℕ) (hc : A.card = 17)
    (odd : ∀ i ∈ A, 0 < i ∧ i % 2 = 1) (no : ¬Goal A) :
    ∃ u : ℤ, Constraints A u ∧
      (10 ≤ (support A u).card → (bucket A u 1).card ≤ 2) ∧
      (∀ p : Profile, Present A u p → ∀ k q, q ∈ table → ¬Transforms k p q) := by
  obtain ⟨u,h,_,avoid⟩ := remaining A hc odd no
  refine ⟨u,h,?_,avoid⟩
  intro size
  by_contra hm
  exact no (largeSupportWithTriple h size (by omega))

#print axioms largeSupportWithTriple
#print axioms remainingRefined
end H17Proof

namespace H17Proof

lemma liftSep (A : Finset ℕ) (u : ℤ) (hu : u ≠ 0) : Sep A (liftOdd u) := by
  intro i _ j _ he
  have h : (i : ℤ) = j ∨ (i : ℤ) = -(j : ℤ) := by
    unfold liftOdd at he
    split at he <;> split at he
    · exact Or.inl (mul_left_cancel₀ hu he)
    · exact Or.inr (mul_left_cancel₀ hu (by rw [mul_neg]; exact he))
    · exact Or.inr (mul_left_cancel₀ hu (by rw [mul_neg]; omega))
    · exact Or.inl (mul_left_cancel₀ hu (by omega))
  omega

theorem H17_large_with_triple (A : Finset ℕ) (hc : A.card = 17)
    (odd : ∀ i ∈ A, 0 < i ∧ i % 2 = 1)
    (large : 10 ≤ (support A 1).card)
    (triple : ∃ i ∈ A, 3 ≤ (peers A i).card) : Goal A := by
  by_contra no
  obtain ⟨u,h,small,_⟩ := remainingRefined A hc odd no
  obtain ⟨i,hi,hs⟩ := triple
  have m : residue u i ∈ support A u := Finset.mem_image_of_mem _ hi
  have e := bucketPeers h.unit (liftSep A u (by have := h.unit; omega)) i
  have eq := support_card A u h.unit
  have t := (h.maxAtOne _ m).2
  have cap := small (eq.symm ▸ large)
  omega

#print axioms H17_large_with_triple
end H17Proof
