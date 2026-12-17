import Reduction
import LowProfiles
import HighProfiles
import Symmetry
namespace H17Proof

def table := lowTable ++ highTable

theorem tableOK : AllSolved table := joinSolved lowSolved highSolved

theorem table_size : table.length = 3685 := by
  rw [table,List.length_append,lowTable_size,highTable_size]

theorem covered (A : Finset ℕ) (u k : ℤ) (p q : Profile)
    (hp : Present A u p) (ht : Transforms k p q) (hq : q ∈ table) : Goal A :=
  symmetry ht (tableOK q hq) A u hp

/-- Necessary conditions on a hypothetical exception, including exclusion of
    all verified polynomial certificates and their signed changes of scale. -/
theorem remaining (A : Finset ℕ) (hc : A.card = 17)
    (odd : ∀ i ∈ A, 0 < i ∧ i % 2 = 1) (no : ¬Goal A) :
    ∃ u : ℤ, Constraints A u ∧
      (∀ q ∈ table, ¬Present A u q) ∧
      (∀ p : Profile, Present A u p → ∀ k q, q ∈ table → ¬Transforms k p q) := by
  obtain ⟨u,h⟩ := necessary A hc odd no
  exact ⟨u,h,fun q hq hp => no (tableOK q hq A u hp),
    fun p hp k q hq ht => no (covered A u k p q hp ht hq)⟩

#print axioms H17_heavy
#print axioms H17_small_support
#print axioms H17_wide
#print axioms lowCases
#print axioms highCases
#print axioms table_size
#print axioms tableOK
#print axioms covered
#print axioms remaining
end H17Proof
