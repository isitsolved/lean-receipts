module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt b15750403c07; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   DiscreteArgmax.forwardSlope
--   DiscreteArgmax.Maximizes

theorem DiscreteArgmax.maximizers_of_tie :
    ∀ {F d : ℕ → ℝ} {a s : ℕ},
      StrictMonoOn d (Set.Ici a) →
        StrictAntiOn (DiscreteArgmax.forwardSlope F d) (Set.Ici a) →
          a ≤ s →
            F s = F (s + 1) →
              (∀ (t : ℕ), DiscreteArgmax.Maximizes F a t ↔ t = s ∨ t = s + 1) ∧
                ∀ (t : ℕ), a ≤ t → t ≠ s → t ≠ s + 1 → F t < F s := by
  sorry

theorem DiscreteArgmax.unique_maximizer_of_neighbors :
    ∀ {F d : ℕ → ℝ} {a s : ℕ},
      StrictMonoOn d (Set.Ici a) →
        StrictAntiOn (DiscreteArgmax.forwardSlope F d) (Set.Ici a) →
          a ≤ s →
            (a < s → F (s - 1) < F s) →
              F (s + 1) < F s → (∀ (t : ℕ), DiscreteArgmax.Maximizes F a t ↔ t = s) ∧ ∀ (t : ℕ), a ≤ t → t ≠ s → F t < F s := by
  sorry

end