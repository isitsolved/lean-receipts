module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt d075cdb1ad16; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   IntervalSums.Direct
--   IntervalSums.Avoidable
--   TargetSums.exact47.Statement
--   Boundary47.Direct
--   TargetSums.Avoidable
--   TargetSums.after47.Statement

theorem half_interval :
    ∀ (n : Nat),
      7580 ≤ n →
        ∀ (c : Nat → Fin 3),
          ∃ k xs,
            List.Pairwise (fun x1 x2 => x1 < x2) xs ∧ (∀ (x : Nat), x ∈ xs → 12 ≤ x ∧ 2 * x < n ∧ c x = k) ∧ xs.sum = n := by
  sorry

theorem IntervalSums.finite_reduction :
    (∀ (n : Nat), 88 ≤ n → n < 7580 → IntervalSums.Direct n → ¬IntervalSums.Avoidable n 3) →
      ∀ (n : Nat), 88 ≤ n → ¬IntervalSums.Avoidable n 3 := by
  sorry

theorem TargetSums.exact47 :
    TargetSums.exact47.Statement := by
  sorry

theorem Boundary47.combine :
    (∀ (n : Nat), 48 ≤ n → n < 7580 → Boundary47.Direct n → ¬TargetSums.Avoidable n 3) →
      (∀ (n : Nat), 7580 ≤ n → ¬TargetSums.Avoidable n 3) → TargetSums.after47.Statement := by
  sorry

end