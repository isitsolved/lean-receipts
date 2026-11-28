module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 14fb6133a456; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem a346149_counterexample :
    243779134570275685188 % 3 ≠ 1 ∧
      ∀ (k : ℕ), 1 < k → ¬Nat.Prime (243779134570275685188 ^ k + 243779134570275685188 + 1) := by
  sorry

end