module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt fb671f9802a7; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem a349787_counterexample :
    ¬∃ x y a b k, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 60104967 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b := by
  sorry

end