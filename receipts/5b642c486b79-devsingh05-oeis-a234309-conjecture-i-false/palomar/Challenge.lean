module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 5b642c486b79; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem OeisA234309.conjecture_i_false :
    ¬∀ (n : ℕ),
        5 < n → ∃ k, 2 < k ∧ k ≤ n / 2 ∧ Nat.Prime (2 ^ k.totient + 2 ^ (n - k).totient - 1) := by
  sorry

end