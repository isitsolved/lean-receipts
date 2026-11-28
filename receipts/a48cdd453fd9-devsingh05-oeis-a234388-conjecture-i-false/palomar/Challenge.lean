module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt a48cdd453fd9; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem OeisA234388.conjecture_i_false :
    ¬∀ (n : ℕ),
        1 < n → ∃ k m, 0 < k ∧ 0 < m ∧ k + m = n ∧ Nat.Prime (2 ^ k * (2 ^ m.totient - 1) + 1) := by
  sorry

theorem OeisA234388.conjecture_ii_false :
    ¬∀ (n : ℕ),
        2 < n → ∃ k m, 0 < k ∧ 0 < m ∧ k + m = n ∧ Nat.Prime (2 ^ k * (2 ^ m.totient - 1) - 1) := by
  sorry

end