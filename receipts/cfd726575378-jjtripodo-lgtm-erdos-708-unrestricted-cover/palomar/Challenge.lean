module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt cfd726575378; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem Erdos708.Unrestricted.cover :
    ∀ (n : ℕ), Erdos708.HasCoveringSize n (2 * n) := by
  sorry

theorem Erdos708.Unrestricted.two_n :
    ∀ (n : ℕ), Erdos708.g n ≤ 2 * n := by
  sorry

end