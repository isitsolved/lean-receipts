module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt d1e4753c0ff2; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem AstraLive.monomial_chord :
    ∀ (n i : ℕ),
      2 ≤ n → i ≤ n → ∀ (r : ℝ), 1 ≤ r → (1 + ↑i / ↑n * (r - 1)) ^ n - r ^ i ≤ (1 + r ^ n) / 2 - ((1 + r) / 2) ^ n := by
  sorry

end