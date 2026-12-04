module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 330bfa279ffc; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem Erdos689.Palomar.eventual_double_cover :
    ∀ᶠ (n : ℕ) in Filter.atTop,
      ∃ a, ∀ m ∈ Finset.Icc 1 n, 2 ≤ {p ∈ Finset.Icc 1 n | Nat.Prime p ∧ a p ≡ m [MOD p]}.card := by
  sorry

theorem Erdos689.erdos_689_original_statement :
    ∀ᶠ (n : ℕ) in Filter.atTop,
      ∃ a, ∀ m ∈ Finset.Icc 1 n, 2 ≤ {p ∈ Finset.Icc 1 n | Nat.Prime p ∧ a p ≡ m [MOD p]}.card := by
  sorry

end