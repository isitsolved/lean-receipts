module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt f345340113ef; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   BIWB7.Biorderable
--   BIWB7.WeaklyBranch

theorem BIWB7.exists_biorderable_weaklyBranch :
    ∀ (d : ℕ → ℕ),
      (∀ (n : ℕ), 2 ≤ d n) → ∃ G, Countable ↥G ∧ BIWB7.Biorderable ↥G ∧ BIWB7.WeaklyBranch G := by
  sorry

theorem BIWB7.exists_biorderable_weaklyBranch_binary :
    ∃ G, Countable ↥G ∧ BIWB7.Biorderable ↥G ∧ BIWB7.WeaklyBranch G := by
  sorry

end