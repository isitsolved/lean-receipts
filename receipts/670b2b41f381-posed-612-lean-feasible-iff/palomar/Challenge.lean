module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 670b2b41f381; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   HouseSpectrum.Feasible

theorem HouseSpectrum.feasible_iff :
    ∀ (k : ℕ), HouseSpectrum.Feasible k ↔ k = 5 ∨ k = 7 := by
  sorry

theorem HouseSpectrum.not_an_interval :
    ¬∀ (a b k : ℕ),
        HouseSpectrum.Feasible a → HouseSpectrum.Feasible b → a ≤ k → k ≤ b → HouseSpectrum.Feasible k := by
  sorry

end