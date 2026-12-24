module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt b1cfc8bff867; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Letac.Third.Record
--   Letac.Third.records
--   Letac.Third.restrictPair
--   Letac.Price.cost0
--   Letac.Price.first
--   Letac.Price.Row
--   Letac.Price.rows0
--   Letac.Price.cost1
--   Letac.Price.rows1

theorem Letac.Third.terminalPairs :
    ∀ (d : Letac.Third.Record), d ∈ Letac.Third.records → Letac.Third.restrictPair d := by
  sorry

theorem Letac.Price.negative0 :
    Letac.Price.cost0 Letac.Price.first < 0 := by
  sorry

theorem Letac.Price.allRows0 :
    ∀ (r : Letac.Price.Row), r ∈ Letac.Price.rows0 → Letac.Price.cost0 r ≤ 0 := by
  sorry

theorem Letac.Price.negative1 :
    Letac.Price.cost1 Letac.Price.first < 0 := by
  sorry

theorem Letac.Price.allRows1 :
    ∀ (r : Letac.Price.Row), r ∈ Letac.Price.rows1 → Letac.Price.cost1 r ≤ 0 := by
  sorry

theorem Letac.Position.thirdBit :
    ∀ (T t s : ℤ),
      0 ≤ T ∧ T ≤ 2 → 0 ≤ s ∧ s ≤ 1 → s = 1 - T + 2 * t → (T = 2 → t = 0) → (T = 0 → t ≠ 0) → T = 1 ∧ t = 0 ∧ s = 0 := by
  sorry

theorem Letac.Position.forceNegative :
    ∀ (z r s : ℤ), 0 ≤ s → 0 ≤ r → s + r * z + 2 = 0 → z < 0 := by
  sorry

theorem Letac.Position.exceptionalDigit :
    ∀ (z p q : ℤ), z < 0 → 0 ≤ p → q ≤ 1 → z + q = p → z = -1 ∧ q = 1 ∧ p = 0 := by
  sorry

theorem Letac.Position.noNegative :
    ∀ (z r s : ℤ), z < 0 → 0 ≤ r → s = 0 → r * z + s = 2 → False := by
  sorry

end