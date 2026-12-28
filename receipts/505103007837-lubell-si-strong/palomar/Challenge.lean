module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 505103007837; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Lubell.Legal
--   Lubell.wt
--   Lubell.Inside
--   Lubell.allowance

theorem Lubell.si_strong :
    ∀ (n : ℕ),
      4 ≤ n →
        (∀ (F : Finset (Finset (Fin n))), Lubell.Legal F → Lubell.wt n F ≤ 1 + (↑(n.choose 2))⁻¹) ∧
          ∃ F, Lubell.Legal F ∧ Lubell.wt n F = 1 + (↑(n.choose 2))⁻¹ := by
  sorry

theorem Lubell.interval_bound :
    ∀ {α : Type} [inst : Fintype α] [DecidableEq α] {L U : Finset α} {F : Finset (Finset α)}
      (n : ℕ),
      4 ≤ n → U.card ≤ n → L ⊂ U → Lubell.Legal F → Lubell.Inside L U F → Lubell.wt n F ≤ Lubell.allowance n L.card U.card := by
  sorry

end