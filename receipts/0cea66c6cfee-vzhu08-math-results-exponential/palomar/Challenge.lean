module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 0cea66c6cfee; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Gap.Separates
--   Gap.Machine

theorem Gap.exponential :
    ∀ {k n : ℕ},
      n * n < 2 ^ k →
        ∃ u v V inst M,
          List.length u = List.length v ∧
            u ≠ v ∧
              Fintype.card V = k + 4 ∧
                Gap.Separates M u v ∧
                  ∀ (W : Type) [inst : Fintype W], Fintype.card W ≤ n → ∀ (N : Gap.Machine W), ¬Gap.Separates N v u := by
  sorry

end