module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 136b03dae60e; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   OAI.NumberTheory.ABC.radical
--   OAI.NumberTheory.ABC.quality

theorem OAI.NumberTheory.ABC.abc :
    ∀ (ε : ℝ),
      0 < ε →
        {(a, b, c) |
            0 < a ∧
              0 < b ∧
                0 < c ∧
                  {a, b, c}.Pairwise Nat.Coprime ∧
                    a + b = c ∧ ↑(OAI.NumberTheory.ABC.radical (a * b * c)) ^ (1 + ε) < ↑c}.Finite := by
  sorry

theorem OAI.NumberTheory.ABC.abc.variants.quality :
    ∀ (ε : ℝ),
      0 < ε →
        {(a, b, c) |
            0 < a ∧
              0 < b ∧
                0 < c ∧ {a, b, c}.Pairwise Nat.Coprime ∧ a + b = c ∧ OAI.NumberTheory.ABC.quality a b c > 1 + ε}.Finite := by
  sorry

end