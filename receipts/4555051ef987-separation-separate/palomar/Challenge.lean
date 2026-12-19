module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 4555051ef987; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Separation.partialSum

theorem Separation.separate :
    ∀ {a b : ℕ},
      0 < a →
        0 < b →
          ∀ {d : ℤ},
            0 < d →
              ∀ (c : ℕ → ℤ),
                (∀ (i : ℕ), 0 < i → ↑i * c i ≤ d) →
                  ∀ (k : ℕ), (↑k + 1) * c (k + 1) = -d → Separation.partialSum a b c (k + 1) < 0 := by
  sorry

end