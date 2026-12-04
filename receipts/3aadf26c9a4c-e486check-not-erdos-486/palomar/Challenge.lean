module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 3aadf26c9a4c; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Erdos486.logAverage
--   Erdos486.survivors
--   Erdos486.Erdos486Assertion

theorem Erdos486.not_erdos_486 :
    ¬∀ (A : Set ℕ) (X : (n : ↑A) → Set (ZMod ↑n)),
        0 ∉ A → ∃ d, Filter.Tendsto (Erdos486.logAverage (Erdos486.survivors A X)) Filter.atTop (nhds d) := by
  sorry

theorem Erdos486.erdos_486_quantitative :
    ∃ A,
      A.Infinite ∧
        0 ∉ A ∧
          ∃ X,
            (¬∃ d, Filter.Tendsto (Erdos486.logAverage (Erdos486.survivors A X)) Filter.atTop (nhds d)) ∧
              Filter.liminf (Erdos486.logAverage (Erdos486.survivors A X)) Filter.atTop ≤ 177 / 200 ∧
                49 / 50 ≤ Filter.limsup (Erdos486.logAverage (Erdos486.survivors A X)) Filter.atTop := by
  sorry

theorem Erdos486.erdos486_negative :
    ¬Erdos486.Erdos486Assertion := by
  sorry

end