module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt c8c525046b96; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Erdos489.sievedSet
--   Erdos489.gapSumSq

theorem Erdos489.erdos489_statement :
    ∀ (A : Set ℕ),
      ((fun x => ↑{x ∈ Finset.Icc 1 x | x ∈ A}.card) =o[Filter.atTop] fun x => √↑x) →
        (Erdos489.sievedSet A).Infinite → ∃ L, Filter.Tendsto (fun x => Erdos489.gapSumSq A x / ↑x) Filter.atTop (nhds L) := by
  sorry

end