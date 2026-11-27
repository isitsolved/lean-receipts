module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 7d911a14d956; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Quaternary.Outcome

theorem Quaternary.fixed_heap_witness_3102 :
    ∃ a b x y,
      0 < a ∧
        0 < b ∧
          0 < x ∧
            0 < y ∧
              Quaternary.Outcome [3, 1, 0, 2] [a, b, x, y] true ∧ Quaternary.Outcome [3, 1, 0, 2] [a + 5, b, x, y] false := by
  sorry

theorem Quaternary.fixed_heap_witness_3122 :
    ∃ a b x y,
      0 < a ∧
        0 < b ∧
          0 < x ∧
            0 < y ∧
              Quaternary.Outcome [3, 1, 2, 2] [a, b, x, y] false ∧ Quaternary.Outcome [3, 1, 2, 2] [a + 7, b, x, y] true := by
  sorry

theorem Quaternary.fixed_heap_witness_3123 :
    ∃ a b x y,
      0 < a ∧
        0 < b ∧
          0 < x ∧
            0 < y ∧
              Quaternary.Outcome [3, 1, 2, 3] [a, b, x, y] false ∧ Quaternary.Outcome [3, 1, 2, 3] [a + 7, b, x, y] true := by
  sorry

theorem Quaternary.fixed_heap_witness_3312 :
    ∃ a b x y,
      0 < a ∧
        0 < b ∧
          0 < x ∧
            0 < y ∧
              Quaternary.Outcome [3, 3, 1, 2] [a, b, x, y] true ∧ Quaternary.Outcome [3, 3, 1, 2] [a + 3, b, x, y] false := by
  sorry

end