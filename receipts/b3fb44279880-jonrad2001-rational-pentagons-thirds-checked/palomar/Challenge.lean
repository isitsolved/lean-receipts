module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt b3fb44279880; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Grid358.Cycle
--   Grid358.thirds
--   Grid358.Induced
--   Grid358.JN
--   Grid358.Mirror
--   Grid358.over33

theorem Grid358.thirds_checked :
    Grid358.Cycle 3 Grid358.thirds ∧
      Grid358.Induced 3 Grid358.thirds ∧
        Grid358.JN Grid358.thirds ∧
          ∀ (r : Fin 5), (¬Grid358.Mirror fun i => Grid358.thirds (r + i)) ∧ ¬Grid358.Mirror fun i => Grid358.thirds (r - i) := by
  sorry

theorem Grid358.over33_checked :
    Grid358.Cycle 33 Grid358.over33 ∧
      Grid358.Induced 33 Grid358.over33 ∧ Grid358.JN Grid358.over33 ∧ Grid358.Mirror Grid358.over33 := by
  sorry

theorem Grid358.jn_minimum :
    IsLeast {D | 0 < D ∧ ∃ P, Grid358.Cycle D P ∧ Grid358.JN P} 3 := by
  sorry

theorem Grid358.mirror_minimum :
    IsLeast {D | 0 < D ∧ ∃ P, Grid358.Cycle D P ∧ Grid358.Mirror P} 33 := by
  sorry

end