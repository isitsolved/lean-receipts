module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 263c6a35389a; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   SparsePalettes.admissible
--   SparsePalettes.extend16
--   SparsePalettes.extend18
--   SparsePalettes.nineteen.length
--   SparsePalettes.nineteen
--   SparsePalettes.good

theorem SparsePalettes.obstruction16 :
    ∀ (w : Fin 10 → Fin 3), ¬SparsePalettes.admissible 16 (SparsePalettes.extend16 w) := by
  sorry

theorem SparsePalettes.obstruction18 :
    ∀ (w : Fin 10 → Fin 3), ¬SparsePalettes.admissible 18 (SparsePalettes.extend18 w) := by
  sorry

theorem SparsePalettes.boundaryWorks :
    SparsePalettes.nineteen.length = 19 ∧
      (List.map (fun i => SparsePalettes.nineteen[i - 1]!) [3, 5, 6, 7, 8, 9, 10, 11, 12, 15]).eraseDups.length = 3 ∧
        ∀ (a : Fin 19) (d : Fin 7),
          0 < ↑d →
            ↑a + 3 * ↑d < 19 →
              SparsePalettes.good SparsePalettes.nineteen[↑a]! SparsePalettes.nineteen[↑a + ↑d]!
                  SparsePalettes.nineteen[↑a + 2 * ↑d]! SparsePalettes.nineteen[↑a + 3 * ↑d]! =
                true := by
  sorry

end