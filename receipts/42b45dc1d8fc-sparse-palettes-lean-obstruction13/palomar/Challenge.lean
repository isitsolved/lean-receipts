module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 42b45dc1d8fc; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   SparsePalettes.admissible
--   SparsePalettes.extend13
--   SparsePalettes.extend16
--   SparsePalettes.twelve.length
--   SparsePalettes.twelve.eraseDups.length
--   SparsePalettes.good
--   SparsePalettes.twelve

theorem SparsePalettes.obstruction13 :
    ∀ (w : Fin 11 → Fin 3), ¬SparsePalettes.admissible 13 (SparsePalettes.extend13 w) := by
  sorry

theorem SparsePalettes.obstruction16 :
    ∀ (w : Fin 10 → Fin 3), ¬SparsePalettes.admissible 16 (SparsePalettes.extend16 w) := by
  sorry

theorem SparsePalettes.twelveWorks :
    SparsePalettes.twelve.length = 12 ∧
      SparsePalettes.twelve.eraseDups.length = 3 ∧
        ∀ (a : Fin 12) (d : Fin 5),
          0 < ↑d →
            ↑a + 3 * ↑d < 12 →
              SparsePalettes.good SparsePalettes.twelve[↑a]! SparsePalettes.twelve[↑a + ↑d]!
                  SparsePalettes.twelve[↑a + 2 * ↑d]! SparsePalettes.twelve[↑a + 3 * ↑d]! =
                true := by
  sorry

end