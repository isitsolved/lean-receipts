module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 93fd5722f4af; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   QuarterExamples.word20.length
--   QuarterExamples.word20.eraseDups.length
--   QuarterExamples.quarter
--   QuarterExamples.word20
--   QuarterExamples.colours
--   QuarterExamples.word19.length
--   QuarterExamples.word19.eraseDups.length
--   QuarterExamples.word19
--   QuarterExamples.pair01.length
--   QuarterExamples.pair01.eraseDups.length
--   QuarterExamples.pair01
--   QuarterExamples.pair03.length
--   QuarterExamples.pair03.eraseDups.length
--   QuarterExamples.pair03
--   QuarterExamples.pair23.length
--   QuarterExamples.pair23.eraseDups.length
--   QuarterExamples.pair23

theorem QuarterExamples.witness20 :
    QuarterExamples.word20.length = 78 ∧
      QuarterExamples.word20.eraseDups.length = 8 ∧
        (QuarterExamples.quarter QuarterExamples.word20 0).length = 20 ∧
          (QuarterExamples.quarter QuarterExamples.word20 0).eraseDups.length = 4 ∧
            ∀ (a d : Nat), 0 < d → a + 3 * d < 78 → 3 ≤ QuarterExamples.colours QuarterExamples.word20 a d := by
  sorry

theorem QuarterExamples.witness19 :
    QuarterExamples.word19.length = 78 ∧
      QuarterExamples.word19.eraseDups.length = 8 ∧
        (QuarterExamples.quarter QuarterExamples.word19 2).length = 19 ∧
          (QuarterExamples.quarter QuarterExamples.word19 2).eraseDups.length = 4 ∧
            ∀ (a d : Nat), 0 < d → a + 3 * d < 78 → 3 ≤ QuarterExamples.colours QuarterExamples.word19 a d := by
  sorry

theorem QuarterExamples.witnessPair01 :
    QuarterExamples.pair01.length = 78 ∧
      QuarterExamples.pair01.eraseDups.length = 8 ∧
        (QuarterExamples.quarter QuarterExamples.pair01 0).eraseDups.length = 4 ∧
          (QuarterExamples.quarter QuarterExamples.pair01 1).eraseDups.length = 4 ∧
            ∀ (a d : Nat), 0 < d → a + 3 * d < 78 → 3 ≤ QuarterExamples.colours QuarterExamples.pair01 a d := by
  sorry

theorem QuarterExamples.witnessPair03 :
    QuarterExamples.pair03.length = 78 ∧
      QuarterExamples.pair03.eraseDups.length = 8 ∧
        (QuarterExamples.quarter QuarterExamples.pair03 0).eraseDups.length = 4 ∧
          (QuarterExamples.quarter QuarterExamples.pair03 3).eraseDups.length = 4 ∧
            ∀ (a d : Nat), 0 < d → a + 3 * d < 78 → 3 ≤ QuarterExamples.colours QuarterExamples.pair03 a d := by
  sorry

theorem QuarterExamples.witnessPair23 :
    QuarterExamples.pair23.length = 78 ∧
      QuarterExamples.pair23.eraseDups.length = 8 ∧
        (QuarterExamples.quarter QuarterExamples.pair23 2).eraseDups.length = 4 ∧
          (QuarterExamples.quarter QuarterExamples.pair23 3).eraseDups.length = 4 ∧
            ∀ (a d : Nat), 0 < d → a + 3 * d < 78 → 3 ≤ QuarterExamples.colours QuarterExamples.pair23 a d := by
  sorry

end