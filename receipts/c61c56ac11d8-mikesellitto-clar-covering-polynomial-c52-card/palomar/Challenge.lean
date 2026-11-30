module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt c61c56ac11d8; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   ClarCovering.C52.card
--   ClarCovering.verts
--   ClarCovering.C52
--   ClarCovering.dedges
--   ClarCovering.IsHexagonalSystem
--   ClarCovering.clarCount
--   ClarCovering.ClarLogConcaveConjecture

theorem ClarCovering.C52_card :
    ClarCovering.C52.card = 52 := by
  sorry

theorem ClarCovering.C52_verts_card :
    (ClarCovering.verts ClarCovering.C52).card = 210 := by
  sorry

theorem ClarCovering.C52_dedges_card :
    (ClarCovering.dedges ClarCovering.C52).card = 522 := by
  sorry

theorem ClarCovering.C52_isHexagonalSystem :
    ClarCovering.IsHexagonalSystem ClarCovering.C52 := by
  sorry

theorem ClarCovering.clarCount_C52_zero_pos :
    0 < ClarCovering.clarCount ClarCovering.C52 0 := by
  sorry

theorem ClarCovering.clarCount_C52_27 :
    ClarCovering.clarCount ClarCovering.C52 27 = 1 := by
  sorry

theorem ClarCovering.clarCount_C52_26_le :
    ClarCovering.clarCount ClarCovering.C52 26 ≤ 201 := by
  sorry

theorem ClarCovering.le_clarCount_C52_25 :
    57957 ≤ ClarCovering.clarCount ClarCovering.C52 25 := by
  sorry

theorem ClarCovering.C52_not_logConcave :
    ClarCovering.clarCount ClarCovering.C52 26 ^ 2 <
      ClarCovering.clarCount ClarCovering.C52 25 * ClarCovering.clarCount ClarCovering.C52 27 := by
  sorry

theorem ClarCovering.clarLogConcaveConjecture_false :
    ¬ClarCovering.ClarLogConcaveConjecture := by
  sorry

end