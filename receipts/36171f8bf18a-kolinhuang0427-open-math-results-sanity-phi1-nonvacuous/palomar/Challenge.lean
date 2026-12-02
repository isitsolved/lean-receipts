module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 36171f8bf18a; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   OpenMath.Tesson2001PlpBa2.PhiProg
--   OpenMath.Tesson2001PlpBa2.pairBits
--   OpenMath.Tesson2001PlpBa2.ptU4
--   OpenMath.Tesson2001PlpBa2.BA2.one
--   OpenMath.Tesson2001PlpBa2.BA2.ab
--   OpenMath.Tesson2001PlpBa2.yStar
--   OpenMath.Tesson2001PlpBa2.Recognizes
--   OpenMath.Tesson2001PlpBa2.parityLang

theorem OpenMath.Tesson2001PlpBa2.sanity_Phi1_nonvacuous :
    (OpenMath.Tesson2001PlpBa2.PhiProg 1 ⋯).eval
          (OpenMath.Tesson2001PlpBa2.pairBits (OpenMath.Tesson2001PlpBa2.ptU4 1) (OpenMath.Tesson2001PlpBa2.ptU4 1)) ∈
        {OpenMath.Tesson2001PlpBa2.BA2.one, OpenMath.Tesson2001PlpBa2.BA2.ab} ∧
      (OpenMath.Tesson2001PlpBa2.PhiProg 1 ⋯).eval
          (OpenMath.Tesson2001PlpBa2.pairBits (OpenMath.Tesson2001PlpBa2.ptU4 1) (OpenMath.Tesson2001PlpBa2.yStar 1)) ∉
        {OpenMath.Tesson2001PlpBa2.BA2.one, OpenMath.Tesson2001PlpBa2.BA2.ab} := by
  sorry

theorem OpenMath.Tesson2001PlpBa2.sanity_ba2_recognizes_parity2 :
    ∃ φ F,
      List.length φ = 2 ∧ OpenMath.Tesson2001PlpBa2.Recognizes φ F (OpenMath.Tesson2001PlpBa2.parityLang 2) := by
  sorry

end