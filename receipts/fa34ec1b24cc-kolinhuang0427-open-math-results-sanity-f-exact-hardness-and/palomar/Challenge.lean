module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt fa34ec1b24cc; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   OpenMath.Gwynne2013W2NotUck.InW
--   OpenMath.Gwynne2013W2NotUck.F_family
--   OpenMath.Gwynne2013W2NotUck.InU
--   OpenMath.Gwynne2013W2NotUck.CNF
--   OpenMath.Gwynne2013W2NotUck.USAT

theorem OpenMath.Gwynne2013W2NotUck.sanity_F_exact_hardness_and_whardness :
    ∀ (d : ℕ),
      1 ≤ d →
        OpenMath.Gwynne2013W2NotUck.InW 2 (OpenMath.Gwynne2013W2NotUck.F_family d) ∧
          ¬OpenMath.Gwynne2013W2NotUck.InW 1 (OpenMath.Gwynne2013W2NotUck.F_family d) ∧
            OpenMath.Gwynne2013W2NotUck.InU (d + 2) (OpenMath.Gwynne2013W2NotUck.F_family d) ∧
              ¬OpenMath.Gwynne2013W2NotUck.InU (d + 1) (OpenMath.Gwynne2013W2NotUck.F_family d) := by
  sorry

theorem OpenMath.Gwynne2013W2NotUck.sanity_inU_zero_iff :
    ∀ (F : OpenMath.Gwynne2013W2NotUck.CNF),
      OpenMath.Gwynne2013W2NotUck.USAT F → (OpenMath.Gwynne2013W2NotUck.InU 0 F ↔ ∅ ∈ F) := by
  sorry

end