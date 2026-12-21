module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt c9e8c5df2da4; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Theory.ThreeReturns.first.read
--   Theory.ThreeReturns.second.read

theorem Theory.ThreeReturns.solution :
    UnsolvedTargets.threeReturnClock := by
  sorry

theorem Theory.ThreeReturns.collision :
    Theory.ThreeReturns.first.read 1 = 1 / 256 ∧
      Theory.ThreeReturns.second.read 1 = 1 / 256 ∧
        Theory.ThreeReturns.first.read 2 = 1 / 6561 ∧
          Theory.ThreeReturns.second.read 2 = 1 / 6561 ∧
            Theory.ThreeReturns.first.read 3 = (3 / 28) ^ 4 ∧ Theory.ThreeReturns.second.read 3 = 1 / 256 := by
  sorry

theorem Theory.SixStateGeometry.solution :
    UnsolvedTargets.sixStateGeometry := by
  sorry

theorem Theory.SixStateGeometry.ambiguity :
    ∃ a b,
      a.table = b.table ∧
        a.d = 2 ∧ b.d = 4 ∧ ∀ (i j : Fin 5), i ≠ j → a.distance i j = Real.arcosh 7 ∧ b.distance i j = Real.arcosh 3 := by
  sorry

theorem Theory.ScalarSeparation.solution :
    UnsolvedTargets.scalarResolution := by
  sorry

end