module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt bc8379ae0c4b; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   TransportI.Parameters
--   TransportI.Stationary
--   TransportI.Dynamics
--   TransportI.ZeroProjection
--   TransportI.Transport

theorem TransportI.zero_ballistic :
    ∀ {d : TransportI.Parameters} (P : MeasureTheory.Measure (Ballistic.Cell.Base d))
      [inst : MeasureTheory.IsProbabilityMeasure P],
      TransportI.Stationary P →
        Ballistic.siteRandom P →
          ∃ U J, TransportI.Dynamics U J ∧ TransportI.ZeroProjection P U J ∧ TransportI.Transport P U J := by
  sorry

end