module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 0bd3e21acf70; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Kempton.Admissible
--   Kempton.shift
--   Kempton.Seq
--   Kempton.growth

theorem Kempton.counterexample :
    ∃ F μ,
      Kempton.Admissible F ∧
        MeasureTheory.IsProbabilityMeasure μ ∧
          MeasureTheory.MeasurePreserving Kempton.shift μ μ ∧
            ¬∀ᵐ (a : Kempton.Seq) ∂μ, ∃ L, Filter.Tendsto (Kempton.growth F a) Filter.atTop (nhds L) := by
  sorry

end