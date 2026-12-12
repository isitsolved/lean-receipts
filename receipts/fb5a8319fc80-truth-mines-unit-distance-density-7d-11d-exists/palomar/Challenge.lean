module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt fb5a8319fc80; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   UnitDistanceDensity7D11D.IsMeasurableUnitDistanceColoring
--   UnitDistanceDensity7D11D.Space
--   UnitDistanceDensity7D11D.IsUnitDistanceAvoiding
--   UnitDistanceDensity7D11D.upperCubeDensity
--   UnitDistanceDensity7D11D.unitDistanceSupremeDensity
--   UnitDistanceDensity7D11D.measurableChromaticNumber

theorem UnitDistanceDensity7D11D.exists_measurableUnitDistanceColoring :
    ∀ (d : ℕ),
      ∃ k c, UnitDistanceDensity7D11D.IsMeasurableUnitDistanceColoring k c := by
  sorry

theorem UnitDistanceDensity7D11D.upperCubeDensity_dim7_le_1833_div_200000 :
    ∀ {A : Set (UnitDistanceDensity7D11D.Space 7)},
      MeasureTheory.NullMeasurableSet A MeasureTheory.volume →
        UnitDistanceDensity7D11D.IsUnitDistanceAvoiding A → UnitDistanceDensity7D11D.upperCubeDensity A ≤ 1833 / 200000 := by
  sorry

theorem UnitDistanceDensity7D11D.unitDistanceSupremeDensity_dim7_le_1833_div_200000 :
    UnitDistanceDensity7D11D.unitDistanceSupremeDensity
        7 ≤
      1833 / 200000 := by
  sorry

theorem UnitDistanceDensity7D11D.not_exists_measurableUnitDistanceColoring_dim7_of_lt_110 :
    ∀ {k : ℕ},
      k < 110 → ¬∃ c, UnitDistanceDensity7D11D.IsMeasurableUnitDistanceColoring k c := by
  sorry

theorem UnitDistanceDensity7D11D.measurableChromaticNumber_dim7_ge_110 :
    110 ≤
      UnitDistanceDensity7D11D.measurableChromaticNumber 7 := by
  sorry

theorem UnitDistanceDensity7D11D.upperCubeDensity_dim11_le_3333_div_5000000 :
    ∀ {A : Set (UnitDistanceDensity7D11D.Space 11)},
      MeasureTheory.NullMeasurableSet A MeasureTheory.volume →
        UnitDistanceDensity7D11D.IsUnitDistanceAvoiding A → UnitDistanceDensity7D11D.upperCubeDensity A ≤ 3333 / 5000000 := by
  sorry

theorem UnitDistanceDensity7D11D.unitDistanceSupremeDensity_dim11_le_3333_div_5000000 :
    UnitDistanceDensity7D11D.unitDistanceSupremeDensity
        11 ≤
      3333 / 5000000 := by
  sorry

theorem UnitDistanceDensity7D11D.not_exists_measurableUnitDistanceColoring_dim11_of_lt_1501 :
    ∀ {k : ℕ},
      k < 1501 → ¬∃ c, UnitDistanceDensity7D11D.IsMeasurableUnitDistanceColoring k c := by
  sorry

theorem UnitDistanceDensity7D11D.measurableChromaticNumber_dim11_ge_1501 :
    1501 ≤
      UnitDistanceDensity7D11D.measurableChromaticNumber 11 := by
  sorry

end