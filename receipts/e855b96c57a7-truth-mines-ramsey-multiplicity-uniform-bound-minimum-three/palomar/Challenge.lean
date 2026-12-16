module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt e855b96c57a7; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   RamseyMultiplicity.minimum
--   RamseyMultiplicity.multiplicity
--   RamseyMultiplicity.monoCount
--   RamseyMultiplicity.minDensity
--   RamseyMultiplicity.ratio
--   RamseyMultiplicity.neighbourhoodRatio
--   RamseyMultiplicity.combinedRatio
--   RamseyMultiplicity.d

theorem RamseyMultiplicity.minimum_three_five :
    RamseyMultiplicity.minimum 3 5 = 0 := by
  sorry

theorem RamseyMultiplicity.multiplicity_two :
    RamseyMultiplicity.multiplicity 2 = 1 := by
  sorry

theorem RamseyMultiplicity.minimum_attained :
    ∀ (t N : ℕ),
      ∃ E, RamseyMultiplicity.monoCount (↑E) t = RamseyMultiplicity.minimum t N := by
  sorry

theorem RamseyMultiplicity.minDensity_mono :
    ∀ (t : ℕ), Monotone (RamseyMultiplicity.minDensity t) := by
  sorry

theorem RamseyMultiplicity.tendsto_minDensity :
    ∀ (t : ℕ),
      Filter.Tendsto (RamseyMultiplicity.minDensity t) Filter.atTop (nhds (RamseyMultiplicity.multiplicity t)) := by
  sorry

theorem RamseyMultiplicity.multiplicity_uniform_neighbourhood :
    ∀ (t : ℕ),
      6 ≤ t → RamseyMultiplicity.multiplicity t < 76962364 / 100000000 * (2 / 2 ^ t.choose 2) := by
  sorry

theorem RamseyMultiplicity.multiplicity_uniform :
    ∀ (t : ℕ),
      6 ≤ t → RamseyMultiplicity.multiplicity t < 776365 / 1000000 * (2 / 2 ^ t.choose 2) := by
  sorry

theorem RamseyMultiplicity.multiplicity_large :
    ∀ (t : ℕ),
      64 ≤ t → RamseyMultiplicity.multiplicity t < 760438372 / 1000000000 * (2 / 2 ^ t.choose 2) := by
  sorry

theorem RamseyMultiplicity.multiplicity_le_ratio :
    ∀ (n : ℕ),
      1 ≤ n → RamseyMultiplicity.multiplicity (n + 1) ≤ ↑(RamseyMultiplicity.ratio n) * (2 / 2 ^ (n + 1).choose 2) := by
  sorry

theorem RamseyMultiplicity.multiplicity_le_neighbourhood :
    ∀ (t k : ℕ),
      2 ≤ t →
        2 ≤ k → RamseyMultiplicity.multiplicity t ≤ ↑(RamseyMultiplicity.neighbourhoodRatio t k) * (2 / 2 ^ t.choose 2) := by
  sorry

theorem RamseyMultiplicity.multiplicity_le_combined :
    ∀ (t : ℕ),
      2 ≤ t → RamseyMultiplicity.multiplicity t ≤ ↑(RamseyMultiplicity.combinedRatio t) * (2 / 2 ^ t.choose 2) := by
  sorry

theorem RamseyMultiplicity.ratio_le_peak :
    ∀ (n : ℕ), 5 ≤ n → RamseyMultiplicity.ratio n ≤ RamseyMultiplicity.ratio 11 := by
  sorry

theorem RamseyMultiplicity.ratio_peak :
    RamseyMultiplicity.ratio 11 =
      1922185718573554914036055405 / 2475880078570760549798248448 := by
  sorry

theorem RamseyMultiplicity.combined_peak :
    RamseyMultiplicity.combinedRatio 12 = RamseyMultiplicity.neighbourhoodRatio 12 12 ∧
      769 / 1000 < RamseyMultiplicity.combinedRatio 12 ∧ RamseyMultiplicity.combinedRatio 12 < 76962364 / 100000000 := by
  sorry

theorem RamseyMultiplicity.combined_lt_peak :
    ∀ (t : ℕ),
      6 ≤ t → t ≠ 12 → RamseyMultiplicity.combinedRatio t < RamseyMultiplicity.combinedRatio 12 := by
  sorry

theorem RamseyMultiplicity.neighbourhood_gain :
    ∀ (t : ℕ),
      10 ≤ t →
        2 ≤ t % 8 ∧ t % 8 ≤ 4 →
          RamseyMultiplicity.neighbourhoodRatio t t + RamseyMultiplicity.d (t / 2) / 3 < RamseyMultiplicity.ratio (t - 1) := by
  sorry

end