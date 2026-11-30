module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 4661ca0a107e; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   PeakSets.peakCount
--   PeakSets.IsConjecturedForm
--   PeakSets.IsMaximizer
--   PeakSets.EquidistributionB
--   PeakSets.EquidistributionConjectureB
--   PeakSets.kappa
--   PeakSets.badSet
--   PeakSets.goodSet

theorem PeakSets.peakCount_4_7_11_15 :
    PeakSets.peakCount {4, 7, 11, 15} 18 = 7682964258816 := by
  sorry

theorem PeakSets.peakCount_4_8_12_15 :
    PeakSets.peakCount {4, 8, 12, 15} 18 = 7682964258816 := by
  sorry

theorem PeakSets.peakCount_4_8_11_15 :
    PeakSets.peakCount {4, 8, 11, 15} 18 = 7650451128320 := by
  sorry

theorem PeakSets.peakCount_le_of_card_eq_four :
    ∀ (S : Finset ℕ), S.card = 4 → PeakSets.peakCount S 18 ≤ 7682964258816 := by
  sorry

theorem PeakSets.isConjecturedForm_4_4_3_4_4 :
    PeakSets.IsConjecturedForm 3 [4, 4, 3, 4, 4] := by
  sorry

theorem PeakSets.isMaximizer_4_7_11_15 :
    PeakSets.IsMaximizer {4, 7, 11, 15} 18 := by
  sorry

theorem PeakSets.not_isMaximizer_4_8_11_15 :
    ¬PeakSets.IsMaximizer {4, 8, 11, 15} 18 := by
  sorry

theorem PeakSets.equidistributionB_18_4_false :
    ¬PeakSets.EquidistributionB 18 4 := by
  sorry

theorem PeakSets.equidistributionConjectureB_false :
    ¬PeakSets.EquidistributionConjectureB := by
  sorry

theorem PeakSets.isConjecturedForm_badSet :
    ∀ (m : ℕ),
      PeakSets.IsConjecturedForm 3 (PeakSets.kappa (PeakSets.badSet m) (3 * m + 15)) := by
  sorry

theorem PeakSets.peakCount_ratio :
    ∀ (m : ℕ),
      1 ≤ m →
        89559 * PeakSets.peakCount (PeakSets.badSet m) (3 * m + 15) =
          89180 * PeakSets.peakCount (PeakSets.goodSet m) (3 * m + 15) := by
  sorry

theorem PeakSets.peakCount_badSet_lt :
    ∀ (m : ℕ),
      1 ≤ m → PeakSets.peakCount (PeakSets.badSet m) (3 * m + 15) < PeakSets.peakCount (PeakSets.goodSet m) (3 * m + 15) := by
  sorry

theorem PeakSets.not_isMaximizer_badSet :
    ∀ (m : ℕ), 1 ≤ m → ¬PeakSets.IsMaximizer (PeakSets.badSet m) (3 * m + 15) := by
  sorry

theorem PeakSets.equidistributionB_family_false :
    ∀ (m : ℕ), 1 ≤ m → ¬PeakSets.EquidistributionB (3 * m + 15) (m + 3) := by
  sorry

theorem PeakSets.equidistributionB_false_infinite :
    ∀ (N : ℕ), ∃ n s, N ≤ n ∧ 0 < s ∧ ¬PeakSets.EquidistributionB n s := by
  sorry

end