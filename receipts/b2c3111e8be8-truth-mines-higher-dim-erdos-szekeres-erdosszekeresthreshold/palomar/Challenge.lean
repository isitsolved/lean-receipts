module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt b2c3111e8be8; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   HigherDimErdosSzekeres.erdosSzekeresThreshold
--   HigherDimErdosSzekeres.convexHoleThreshold

theorem HigherDimErdosSzekeres.erdosSzekeresThreshold_le_convexHoleThreshold :
    ∀ (dim size : ℕ),
      HigherDimErdosSzekeres.erdosSzekeresThreshold dim size ≤ HigherDimErdosSzekeres.convexHoleThreshold dim size := by
  sorry

theorem HigherDimErdosSzekeres.erdosSzekeresThreshold_five_nine_ge :
    ↑13 ≤ HigherDimErdosSzekeres.erdosSzekeresThreshold 5 9 := by
  sorry

theorem HigherDimErdosSzekeres.convexHoleThreshold_five_nine_ge :
    ↑13 ≤ HigherDimErdosSzekeres.convexHoleThreshold 5 9 := by
  sorry

theorem HigherDimErdosSzekeres.erdosSzekeresThreshold_four_eight_ge :
    ↑13 ≤ HigherDimErdosSzekeres.erdosSzekeresThreshold 4 8 := by
  sorry

theorem HigherDimErdosSzekeres.convexHoleThreshold_four_eight_ge :
    ↑13 ≤ HigherDimErdosSzekeres.convexHoleThreshold 4 8 := by
  sorry

theorem HigherDimErdosSzekeres.erdosSzekeresThreshold_four_nine_ge :
    ↑15 ≤ HigherDimErdosSzekeres.erdosSzekeresThreshold 4 9 := by
  sorry

theorem HigherDimErdosSzekeres.convexHoleThreshold_four_nine_ge :
    ↑15 ≤ HigherDimErdosSzekeres.convexHoleThreshold 4 9 := by
  sorry

theorem HigherDimErdosSzekeres.erdosSzekeresThreshold_three_seven_ge :
    ↑13 ≤ HigherDimErdosSzekeres.erdosSzekeresThreshold 3 7 := by
  sorry

theorem HigherDimErdosSzekeres.convexHoleThreshold_three_seven_ge :
    ↑13 ≤ HigherDimErdosSzekeres.convexHoleThreshold 3 7 := by
  sorry

theorem HigherDimErdosSzekeres.erdosSzekeresThreshold_three_eight_ge :
    ↑17 ≤ HigherDimErdosSzekeres.erdosSzekeresThreshold 3 8 := by
  sorry

theorem HigherDimErdosSzekeres.convexHoleThreshold_three_eight_ge :
    ↑17 ≤ HigherDimErdosSzekeres.convexHoleThreshold 3 8 := by
  sorry

theorem HigherDimErdosSzekeres.erdosSzekeresThreshold_three_nine_ge :
    ↑20 ≤ HigherDimErdosSzekeres.erdosSzekeresThreshold 3 9 := by
  sorry

theorem HigherDimErdosSzekeres.convexHoleThreshold_three_nine_ge :
    ↑20 ≤ HigherDimErdosSzekeres.convexHoleThreshold 3 9 := by
  sorry

theorem HigherDimErdosSzekeres.erdosSzekeresThreshold_three_ten_ge :
    ↑21 ≤ HigherDimErdosSzekeres.erdosSzekeresThreshold 3 10 := by
  sorry

theorem HigherDimErdosSzekeres.convexHoleThreshold_three_ten_ge :
    ↑21 ≤ HigherDimErdosSzekeres.convexHoleThreshold 3 10 := by
  sorry

end