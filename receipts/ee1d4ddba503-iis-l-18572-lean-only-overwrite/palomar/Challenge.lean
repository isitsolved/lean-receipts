module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt ee1d4ddba503; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   RotatingStars.samePoint
--   RotatingStars.angle

theorem RotatingStars.only_overwrite :
    ∀ {m n i j : ℕ},
      0 < m →
        m < n →
          i < m →
            j < n →
              (RotatingStars.samePoint (RotatingStars.angle n j) (RotatingStars.angle m i) ↔ m = 1 ∧ n = 2 ∧ i = 0 ∧ j = 1) := by
  sorry

end