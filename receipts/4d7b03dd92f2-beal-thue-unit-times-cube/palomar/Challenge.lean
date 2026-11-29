module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 4d7b03dd92f2; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   BealThueReduction.mul

theorem BealThueReduction.unit_times_cube :
    ∀ (d e f u v : ℤ),
      BealThueReduction.mul d (e, f) (BealThueReduction.mul d (u, v) (BealThueReduction.mul d (u, v) (u, v))) =
        (e * u ^ 3 + 3 * f * d * u ^ 2 * v + 3 * e * d * u * v ^ 2 + f * d ^ 2 * v ^ 3,
          f * u ^ 3 + 3 * e * u ^ 2 * v + 3 * f * d * u * v ^ 2 + e * d * v ^ 3) := by
  sorry

theorem BealThueReduction.cube :
    ∀ (d u v : ℤ),
      BealThueReduction.mul d (u, v) (BealThueReduction.mul d (u, v) (u, v)) =
        (u ^ 3 + 3 * d * u * v ^ 2, 3 * u ^ 2 * v + d * v ^ 3) := by
  sorry

theorem BealThueReduction.norm_mul :
    ∀ (d : ℤ) (x y : ℤ × ℤ),
      (BealThueReduction.mul d x y).1 ^ 2 - d * (BealThueReduction.mul d x y).2 ^ 2 =
        (x.1 ^ 2 - d * x.2 ^ 2) * (y.1 ^ 2 - d * y.2 ^ 2) := by
  sorry

end