module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 8c45f3d8399c; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   OpenMath.PalvolgyiLeafBalance.CP
--   OpenMath.PalvolgyiLeafBalance.CP1
--   OpenMath.PalvolgyiLeafBalance.CP0

theorem OpenMath.PalvolgyiLeafBalance.corollary2_no_improvement_CP1 :
    ∀ (c b : ℚ),
      c < 3 / 2 ∨ c = 3 / 2 ∧ 0 < b →
        ∀ (M : ℕ),
          ∃ n f,
            M ≤ OpenMath.PalvolgyiLeafBalance.CP f ∧
              ↑(OpenMath.PalvolgyiLeafBalance.CP1 f) / ↑(OpenMath.PalvolgyiLeafBalance.CP0 f) = 3 / 2 ∧
                c * ↑(OpenMath.PalvolgyiLeafBalance.CP0 f) - b < ↑(OpenMath.PalvolgyiLeafBalance.CP1 f) := by
  sorry

theorem OpenMath.PalvolgyiLeafBalance.corollary2_not_tendsto_one :
    ¬∀ (ε : ℚ),
        0 < ε →
          ∃ M,
            ∀ (n : ℕ) (f : (Fin n → Bool) → (Fin n → Bool) → Bool),
              M ≤ OpenMath.PalvolgyiLeafBalance.CP f →
                |↑(OpenMath.PalvolgyiLeafBalance.CP0 f) / ↑(OpenMath.PalvolgyiLeafBalance.CP1 f) - 1| < ε := by
  sorry

end