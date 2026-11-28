module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 4cd4049fb3c5; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   OpenMath.OeisA158960.physHermite
--   OpenMath.OeisA158960.a158960

theorem OpenMath.OeisA158960.hasler_conjecture_A158960 :
    ∀ (n : ℕ),
      (Polynomial.eval (1 / 5) (OpenMath.OeisA158960.physHermite n)).den = 5 ^ n ∧
        (Polynomial.eval (1 / 5) (OpenMath.OeisA158960.physHermite n)).num = OpenMath.OeisA158960.a158960 n := by
  sorry

theorem OpenMath.OeisA158960.hermiteEval_eq_div :
    ∀ (n : ℕ),
      Polynomial.eval (1 / 5) (OpenMath.OeisA158960.physHermite n) = ↑(OpenMath.OeisA158960.a158960 n) / 5 ^ n := by
  sorry

theorem OpenMath.OeisA158960.a158960_mod_five :
    ∀ (n : ℕ), OpenMath.OeisA158960.a158960 n % 5 = 2 ^ n % 5 := by
  sorry

end