module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt f3fca9f6bfcd; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   OpenMath.Jukna2015SchnorrCounting.sepNum
--   OpenMath.Jukna2015SchnorrCounting.polySupport
--   OpenMath.Jukna2015SchnorrCounting.C01Plus
--   OpenMath.Jukna2015SchnorrCounting.CountsPoly
--   OpenMath.Jukna2015SchnorrCounting.C01
--   OpenMath.Jukna2015SchnorrCounting.liftPoly
--   OpenMath.Jukna2015SchnorrCounting.sts13
--   OpenMath.Jukna2015SchnorrCounting.CCompPlus
--   OpenMath.Jukna2015SchnorrCounting.CComp

theorem OpenMath.Jukna2015SchnorrCounting.theoremA_C01_bounds :
    ∀ {n : ℕ} (f : MvPolynomial (Fin n) ℕ),
      OpenMath.Jukna2015SchnorrCounting.sepNum (OpenMath.Jukna2015SchnorrCounting.polySupport f) ≤
          OpenMath.Jukna2015SchnorrCounting.C01Plus f ∧
        ((∃ C, C.IsConstFree ∧ OpenMath.Jukna2015SchnorrCounting.CountsPoly C f) →
          OpenMath.Jukna2015SchnorrCounting.C01Plus f ≤ OpenMath.Jukna2015SchnorrCounting.C01 f) := by
  sorry

theorem OpenMath.Jukna2015SchnorrCounting.corollaryB1_complexity_gap :
    have f :=
      OpenMath.Jukna2015SchnorrCounting.liftPoly OpenMath.Jukna2015SchnorrCounting.sts13;
    OpenMath.Jukna2015SchnorrCounting.C01 f ≤ 18 ∧
      25 ≤ OpenMath.Jukna2015SchnorrCounting.CCompPlus f ∧
        OpenMath.Jukna2015SchnorrCounting.CCompPlus f ≤ OpenMath.Jukna2015SchnorrCounting.CComp f := by
  sorry

end