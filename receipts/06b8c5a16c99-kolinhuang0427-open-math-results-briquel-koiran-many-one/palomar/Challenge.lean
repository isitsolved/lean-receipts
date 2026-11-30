module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 06b8c5a16c99; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   OpenMath.Briquel2009PartialPermanent.IsZeroOne
--   OpenMath.Briquel2009PartialPermanent.sigmaMatrix
--   OpenMath.Briquel2009PartialPermanent.tau
--   OpenMath.Briquel2009PartialPermanent.partialPerm
--   OpenMath.Briquel2009PartialPermanent.per
--   OpenMath.Briquel2009PartialPermanent.sigmaSize

theorem OpenMath.Briquel2009PartialPermanent.briquel_koiran_many_one_reduction :
    ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ},
      OpenMath.Briquel2009PartialPermanent.IsZeroOne A →
        OpenMath.Briquel2009PartialPermanent.IsZeroOne (OpenMath.Briquel2009PartialPermanent.sigmaMatrix A) ∧
          OpenMath.Briquel2009PartialPermanent.tau
              (OpenMath.Briquel2009PartialPermanent.partialPerm (OpenMath.Briquel2009PartialPermanent.sigmaMatrix A)) =
            OpenMath.Briquel2009PartialPermanent.per A := by
  sorry

theorem OpenMath.Briquel2009PartialPermanent.reduction_complexity_bounds :
    ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ},
      OpenMath.Briquel2009PartialPermanent.IsZeroOne A →
        (OpenMath.Briquel2009PartialPermanent.sigmaSize n = if n = 0 then 1 else n ^ 3 + n) ∧
          (1 ≤ n →
            n ^ 3 ≤
                Nat.log 2
                  (OpenMath.Briquel2009PartialPermanent.partialPerm (OpenMath.Briquel2009PartialPermanent.sigmaMatrix A)) ∧
              Nat.fib (2 * n ^ 2 + 2) ≤
                OpenMath.Briquel2009PartialPermanent.partialPerm (OpenMath.Briquel2009PartialPermanent.sigmaMatrix A)) := by
  sorry

end