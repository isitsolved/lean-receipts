module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 4ab676ee404e; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   OpenMath.Hansel1992OneLetterFactorization.HasZeroOneCoeffs
--   OpenMath.Hansel1992OneLetterFactorization.Pm
--   OpenMath.Hansel1992OneLetterFactorization.Qm
--   OpenMath.Hansel1992OneLetterFactorization.geomSum
--   OpenMath.Hansel1992OneLetterFactorization.IsOneLetterCodeFactorization
--   OpenMath.Hansel1992OneLetterFactorization.IsPositiveFactorization

theorem OpenMath.Hansel1992OneLetterFactorization.infinite_family_counterexample :
    ∀ (m : ℕ),
      1 ≤ m →
        OpenMath.Hansel1992OneLetterFactorization.HasZeroOneCoeffs (OpenMath.Hansel1992OneLetterFactorization.Pm m) ∧
          OpenMath.Hansel1992OneLetterFactorization.Pm m * OpenMath.Hansel1992OneLetterFactorization.Qm m =
              OpenMath.Hansel1992OneLetterFactorization.geomSum (12 * m - 1) ∧
            OpenMath.Hansel1992OneLetterFactorization.IsOneLetterCodeFactorization (12 * m)
                (OpenMath.Hansel1992OneLetterFactorization.Qm m) (OpenMath.Hansel1992OneLetterFactorization.Pm m) ∧
              (∀ j < m, (OpenMath.Hansel1992OneLetterFactorization.Qm m).coeff (12 * j + 3) = -1) ∧
                ¬OpenMath.Hansel1992OneLetterFactorization.HasZeroOneCoeffs
                      (OpenMath.Hansel1992OneLetterFactorization.Qm m) ∧
                  ¬OpenMath.Hansel1992OneLetterFactorization.IsPositiveFactorization
                      (OpenMath.Hansel1992OneLetterFactorization.Qm m) (OpenMath.Hansel1992OneLetterFactorization.Pm m) := by
  sorry

theorem OpenMath.Hansel1992OneLetterFactorization.sanity_positive_factorization_n5 :
    have P :=
      1 + Polynomial.X ^ 2 + Polynomial.X ^ 4;
    have Q := 1 + Polynomial.X;
    P * Q = OpenMath.Hansel1992OneLetterFactorization.geomSum 5 ∧
      OpenMath.Hansel1992OneLetterFactorization.HasZeroOneCoeffs P ∧
        OpenMath.Hansel1992OneLetterFactorization.HasZeroOneCoeffs Q ∧
          OpenMath.Hansel1992OneLetterFactorization.IsOneLetterCodeFactorization 6 Q P ∧
            OpenMath.Hansel1992OneLetterFactorization.IsPositiveFactorization Q P := by
  sorry

end