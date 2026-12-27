module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 3145bac605af; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Iannucci.excess

theorem Iannucci.quotient_sq :
    ∀ {p q M d a : ℤ} {J : ℕ},
      2 ≤ d →
        p = M + d →
          d < M →
            p < q →
              a + p * q = M * (1 + p + q) →
                ↑J * q ≤ a →
                  a < (↑J + 1) * q → (∀ i ≤ J, ∃ u v, a = ↑i * q + u * p + M + v ∧ 0 < v ∧ v < d) → (↑J + 1) ^ 2 < d := by
  sorry

theorem Iannucci.strong :
    ∀ {k p q : ℕ},
      1 ≤ k →
        Nat.Prime p →
          Nat.Prime q →
            2 < p →
              p < q →
                (2 ^ k * p * q).Weird →
                  have M := 2 ^ (k + 1) - 1;
                  have a := Iannucci.excess (2 ^ k * p * q);
                  M < a ∧ 3 * a < M * (M + 3) := by
  sorry

theorem Iannucci.conjecture_six :
    ∀ {k p q : ℕ},
      1 ≤ k →
        Nat.Prime p →
          Nat.Prime q →
            2 < p →
              p < q →
                (2 ^ k * p * q).Weird →
                  have M := 2 ^ (k + 1) - 1;
                  have a := Iannucci.excess (2 ^ k * p * q);
                  M < a ∧ 3 * a < (M + 1) * (M + 2) := by
  sorry

end