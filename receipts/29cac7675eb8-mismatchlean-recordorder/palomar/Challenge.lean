module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 29cac7675eb8; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Mismatch.Threshold
--   Mismatch.Trajectory
--   Mismatch.OddTrace

theorem Mismatch.recordOrder :
    ∀ (n r o e p f : Nat),
      r ≤ n →
        o + e ≤ p + f →
          3 ^ o * n ≤ 2 ^ e →
            3 * 2 ^ f < 4 * 3 ^ p * r →
              o ≤ p ∧ 2 * o + f ≤ 2 * p + e ∧ (2 * o + f = 2 * p + e → o = p ∧ e = f ∧ 3 * 2 ^ e < 4 * 3 ^ o * n) := by
  sorry

theorem Mismatch.profile :
    ∀ (d L N n r o e p f : Nat),
      Mismatch.Threshold d L N →
        r ≤ n →
          o + e ≤ p + f →
            3 ^ o * n ≤ 2 ^ e →
              2 ^ d * r < 3 ^ d →
                3 * 2 ^ f < 4 * 3 ^ p * r →
                  2 * p ≤ f + L →
                    2 * o ≤ e + L ∧
                      d + o ≤ N ∧ (d + o = N → 2 * o = e + L) ∧ (2 * o = e + L → o = p ∧ e = f ∧ 3 * 2 ^ e < 4 * 3 ^ o * n) := by
  sorry

theorem Mismatch.firstPassage :
    ∀ (d L N n r o e p f : Nat) (y S : Nat → Nat),
      Mismatch.Threshold d L N →
        Mismatch.Trajectory n o e y S →
          2 ^ d * n < 3 ^ d →
            r ≤ n →
              o + e ≤ p + f →
                3 * 2 ^ f < 4 * 3 ^ p * r →
                  2 * p ≤ f + L →
                    3 ^ N < 2 ^ (d + S (N - d)) ∧ ((∀ (m : Nat), d + m < N → 2 ^ (d + S m) ≤ 3 ^ (d + m)) ↔ 2 * o = e + L) := by
  sorry

theorem Mismatch.oddFirstPassage :
    ∀ (d L N n r o e p f : Nat) (y S : Nat → Nat),
      Mismatch.Threshold d L N →
        Mismatch.OddTrace n o e y S →
          2 ^ d * (n + 1) < 3 ^ d →
            r ≤ n →
              o + e ≤ p + f →
                3 * 2 ^ f < 4 * 3 ^ p * r →
                  2 * p ≤ f + L →
                    3 ^ N < 2 ^ (d + S (N - d)) ∧ ((∀ (m : Nat), d + m < N → 2 ^ (d + S m) ≤ 3 ^ (d + m)) ↔ 2 * o = e + L) := by
  sorry

end