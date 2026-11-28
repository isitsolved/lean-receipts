module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt e32a2bef155e; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   BealPartial.BealFor
--   BealPartial.bealConjecture

theorem BealPartial.not_sum_of_three_dvd :
    ∀ {A B C x y z : ℕ},
      A ≠ 0 → B ≠ 0 → C ≠ 0 → 3 ∣ x → 3 ∣ y → 3 ∣ z → A ^ x + B ^ y ≠ C ^ z := by
  sorry

theorem BealPartial.not_sum_of_four_four_two :
    ∀ {A B C x y z : ℕ},
      A ≠ 0 → B ≠ 0 → 4 ∣ x → 4 ∣ y → 2 ∣ z → A ^ x + B ^ y ≠ C ^ z := by
  sorry

theorem BealPartial.not_sum_of_common_dvd :
    FermatLastTheorem →
      ∀ {A B C x y z g : ℕ}, A ≠ 0 → B ≠ 0 → C ≠ 0 → 3 ≤ g → g ∣ x → g ∣ y → g ∣ z → A ^ x + B ^ y ≠ C ^ z := by
  sorry

theorem BealPartial.coprime_of_gcd_eq_one :
    ∀ {A B C x y z : ℕ},
      x ≠ 0 → y ≠ 0 → z ≠ 0 → A ^ x + B ^ y = C ^ z → A.gcd (B.gcd C) = 1 → A.Coprime B ∧ A.Coprime C ∧ B.Coprime C := by
  sorry

theorem BealPartial.bealConjecture_of_reduced :
    (∀ (p q r : ℕ),
        p = 4 ∨ Nat.Prime p ∧ Odd p →
          q = 4 ∨ Nat.Prime q ∧ Odd q → r = 4 ∨ Nat.Prime r ∧ Odd r → BealPartial.BealFor p q r) →
      BealPartial.bealConjecture := by
  sorry

theorem BealPartial.abc_quality_bound :
    ∀ {A B C x y z m : ℕ},
      A ≠ 0 → B ≠ 0 → m ≤ x → m ≤ y → m ≤ z → A ^ x + B ^ y = C ^ z → (A * B * C) ^ m < (C ^ z) ^ 3 := by
  sorry

theorem BealPartial.gcd_sum_cubes_factors :
    ∀ {A B : ℤ}, IsCoprime A B → ↑((A + B).gcd (A ^ 2 - A * B + B ^ 2)) ∣ 3 := by
  sorry

end