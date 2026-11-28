module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt e941f33a0a74; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   BealAbc.RadSq
--   BealPartial.BealFor
--   BealPartial.bealConjecture
--   BealLocal.TableD
--   BealLocal.rule5
--   BealLocal.rule7

theorem BealAbc.abc_sharp :
    ∀ {A B C x y z : ℕ},
      A ≠ 0 →
        B ≠ 0 →
          x ≠ 0 → y ≠ 0 → z ≠ 0 → A ^ x + B ^ y = C ^ z → (A * B * C) ^ (x * y * z) < (C ^ z) ^ (x * y + y * z + z * x) := by
  sorry

theorem BealAbc.beal_of_radSq :
    BealAbc.RadSq →
      ∀ {x y z : ℕ}, 3 ≤ x → 3 ≤ y → 3 ≤ z → 2 * (x * y + y * z + z * x) ≤ x * y * z → BealPartial.BealFor x y z := by
  sorry

theorem BealAbc.beal_of_radSq_ge_six :
    BealAbc.RadSq → ∀ {x y z : ℕ}, 6 ≤ x → 6 ≤ y → 6 ≤ z → BealPartial.BealFor x y z := by
  sorry

theorem BealAbc.bealConjecture_of_radSq :
    BealAbc.RadSq →
      (∀ (x y z : ℕ), 3 ≤ x → 3 ≤ y → 3 ≤ z → x * y * z < 2 * (x * y + y * z + z * x) → BealPartial.BealFor x y z) →
        BealPartial.bealConjecture := by
  sorry

theorem BealPartial.not_sum_of_three_dvd :
    ∀ {A B C x y z : ℕ},
      A ≠ 0 → B ≠ 0 → C ≠ 0 → 3 ∣ x → 3 ∣ y → 3 ∣ z → A ^ x + B ^ y ≠ C ^ z := by
  sorry

theorem BealPartial.not_sum_of_four_four_two :
    ∀ {A B C x y z : ℕ},
      A ≠ 0 → B ≠ 0 → 4 ∣ x → 4 ∣ y → 2 ∣ z → A ^ x + B ^ y ≠ C ^ z := by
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

theorem BealLocal.dvd_of_tableD :
    ∀ {p : ℕ} [Fact (Nat.Prime p)] {ex ey ez A B C x y z : ℕ},
      BealLocal.TableD p ex ey ez →
        x % (p - 1) = ex → y % (p - 1) = ey → z % (p - 1) = ez → A ^ x + B ^ y = C ^ z → p ∣ A * B * C := by
  sorry

theorem BealLocal.dvd_of_card_sub_one_dvd_yz :
    ∀ {p : ℕ} [Fact (Nat.Prime p)] {A B C x y z : ℕ},
      x ≠ 0 → p - 1 ∣ y → p - 1 ∣ z → A ^ x + B ^ y = C ^ z → p ∣ A * B * C := by
  sorry

theorem BealLocal.rule5_sound :
    ∀ {A B C x y z : ℕ},
      BealLocal.rule5 (x % 4) (y % 4) (z % 4) = true → A ^ x + B ^ y = C ^ z → 5 ∣ A * B * C := by
  sorry

theorem BealLocal.rule7_sound :
    ∀ {A B C x y z : ℕ},
      BealLocal.rule7 (x % 6) (y % 6) (z % 6) = true → A ^ x + B ^ y = C ^ z → 7 ∣ A * B * C := by
  sorry

theorem BealLocal.five_dvd_of_even :
    ∀ {A B C x y z : ℕ}, 2 ∣ x → 2 ∣ y → 2 ∣ z → A ^ x + B ^ y = C ^ z → 5 ∣ A * B * C := by
  sorry

theorem BealLocal.seven_dvd_of_three_dvd :
    ∀ {A B C x y z : ℕ}, 3 ∣ x → 3 ∣ y → 3 ∣ z → A ^ x + B ^ y = C ^ z → 7 ∣ A * B * C := by
  sorry

end