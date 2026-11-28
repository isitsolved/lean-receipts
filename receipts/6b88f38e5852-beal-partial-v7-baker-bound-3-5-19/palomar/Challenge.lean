module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 6b88f38e5852; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   BealBaker.BakerAbc
--   BealBakerBound.g
--   BealAbc.rad
--   BealAbc.RadSq
--   BealPartial.BealFor
--   BealPartial.bealConjecture
--   BealLocal.rule7

theorem BealBakerBound.baker_bound_3_5_19 :
    BealBaker.BakerAbc →
      ∀ {A B C x y z : ℕ},
        0 < A →
          0 < B →
            3 ≤ x →
              3 ≤ y →
                3 ≤ z →
                  x * y * z = 285 →
                    x * y + y * z + z * x = 167 → A ^ x + B ^ y = C ^ z → A.gcd (B.gcd C) = 1 → C ^ z < 10 ^ 56 := by
  sorry

theorem BealBakerBound.g_le_rad :
    ∀ (m : ℕ), BealBakerBound.g m.primeFactors.card ≤ BealAbc.rad m := by
  sorry

theorem BealBakerBound.pow_div_factorial_cube_le :
    ∀ {L : ℝ},
      0 ≤ L → ∀ (w : ℕ), (L ^ w / ↑w.factorial) ^ 3 ≤ 3 ^ (3 * w) * Real.exp L := by
  sorry

theorem BealBaker.radSq_of_baker :
    BealBaker.BakerAbc → BealAbc.RadSq := by
  sorry

theorem BealBaker.beal_of_baker :
    BealBaker.BakerAbc →
      ∀ {x y z : ℕ}, 3 ≤ x → 3 ≤ y → 3 ≤ z → 2 * (x * y + y * z + z * x) ≤ x * y * z → BealPartial.BealFor x y z := by
  sorry

theorem BealBaker.baker_unrestricted_false :
    ¬∀ (a b c : ℕ),
        0 < a →
          0 < b →
            a + b = c →
              a.Coprime b →
                ↑c <
                  6 / 5 * ↑(BealAbc.rad (a * b * c)) * Real.log ↑(BealAbc.rad (a * b * c)) ^ (a * b * c).primeFactors.card /
                    ↑(a * b * c).primeFactors.card.factorial := by
  sorry

theorem baker_implies_rad_sq :
    ∀ {c N : ℝ},
      1 ≤ N → ∀ {ω : ℕ}, 1 ≤ ω → c < 6 / 5 * N * Real.log N ^ ω / ↑ω.factorial → c < N ^ 2 := by
  sorry

theorem BealSieve.filter_sound :
    ∀ {S P Q sp sq : ℤ} {es ep eq : ℕ},
      S ^ es = sp * P ^ ep + sq * Q ^ eq → ∀ (m : ℕ), ∃ t, t ^ es = ↑sp * ↑P ^ ep + ↑sq * ↑Q ^ eq := by
  sorry

theorem BealSieve.mordell_i :
    ∀ {A B C : ℤ} {m r : ℕ},
      C ≠ 0 → A ^ 3 + B ^ 4 = C ^ (6 * m + r) → (↑B ^ 2 / ↑C ^ (3 * m)) ^ 2 = (-↑A / ↑C ^ (2 * m)) ^ 3 + ↑C ^ r := by
  sorry

theorem BealSieve.mordell_ii :
    ∀ {A B C : ℤ} {m r : ℕ},
      B ≠ 0 → A ^ 3 + B ^ (6 * m + r) = C ^ 4 → (↑C ^ 2 / ↑B ^ (3 * m)) ^ 2 = (↑A / ↑B ^ (2 * m)) ^ 3 + ↑B ^ r := by
  sorry

theorem BealSieve.mordell_iii :
    ∀ {A B C : ℤ} {m r : ℕ},
      B ≠ 0 → A ^ 4 + B ^ (6 * m + r) = C ^ 3 → (↑A ^ 2 / ↑B ^ (3 * m)) ^ 2 = (↑C / ↑B ^ (2 * m)) ^ 3 - ↑B ^ r := by
  sorry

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

theorem BealLocal.rule7_sound :
    ∀ {A B C x y z : ℕ},
      BealLocal.rule7 (x % 6) (y % 6) (z % 6) = true → A ^ x + B ^ y = C ^ z → 7 ∣ A * B * C := by
  sorry

end