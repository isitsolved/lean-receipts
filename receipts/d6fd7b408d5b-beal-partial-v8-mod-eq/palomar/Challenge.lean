module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt d6fd7b408d5b; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   BealPartial.BealFor
--   BealPartial.bealConjecture

theorem BealCongr.mod_eq :
    ∀ {A B C x y z l : ℕ},
      A ^ x + B ^ y = C ^ z → ((A % l) ^ x % l + (B % l) ^ y % l) % l = (C % l) ^ z % l := by
  sorry

theorem BealCongr.cong_3_4_13_C_mod13 :
    ∀ {A B C : ℕ}, A ^ 3 + B ^ 4 = C ^ 13 → C % 13 ∉ [7] := by
  sorry

theorem BealCongr.cong_3_4_17_C_mod13 :
    ∀ {A B C : ℕ}, A ^ 3 + B ^ 4 = C ^ 17 → C % 13 ∉ [11] := by
  sorry

theorem BealCongr.cong_3_4_19_C_mod13 :
    ∀ {A B C : ℕ}, A ^ 3 + B ^ 4 = C ^ 19 → C % 13 ∉ [6] := by
  sorry

theorem BealCongr.cong_3_4_23_C_mod13 :
    ∀ {A B C : ℕ}, A ^ 3 + B ^ 4 = C ^ 23 → C % 13 ∉ [2] := by
  sorry

theorem BealCongr.cong_3_4_13_A_mod53 :
    ∀ {A B C : ℕ}, A ^ 3 + B ^ 4 = C ^ 13 → A % 53 ∉ [5, 8, 10, 20, 26, 34, 41, 47, 51] := by
  sorry

theorem BealCongr.cong_3_4_23_A_mod277 :
    ∀ {A B C : ℕ}, A ^ 3 + B ^ 4 = C ^ 23 → A % 277 ∉ [90, 191, 273] := by
  sorry

theorem BealCongr.cong_3_5_7_C_mod31 :
    ∀ {A B C : ℕ}, A ^ 3 + B ^ 5 = C ^ 7 → C % 31 ∉ [14, 17] := by
  sorry

theorem BealCongr.cong_3_5_7_A_mod71 :
    ∀ {A B C : ℕ}, A ^ 3 + B ^ 5 = C ^ 7 → A % 71 ∉ [2, 18, 33, 38, 53, 69] := by
  sorry

theorem BealCongr.cong_3_5_7_B_mod43 :
    ∀ {A B C : ℕ}, A ^ 3 + B ^ 5 = C ^ 7 → B % 43 ∉ [18, 19, 24, 25] := by
  sorry

theorem BealCongr.cong_3_5_11_C_mod31 :
    ∀ {A B C : ℕ}, A ^ 3 + B ^ 5 = C ^ 11 → C % 31 ∉ [10, 21] := by
  sorry

theorem BealCongr.cong_3_5_11_B_mod67 :
    ∀ {A B C : ℕ}, A ^ 3 + B ^ 5 = C ^ 11 → B % 67 ∉ [4, 11, 21, 46, 56, 63] := by
  sorry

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

theorem BealSieve.mordell_i :
    ∀ {A B C : ℤ} {m r : ℕ},
      C ≠ 0 → A ^ 3 + B ^ 4 = C ^ (6 * m + r) → (↑B ^ 2 / ↑C ^ (3 * m)) ^ 2 = (-↑A / ↑C ^ (2 * m)) ^ 3 + ↑C ^ r := by
  sorry

theorem BealAbc.abc_sharp :
    ∀ {A B C x y z : ℕ},
      A ≠ 0 →
        B ≠ 0 →
          x ≠ 0 → y ≠ 0 → z ≠ 0 → A ^ x + B ^ y = C ^ z → (A * B * C) ^ (x * y * z) < (C ^ z) ^ (x * y + y * z + z * x) := by
  sorry

theorem BealPartial.bealConjecture_of_reduced :
    (∀ (p q r : ℕ),
        p = 4 ∨ Nat.Prime p ∧ Odd p →
          q = 4 ∨ Nat.Prime q ∧ Odd q → r = 4 ∨ Nat.Prime r ∧ Odd r → BealPartial.BealFor p q r) →
      BealPartial.bealConjecture := by
  sorry

end