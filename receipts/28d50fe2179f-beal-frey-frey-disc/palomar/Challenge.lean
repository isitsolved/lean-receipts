module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 28d50fe2179f; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   BealFrey.disc
--   BealFrey.c4
--   BealFrey.c6

theorem BealFrey.frey_disc :
    ∀ (a b : ℤ), BealFrey.disc 0 0 0 (3 * b) (-2 * a) = -1728 * (a ^ 2 + b ^ 3) := by
  sorry

theorem BealFrey.frey_c4c6_disc :
    ∀ (a b : ℤ),
      (-144 * b) ^ 3 - (1728 * a) ^ 2 = 1728 * (-1728 * (a ^ 2 + b ^ 3)) ∧ (-144 * b) ^ 3 = 1728 * b ^ 3 * -1728 := by
  sorry

theorem BealFrey.frey_c4 :
    ∀ (b : ℤ), BealFrey.c4 0 0 0 (3 * b) = -144 * b := by
  sorry

theorem BealFrey.frey_c6 :
    ∀ (a b : ℤ), BealFrey.c6 0 0 0 (3 * b) (-2 * a) = 1728 * a := by
  sorry

theorem BealFrey.disc_val2 :
    ∀ (c : ℤ), ¬2 ∣ c → 64 ∣ -1728 * c ∧ ¬128 ∣ -1728 * c := by
  sorry

theorem BealFrey.tate2_B_odd :
    ∀ (k m : ℤ), 2 ∣ 3 * (2 * m) ∧ 2 ∣ -2 * (2 * k + 1) ^ 2 ∧ ¬4 ∣ -2 * (2 * k + 1) ^ 2 := by
  sorry

theorem BealFrey.tate2_b3 :
    ∀ (k m : ℤ),
      2 ∣ 3 * (1 + (4 * m + 3)) ∧ 2 ∣ 1 + 3 * (4 * m + 3) - 2 * (2 * k) ^ 2 ∧ ¬4 ∣ 1 + 3 * (4 * m + 3) - 2 * (2 * k) ^ 2 := by
  sorry

theorem BealFrey.tate2_b1 :
    ∀ (k m : ℤ),
      4 ∣ 1 + 3 * (4 * m + 1) - 2 * (2 * k) ^ 2 ∧
        ¬8 ∣ 12 * (1 + 3 * (4 * m + 1) - 2 * (2 * k) ^ 2) - 9 * (1 + (4 * m + 1)) ^ 2 := by
  sorry

theorem BealFrey.disc_val3 :
    ∀ (c : ℤ), ¬3 ∣ c → 27 ∣ -1728 * c ∧ ¬81 ∣ -1728 * c := by
  sorry

theorem BealFrey.tate3_a6 :
    ∀ (a b : ℤ), 3 ∣ a * (a ^ 2 + 3 * b + 2) := by
  sorry

theorem BealFrey.tate3_rule :
    ∀ (B b : ZMod 9),
      3 * (B ^ 4 + b ^ 3) ≠ 0 →
        (B ^ 2 * (B ^ 4 + 3 * b + 2) = 0 ↔ 3 * B = 0 ∨ (B = 2 ∨ B = 7) ∧ 3 * b = 0 ∨ (B = 4 ∨ B = 5) ∧ 3 * (b - 1) = 0) := by
  sorry

theorem BealFrey.kraus2_c6 :
    ∀ (k : ℤ), 27 * (2 * k + 1) ^ 2 % 4 = 3 := by
  sorry

theorem BealFrey.cube_mod9 :
    ∀ (B b : ZMod 9), 3 * B ≠ 0 → B ^ 4 + b ^ 3 = 0 → B = 1 ∨ B = 8 := by
  sorry

theorem BealFrey.not_scalable3 :
    ∀ (b : ℤ), ¬3 ∣ b → ¬81 ∣ -144 * b := by
  sorry

theorem BealFrey.ramanujan_pos :
    ∀ (l a : ℤ), 2 ≤ l → a ^ 2 ≤ 4 * l → 0 < l + 1 - a ∧ 0 < l + 1 + a := by
  sorry

theorem BealFrey.exponent_bound_sq :
    ∀ (l a p : ℤ),
      2 ≤ l → a ^ 2 ≤ 4 * l → Prime p → p ∣ (l + 1) ^ 2 - a ^ 2 → p ≤ l + 1 ∨ (p - (l + 1)) ^ 2 ≤ 4 * l := by
  sorry

end