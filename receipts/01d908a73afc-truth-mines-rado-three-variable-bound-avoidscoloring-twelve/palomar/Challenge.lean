module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 01d908a73afc; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   RadoBoundedness.RadoCondition
--   RadoBoundedness.AvoidsColoring
--   RadoBoundedness.minColours

theorem RadoBoundedness.avoidsColoring_twelve :
    ∀ (a : Fin 3 → ℤ),
      ¬RadoBoundedness.RadoCondition a → RadoBoundedness.AvoidsColoring a 12 := by
  sorry

theorem RadoBoundedness.minColours_le_twelve :
    ∀ (a : Fin 3 → ℤ),
      ¬RadoBoundedness.RadoCondition a → RadoBoundedness.minColours a ≤ 12 := by
  sorry

theorem RadoBoundedness.not_rado_one_fourteen_neg_two :
    ¬RadoBoundedness.RadoCondition ![1, 14, -2] := by
  sorry

theorem RadoBoundedness.minColours_one_fourteen_neg_two_ge_five :
    5 ≤ RadoBoundedness.minColours ![1, 14, -2] := by
  sorry

theorem RadoBoundedness.minColours_one_fourteen_neg_two_le_six :
    RadoBoundedness.minColours ![1, 14, -2] ≤ 6 := by
  sorry

theorem RadoBoundedness.avoidsColoring_four_of_coeff_le_eight :
    ∀ (a : Fin 3 → ℤ),
      (∀ (i : Fin 3), a i ≠ 0 ∧ |a i| ≤ 8) → ¬RadoBoundedness.RadoCondition a → RadoBoundedness.AvoidsColoring a 4 := by
  sorry

theorem RadoBoundedness.minColours_le_four_of_coeff_le_eight :
    ∀ (a : Fin 3 → ℤ),
      (∀ (i : Fin 3), a i ≠ 0 ∧ |a i| ≤ 8) → ¬RadoBoundedness.RadoCondition a → RadoBoundedness.minColours a ≤ 4 := by
  sorry

theorem RadoBoundedness.minColours_le_eleven_of_height_le_ten_pow_126 :
    ∀ (a : Fin 3 → ℤ),
      ¬RadoBoundedness.RadoCondition a → (∀ (i : Fin 3), (a i).natAbs ≤ 10 ^ 126) → RadoBoundedness.minColours a ≤ 11 := by
  sorry

theorem RadoBoundedness.exists_abc_quality_gt_seventeen_fifths :
    ∀ (a : Fin 3 → ℤ),
      ¬RadoBoundedness.RadoCondition a →
        11 < RadoBoundedness.minColours a →
          ∃ x y, 0 < x ∧ 0 < y ∧ x.Coprime y ∧ UniqueFactorizationMonoid.radical (x * y * (x + y)) ^ 17 < (x + y) ^ 5 := by
  sorry

theorem RadoBoundedness.minColours_le_eleven_of_abc_seventeen_fifths :
    (∀ (x y : ℕ),
        0 < x → 0 < y → x.Coprime y → (x + y) ^ 5 ≤ UniqueFactorizationMonoid.radical (x * y * (x + y)) ^ 17) →
      ∀ (a : Fin 3 → ℤ), ¬RadoBoundedness.RadoCondition a → RadoBoundedness.minColours a ≤ 11 := by
  sorry

theorem RadoBoundedness.minColours_le_eleven_of_small_pair_gcd :
    ∀ (a : Fin 3 → ℤ),
      ¬RadoBoundedness.RadoCondition a →
        (∃ i j, i ≠ j ∧ (a i).natAbs.gcd (a j).natAbs ≤ 10 ^ 24 * ((a 0).natAbs.gcd (a 1).natAbs).gcd (a 2).natAbs) →
          RadoBoundedness.minColours a ≤ 11 := by
  sorry

theorem RadoBoundedness.minColours_le_eleven_of_fourth_power_free_pair_gcds :
    ∀ (a : Fin 3 → ℤ),
      ¬RadoBoundedness.RadoCondition a →
        (have g := ((a 0).natAbs.gcd (a 1).natAbs).gcd (a 2).natAbs;
          ∀ (p : ℕ), Nat.Prime p → ∀ (i j : Fin 3), i ≠ j → ¬p ^ 4 ∣ (a i / ↑g).natAbs.gcd (a j / ↑g).natAbs) →
          RadoBoundedness.minColours a ≤ 11 := by
  sorry

theorem RadoBoundedness.minColours_le_eleven_of_ninth_power_free_singletons :
    ∀ (a : Fin 3 → ℤ),
      ¬RadoBoundedness.RadoCondition a →
        ((a 0).natAbs.gcd (a 1).natAbs).gcd (a 2).natAbs = 1 →
          (∀ (p : ℕ), Nat.Prime p → ∀ (i : Fin 3), (∀ (j : Fin 3), j ≠ i → ¬p ∣ (a j).natAbs) → ¬p ^ 9 ∣ (a i).natAbs) →
            RadoBoundedness.minColours a ≤ 11 := by
  sorry

end