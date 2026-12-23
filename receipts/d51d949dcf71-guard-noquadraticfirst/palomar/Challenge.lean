module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt d51d949dcf71; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Letac.Progression.UniqueThrough
--   Letac.Progression.Bit
--   Letac.Progression.copies
--   Letac.Progression.Supply
--   Letac.Progression.Compatible
--   Letac.Progression.Guard
--   Letac.Progression.Stream

theorem Letac.noQuadraticFirst :
    ∀ (a : ℝ) (tr norm : ℤ),
      0 < a → a < 1 → 1 ≤ 2 * tr → 2 * tr ≤ 3 → a ^ 2 - ↑tr * a + ↑norm = 0 → False := by
  sorry

theorem Letac.Progression.single :
    ∀ (D g : ℕ → ℤ) (i j : ℕ),
      Letac.Progression.UniqueThrough D (i + 1) →
        (∀ (k : ℕ), Letac.Progression.Bit (D k)) → j ≤ i → D j = 1 → Letac.Progression.copies D g i = g (i - j) := by
  sorry

theorem Letac.Progression.bitCopy :
    ∀ (D g : ℕ → ℤ) (i : ℕ),
      Letac.Progression.UniqueThrough D (i + 1) →
        (∀ (k : ℕ), Letac.Progression.Bit (D k)) →
          (∀ (k : ℕ), Letac.Progression.Bit (g k)) → Letac.Progression.Bit (Letac.Progression.copies D g i) := by
  sorry

theorem Letac.Progression.guard_of_supply :
    ∀ (D G H g h : ℕ → ℤ) (B : ℕ → Prop) (r N : ℕ),
      0 < r →
        (∀ (d : ℕ), 0 < d → d < N → Letac.Progression.Supply g h B r d) →
          Letac.Progression.Compatible D G H B r N → Letac.Progression.Guard D G H g h N := by
  sorry

theorem Letac.Progression.propagation :
    ∀ (D G H g h e : ℕ → ℤ) (N : ℕ) (r : ℤ),
      2 ≤ r →
        (∀ (i : ℕ), Letac.Progression.Bit (D i)) →
          (∀ (i : ℕ), Letac.Progression.Bit (h i)) →
            (∀ (i : ℕ), Letac.Progression.Bit (H i)) →
              Letac.Progression.Guard D G H g h N →
                (∀ i < N,
                    (∀ j < i, e j = 0) →
                      G i = Letac.Progression.copies D g i + e i ∧ H i = Letac.Progression.copies D h i + r * e i) →
                  Letac.Progression.Stream D G H g h e N := by
  sorry

theorem Letac.Progression.firstUnit :
    ∀ (supp unit : ℕ → Prop) (z : ℕ → ℤ),
      (∀ (i : ℕ), (∀ j < i, ¬supp j) → supp i → 0 < z i ∧ z i ≤ 1 ∧ (z i = 1 → unit i)) →
        ∀ (n : ℕ), supp n → ∃ i ≤ n, unit i := by
  sorry

theorem Letac.Progression.noOffGrid :
    ∀ (P Q U V : ℕ → Prop) (N : ℕ),
      (∀ (i : ℕ), P i → ∃ j ≤ i, U j) →
        (∀ (i : ℕ), Q i → ∃ j ≤ i, V j) →
          (∀ (j k : ℕ), j + k + 1 ≤ N → U j → V k → False) → ∀ (i j : ℕ), i + j + 1 = N → P i → Q j → False := by
  sorry

theorem Letac.ninth :
    ∀ (a x y z t p q : ℝ),
      0 < a →
        a < 1 →
          a ^ 4 + a = 1 →
            x = 0 ∨ x = a ∨ x = a ^ 2 →
              z = 0 ∨ z = a ∨ z = a ^ 2 →
                p = 0 ∨ p = a ∨ p = a ^ 2 →
                  y = 0 ∨ y = 1 - a ∨ y = 1 - a + a ^ 3 ∨ y = a ^ 3 →
                    t = 0 ∨ t = 1 - a ∨ t = 1 - a + a ^ 3 ∨ t = a ^ 3 →
                      q = 0 ∨ q = 1 - a ∨ q = 1 - a + a ^ 3 ∨ q = a ^ 3 →
                        x + y + a ^ 2 * a ^ 3 + a ^ 2 * (1 - a) = 1 →
                          z + t + a * y + a ^ 2 * (1 - a) + x * (1 - a) = 1 →
                            p + q + a * t + a ^ 2 * y + a ^ 2 * (1 - a + a ^ 3) + x * (1 - a) + z * (1 - a) = 1 → False := by
  sorry

end