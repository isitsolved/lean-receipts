module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 7980e1235f48; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   SpecialNumbers.Special
--   SpecialNumbers.BoundedDigits
--   SpecialNumbers.sign

theorem SpecialNumbers.classification :
    ∀ (r : ℝ),
      SpecialNumbers.Special r ↔ |r| ≤ 1 ∨ 1 < |r| ∧ SpecialNumbers.BoundedDigits (SpecialNumbers.sign r) (1 / |r|) := by
  sorry

theorem Kimberling.bounded_test :
    ∀ (x : ℝ),
      0 ≤ x →
        ∀ (z : ℕ → ℕ → ℝ) (M X R : ℕ → ℝ) (v : ℕ → ℕ → ℕ → ℝ) (test : ℕ → ℕ → ℕ → Prop),
          (∀ (j i : ℕ), 0 ≤ z j i ∧ z j i < 1) →
            (∀ (m : ℕ), 0 < M m) →
              (∀ (m : ℕ), X m ≤ M m * x ∧ M m * x ≤ X m + 1) →
                (∀ (j i m : ℕ), test j i m → 0 ≤ v j i m ∧ v j i m < M m ∧ ∃ k, |v j i m - M m * z j i - M m * ↑k| ≤ R m) →
                  (∀ (j i : ℕ) (ε : ℝ), 0 < ε → ∃ N, ∀ m ≥ N, test j i m ∧ 2 * R m + 1 < M m * ε) →
                    ((∃ j, ∀ (i : ℕ), z j i ≤ x) ↔
                      ∃ b,
                        ∀ (m : ℕ), ∃ j ≤ b, m < j ∨ ∀ (i : ℕ), test j i m → v j i m ≤ X m + R m + 1 ∨ M m - R m ≤ v j i m) := by
  sorry

theorem Kimberling.reconstruct :
    ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : Module ℚ V] [Module.Finite ℚ V] (T : V →ₗ[ℚ] V)
      (L : V →ₗ[ℚ] ℚ) (f : ℕ → V) (u N : ℕ → ℤ) (t : ℝ) (a l : ℕ),
      1 < t →
        Irrational t →
          0 < l →
            (∀ (n : ℕ), f (n + 1) = T (f n)) →
              (∀ (n : ℕ), L (f n) = ↑(u n)) →
                (∀ n ≥ a, 0 < u n) →
                  (∀ n ≥ a, 2 * u n < u (n + l)) →
                    (∀ n ≥ a, ↑(u n) ≤ t * ↑(N n) ∧ t * ↑(N n) ≤ ↑(u n) + 1) →
                      have g := fun n => N (a + l * n);
                      (∀ (n : ℕ), 0 < g n) ∧
                        StrictMono g ∧
                          (∀ (n : ℕ), ⌊t * ↑(g n)⌋ = u (a + l * n)) ∧
                            ∃ c, (∃ i, c i ≠ 0) ∧ ∀ (n : ℕ), ∑ i, c i * ↑⌊t * ↑(g (n + ↑i))⌋ = 0 := by
  sorry

end