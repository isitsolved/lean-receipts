module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt a187cffa7c2c; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   SharpIntervalProduct.Covers
--   SharpIntervalProduct.bound
--   SharpIntervalProduct.ExactMinimum

theorem SharpIntervalProduct.signed_upper :
    ∀ {V : Type u_1} [Fintype V] [DecidableEq V] (A : Finset ℕ) (core tail : ↥A → ℕ)
      (Q : V → ℕ) (b : ℤ) (M : ℕ),
      A.Nonempty →
        (∀ a ∈ A, 0 < a ∧ a ≤ M) →
          (∀ (i : V), 2 ≤ Q i) →
            (∀ (i j : V), i ≠ j → (Q i).Coprime (Q j)) →
              (∀ (i j : ↥A), i ≠ j → (tail i).Coprime (tail j)) →
                (∀ (i : V) (j : ↥A), (Q i).Coprime (tail j)) →
                  (∀ (i : ↥A), ↑i = core i * tail i) →
                    (∀ (i : ↥A), core i = 1 ∨ (∃ j p, 0 < p ∧ core i = Q j ^ p) ∨ ∃ j k, j ≠ k ∧ core i = Q j * Q k) →
                      ∃ S, SharpIntervalProduct.Covers A b M S ∧ S.card ≤ SharpIntervalProduct.bound A.card := by
  sorry

theorem SharpIntervalProduct.exact_scalable :
    ∀ (n : ℕ),
      2 ≤ n →
        ∀ (N : ℕ),
          ∃ A M,
            N < M ∧
              A.card = n ∧
                M ∈ A ∧
                  (∀ a ∈ A,
                      2 ≤ a ∧
                        a ≤ M ∧
                          (Nat.Prime a ∨
                            (∃ p, Nat.Prime p ∧ a = p ^ 2) ∨ ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧ a = p * q)) ∧
                    {b | 0 < b ∧ SharpIntervalProduct.ExactMinimum A b M (SharpIntervalProduct.bound n)}.Infinite := by
  sorry

theorem SharpIntervalProduct.closed_form :
    ∀ {n : ℕ},
      11 ≤ n → SharpIntervalProduct.bound n = 2 * n + 1 - ⌈(√(24 * ↑n + 1) - 1) / 2⌉₊ := by
  sorry

end