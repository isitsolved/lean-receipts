module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 138d145427ac; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Trinomial.FiniteApplication.counterexamples.Finite
--   Trinomial.FiniteApplication.exceptionalRoots
--   Trinomial.FiniteApplication.exceptional
--   Trinomial.FiniteApplication.counterexamples

theorem Trinomial.FiniteApplication.manuscript_finite :
    {(p, s, N, k) |
        Nat.Prime p ∧
          (s = 1 ∨ s = -1) ∧
            0 < N ∧
              0 < k ∧
                ¬(p = 2 ∧ k = 1 ∧ s = (-1) ^ (N + 1) ∨
                      p = 2 ∧ k = N ∧ s = 1 ∨
                        p = 2 ∧ N = 2 * k ∧ Complex.I ^ (k + 1) = ↑s ∨
                          p = 3 ∧ N = 2 * k ∧ Complex.exp (Complex.I * ↑Real.pi * (↑k + 1) / 3) = ↑s) ∧
                  ¬Irreducible (Polynomial.X ^ (N + 1) - Polynomial.X ^ N - Polynomial.C (↑s * ↑p ^ k))}.Finite := by
  sorry

theorem Trinomial.FiniteApplication.counterexamples_finite :
    Trinomial.FiniteApplication.counterexamples.Finite := by
  sorry

theorem Trinomial.FiniteApplication.posed5837_finite :
    {(p, m, k) |
        Nat.Prime p ∧
          p % 4 = 3 ∧
            0 < m ∧ 0 < k ∧ ¬Irreducible (Polynomial.X * (Polynomial.X ^ 2 + 1) ^ m + Polynomial.C (↑p ^ k))}.Finite := by
  sorry

theorem Trinomial.FiniteApplication.eventually_classified_roots :
    ∃ n₀,
      ∀ (p : ℕ) (s : ℤ) (N k : ℕ),
        n₀ < N →
          Nat.Prime p →
            s = 1 ∨ s = -1 →
              0 < k →
                (¬Irreducible (Polynomial.X ^ (N + 1) - Polynomial.X ^ N - Polynomial.C (↑s * ↑p ^ k)) ↔
                  Trinomial.FiniteApplication.exceptionalRoots p s N k) := by
  sorry

theorem Trinomial.FiniteApplication.eventually_classified_both_signs :
    ∃ n₀,
      ∀ (p : ℕ) (ε s : ℤ) (N k : ℕ),
        n₀ < N →
          Nat.Prime p →
            ε = 1 ∨ ε = -1 →
              s = 1 ∨ s = -1 →
                0 < k →
                  (¬Irreducible (Polynomial.X ^ (N + 1) + Polynomial.C ↑ε * Polynomial.X ^ N - Polynomial.C (↑s * ↑p ^ k)) ↔
                    Trinomial.FiniteApplication.exceptional p ((-ε) ^ (N + 1) * s) N k) := by
  sorry

theorem Trinomial.FiniteApplication.even_family_finite :
    {(p, d, m, k) |
        Nat.Prime p ∧
          3 ≤ p ∧
            0 < d ∧
              0 < m ∧ 0 < k ∧ ¬Irreducible (Polynomial.X * (Polynomial.X ^ (2 * d) + 1) ^ m + Polynomial.C (↑p ^ k))}.Finite := by
  sorry

theorem Trinomial.FiniteApplication.original_filter :
    ∀ {p k m : ℕ},
      (p, m, k) ∈ Trinomial.FiniteApplication.counterexamples →
        have D := m.gcd k / p ^ (m.gcd k).factorization p;
        1 < D ∧ p ^ (k / D) ≤ 2 * m := by
  sorry

theorem Trinomial.FiniteApplication.irreducible_m_le_eleven :
    ∀ {p m k : ℕ},
      Nat.Prime p →
        3 ≤ p → 0 < m → m ≤ 11 → 0 < k → Irreducible (Polynomial.X * (Polynomial.X ^ 2 + 1) ^ m + Polynomial.C (↑p ^ k)) := by
  sorry

end