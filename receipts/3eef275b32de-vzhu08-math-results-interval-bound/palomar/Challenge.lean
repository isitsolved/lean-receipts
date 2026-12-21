module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 3eef275b32de; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Hager.Exact

theorem Hager.interval_bound :
    ∀ {n : ℕ} {t w : Fin n → ℝ} {a b : ℝ},
      Function.Injective t →
        Hager.Exact t w (2 * n - 2) →
          (∀ (i : Fin n), 0 ≤ w i) →
            -1 ≤ a →
              a ≤ b →
                b ≤ 1 →
                  ∀ {D : ℝ},
                    b - a ≤ D →
                      (∀ (i : Fin n), 2 - w i ≤ D) →
                        ∀ (p : Polynomial ℝ),
                          p.natDegree ≤ n →
                            0 < n →
                              (∀ (i : Fin n), |Polynomial.eval (t i) (Polynomial.derivative p)| ≤ 1) →
                                |Polynomial.eval b p - Polynomial.eval a p| ≤ D := by
  sorry

theorem Hager.gauss_weights :
    ∀ {n : ℕ} {t w : Fin n → ℝ},
      Function.Injective t →
        (∀ (i : Fin n), t i ∈ Set.Ioo (-1) 1) →
          Hager.Exact t w (2 * n - 1) → ∀ (j : Fin n), (∀ (i : Fin n), t i ≤ t j) → ∀ (i : Fin n), 1 - t j ≤ w i := by
  sorry

theorem Hager.gauss_bound :
    ∀ {n : ℕ} {t w : Fin n → ℝ},
      Function.Injective t →
        (∀ (i : Fin n), t i ∈ Set.Ioo (-1) 1) →
          Hager.Exact t w (2 * n - 1) →
            ∀ (j : Fin n),
              (∀ (i : Fin n), t i ≤ t j) →
                ∀ (p : Polynomial ℝ),
                  p.natDegree ≤ n →
                    (∀ (i : Fin n), |Polynomial.eval (t i) (Polynomial.derivative p)| ≤ 1) →
                      ∀ {a b : ℝ},
                        -1 ≤ a → a ≤ b → b ≤ 1 → |Polynomial.eval b p - Polynomial.eval a p| ≤ max (b - a) (1 + t j) := by
  sorry

theorem Hager.hager_gauss :
    ∀ {n : ℕ} {t w : Fin n → ℝ},
      Function.Injective t →
        (∀ (i : Fin n), t i ∈ Set.Ioo (-1) 1) →
          Hager.Exact t w (2 * n - 1) →
            ∀ (j : Fin n),
              (∀ (i : Fin n), t i ≤ t j) →
                ∀ (p : Polynomial ℝ),
                  p.natDegree ≤ n →
                    Polynomial.eval (-1) p = 0 →
                      (∀ (i : Fin n), |Polynomial.eval (t i) (Polynomial.derivative p)| ≤ 1) →
                        ∀ x ∈ Set.Icc (-1) (t j), |Polynomial.eval x p| ≤ 1 + t j := by
  sorry

theorem Hager.radau :
    ∀ {n : ℕ} {t w : Fin n → ℝ},
      Function.Injective t →
        Hager.Exact t w (2 * n - 2) →
          (∀ (i : Fin n), 0 ≤ w i) →
            0 < n →
              ∀ (p : Polynomial ℝ),
                p.natDegree ≤ n →
                  Polynomial.eval (-1) p = 0 →
                    (∀ (i : Fin n), |Polynomial.eval (t i) (Polynomial.derivative p)| ≤ 1) →
                      ∀ x ∈ Set.Icc (-1) 1, |Polynomial.eval x p| ≤ 2 := by
  sorry

theorem Hager.sharp :
    ∀ {n : ℕ} {t : Fin n → ℝ} (j : Fin n),
      -1 ≤ t j →
        ∃ p,
          p.natDegree ≤ n ∧
            Polynomial.eval (-1) p = 0 ∧
              (∀ (i : Fin n), |Polynomial.eval (t i) (Polynomial.derivative p)| ≤ 1) ∧ |Polynomial.eval (t j) p| = 1 + t j := by
  sorry

end