module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 2af26b23f14a; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Han.hankel
--   Han.excess
--   Han.productSeries
--   Han.Exact
--   Han.mahler

theorem Han.conjecture_2_6 :
    ∀ (ρ : Polynomial ℤ),
      ρ.coeff 0 = 1 →
        (∀ (k : ℕ), 16 ∣ ρ.coeff k - (1 - 2 * Polynomial.X - Polynomial.X ^ 2).coeff k) →
          ∀ (n : ℕ), 1 ≤ n → Han.hankel ρ n ≠ 0 ∧ padicValInt 2 (Han.hankel ρ n) = n + Han.excess n - 2 := by
  sorry

theorem Han.product_valuation :
    ∀ (ρ : Polynomial ℤ),
      ρ.coeff 0 = 1 →
        (∀ (k : ℕ), 16 ∣ ρ.coeff k - (1 - 2 * Polynomial.X - Polynomial.X ^ 2).coeff k) →
          ∀ (n : ℕ),
            1 ≤ n →
              have H := (Matrix.of fun i j => (PowerSeries.coeff (↑i + ↑j + 1)) (Han.productSeries ρ)).det;
              H ≠ 0 ∧ padicValInt 2 H = n + Han.excess n - 2 := by
  sorry

theorem Han.factorization :
    ∀ (ρ : Polynomial ℤ),
      ρ.coeff 0 = 1 →
        (∀ (k : ℕ), 16 ∣ ρ.coeff k - (1 - 2 * Polynomial.X - Polynomial.X ^ 2).coeff k) →
          ∀ (n : ℕ), 1 ≤ n → Han.Exact (n + Han.excess n - 2) (Han.hankel ρ n) := by
  sorry

theorem Han.hasProd_mahler :
    ∀ (ρ : Polynomial ℤ),
      ρ.coeff 0 = 1 → HasProd (fun k => ↑(ρ.comp (Polynomial.X ^ 2 ^ k))) (PowerSeries.mk (Han.mahler ρ)) := by
  sorry

theorem Han.sharpness :
    ∀ (ρ : Polynomial ℤ),
      ρ.coeff 0 = 1 →
        (∀ (i : ℕ), 16 ∣ ρ.coeff i - (1 - 2 * Polynomial.X - Polynomial.X ^ 2).coeff i) →
          ∀ (k : ℕ), 2 ^ (6 * k + 6) ∣ Han.hankel (ρ + 8 * Polynomial.X ^ (12 * k + 9)) (6 * k + 5) := by
  sorry

end