module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 870eeff8700a; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   FiveHan.target.coeff
--   FiveHan.H
--   FiveHan.D
--   FiveHan.extra
--   FiveHan.upper
--   FiveHan.factor
--   FiveHan.mahler
--   FiveHan.DigitLaw
--   FiveHan.g
--   FiveHan.moment
--   FiveHan.u
--   FiveHan.weight
--   FiveHan.hankel
--   FiveHan.sign

theorem FiveHan.conjecture_2_22 :
    ∀ (ρ : Polynomial ℤ),
      ρ.coeff 0 = 1 →
        (∀ (k : ℕ),
            ρ.coeff k ≡ (1 - 3 * Polynomial.X - Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4).coeff k [ZMOD 8]) →
          ∀ (n : ℕ),
            1 ≤ n →
              have G := ∏' (j : ℕ), ↑(ρ.comp (Polynomial.X ^ 5 ^ j));
              have d := (Matrix.of fun i j => (PowerSeries.coeff (↑i + ↑j + 1)) G).det;
              d ≠ 0 ∧ n - 1 ≤ padicValInt 2 d ∧ padicValInt 2 d ≤ n := by
  sorry

theorem FiveHan.two_bit_residue :
    ∀ (ρ : Polynomial ℤ),
      ρ.coeff 0 = 1 →
        (∀ (k : ℕ), ρ.coeff k ≡ FiveHan.target.coeff k [ZMOD 8]) →
          ∀ (n : ℕ), 1 ≤ n → FiveHan.H ρ n ≡ 2 ^ (n - 1) * (-1) ^ (n * (n - 1) / 2) * FiveHan.D n [ZMOD 2 ^ (n + 1)] := by
  sorry

theorem FiveHan.exact_valuation :
    ∀ (ρ : Polynomial ℤ),
      ρ.coeff 0 = 1 →
        (∀ (k : ℕ), ρ.coeff k ≡ FiveHan.target.coeff k [ZMOD 8]) →
          ∀ (n : ℕ), 1 ≤ n → FiveHan.H ρ n ≠ 0 ∧ padicValInt 2 (FiveHan.H ρ n) = n - 1 + FiveHan.extra n := by
  sorry

theorem FiveHan.not_ultimately_periodic :
    ∀ (ρ : Polynomial ℤ),
      ρ.coeff 0 = 1 →
        (∀ (k : ℕ), ρ.coeff k ≡ FiveHan.target.coeff k [ZMOD 8]) →
          ¬∃ p N, 0 < p ∧ ∀ n ≥ N, FiveHan.upper ρ (n + p) = FiveHan.upper ρ n := by
  sorry

theorem FiveHan.count_powers :
    ∀ (ρ : Polynomial ℤ),
      ρ.coeff 0 = 1 →
        (∀ (k : ℕ), ρ.coeff k ≡ FiveHan.target.coeff k [ZMOD 8]) →
          ∀ (k : ℕ), 3 * ∑ i ∈ Finset.range (5 ^ k + 1), FiveHan.upper ρ i + 2 ^ k = 5 ^ k := by
  sorry

theorem FiveHan.sharp_discrepancy :
    ∀ (ρ : Polynomial ℤ),
      ρ.coeff 0 = 1 →
        (∀ (k : ℕ), ρ.coeff k ≡ FiveHan.target.coeff k [ZMOD 8]) →
          ∀ (k : ℕ),
            2 ≤ k →
              have T := fun N => ∑ i ∈ Finset.range N, FiveHan.upper ρ i;
              (∀ N < 5 ^ k, N + 1 ≤ 3 * T N + 2 ^ k ∧ 3 * T N + 2 ≤ N + 2 ^ k) ∧
                3 * T (5 ^ k - 1) + 2 ^ k = 5 ^ k ∧ 3 * T ((5 ^ k + 1) / 2) + 2 = (5 ^ k + 1) / 2 + 2 ^ k := by
  sorry

theorem FiveHan.upper_density :
    ∀ (ρ : Polynomial ℤ),
      ρ.coeff 0 = 1 →
        (∀ (k : ℕ), ρ.coeff k ≡ FiveHan.target.coeff k [ZMOD 8]) →
          Filter.Tendsto (fun N => ↑(∑ i ∈ Finset.range N, FiveHan.upper ρ i) / ↑N) Filter.atTop (nhds (1 / 3)) := by
  sorry

theorem FiveHan.product_hasProd :
    ∀ (ρ : Polynomial ℤ), ρ.coeff 0 = 1 → HasProd (FiveHan.factor ρ) (FiveHan.mahler ρ) := by
  sorry

theorem FiveHan.product_digit :
    ∀ (ρ : Polynomial ℤ),
      ρ.coeff 0 = 1 → (∀ (k : ℕ), ρ.coeff k ≡ FiveHan.target.coeff k [ZMOD 8]) → FiveHan.DigitLaw (FiveHan.g ρ) := by
  sorry

theorem FiveHan.DigitLaw.match_moment :
    ∀ {s : ℕ → ℤ}, FiveHan.DigitLaw s → ∀ (n : ℕ), s n ≡ FiveHan.moment n [ZMOD 8] := by
  sorry

theorem FiveHan.compress :
    ∀ (t r : ℕ),
      r < 5 →
        FiveHan.u (5 * t + r) 0 ≡ FiveHan.weight r * FiveHan.u t 0 [ZMOD 8] ∧
          ∀ (i : ℕ), FiveHan.u (5 * t + r) (5 * i) ≡ FiveHan.weight r * FiveHan.u t i [ZMOD 4] := by
  sorry

theorem FiveHan.model_det :
    ∀ (n : ℕ),
      1 ≤ n → (FiveHan.hankel FiveHan.moment n).det = 2 ^ (n - 1) * FiveHan.sign n * FiveHan.D n := by
  sorry

theorem FiveHan.odd_det_transfer :
    ∀ {n : ℕ},
      1 ≤ n →
        ∀ (A B : Matrix (Fin n) (Fin n) ℤ),
          (∀ (i j : Fin n), A i j ≡ 1 [ZMOD 2]) →
            (∀ (i j : Fin n), A i j ≡ B i j [ZMOD 8]) → A.det ≡ B.det [ZMOD 2 ^ (n + 1)] := by
  sorry

end