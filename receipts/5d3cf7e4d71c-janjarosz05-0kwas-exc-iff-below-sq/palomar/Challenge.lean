module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 5d3cf7e4d71c; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Erdos1093.Exc
--   Erdos1093.known14
--   Erdos1093.chkK

theorem Erdos1093.exc_iff_below_sq :
    ∀ {n k : ℕ}, k ≤ 1000 → n < k * k → ((n, k) ∈ Erdos1093.Exc ↔ (n, k) ∈ Erdos1093.known14) := by
  sorry

theorem Erdos1093.exists_prime_dvd_choose_below_sq :
    ∀ {n k : ℕ},
      29 ≤ k → k ≤ 1000 → 2 * k ≤ n → n < k * k → ∃ p, Nat.Prime p ∧ p ≤ k ∧ p ∣ n.choose k := by
  sorry

theorem Erdos1093.exists_prime_dvd_choose_low :
    ∀ {n k : ℕ},
      5 ≤ k → k ≤ 1000 → k + 2 ≤ n → n < 2 * k → ∃ p, Nat.Prime p ∧ p ≤ k ∧ p ∣ n.choose k := by
  sorry

theorem Erdos1093.exists_prime_dvd_choose_lt_sq :
    ∀ {n k : ℕ},
      29 ≤ k → k ≤ 1000 → k + 2 ≤ n → n < k * k → ∃ p, Nat.Prime p ∧ p ≤ k ∧ p ∣ n.choose k := by
  sorry

theorem Erdos1093.dvd_choose_of_mod_pow_lt :
    ∀ {n k p e : ℕ}, Nat.Prime p → n % p ^ e < k % p ^ e → p ∣ n.choose k := by
  sorry

theorem Erdos1093.exc_of_chkK :
    ∀ {k p₁ p₂ : ℕ} {qs : List (ℕ × ℕ)} {known : List ℕ},
      Erdos1093.chkK k p₁ p₂ qs known = true → ∀ {n : ℕ}, (n, k) ∈ Erdos1093.Exc → n < k * k → n ∈ known := by
  sorry

theorem Erdos1093.exc_mod_pow_le :
    ∀ {n k p : ℕ},
      (n, k) ∈ Erdos1093.Exc → Nat.Prime p → p ≤ k → ∀ (e : ℕ), k % p ^ e ≤ n % p ^ e := by
  sorry

theorem Erdos1093.not_exc_of_gap_two :
    ∀ {n k L : ℕ},
      2 * k ≤ n →
        8 * n * (L + 1) ≤ k * k →
          (∀ (a : ℕ), k < 2 * (a + 1) → a + L ≤ k → ∃ p, Nat.Prime p ∧ a < p ∧ p ≤ a + L) → (n, k) ∉ Erdos1093.Exc := by
  sorry

theorem Erdos1093.not_exc_of_prime_gap :
    ∀ {n k L : ℕ},
      2 * k ≤ n →
        8 * n * (L + 1) ≤ k * k →
          (∀ (q : ℕ), Nat.Prime q → q < k → ∃ p, Nat.Prime p ∧ q < p ∧ p ≤ q + L) → (n, k) ∉ Erdos1093.Exc := by
  sorry

theorem Erdos1093.exc_prime_mem_bad :
    ∀ {n k p : ℕ},
      (n, k) ∈ Erdos1093.Exc → Nat.Prime p → k < 2 * p → p ≤ k → 2 ≤ n / p ∧ n / (n / p + 1) < p ∧ p ≤ (n - k) / (n / p - 1) := by
  sorry

theorem Erdos1093.exc_card_primes_le_sum :
    ∀ {n k B : ℕ},
      (n, k) ∈ Erdos1093.Exc →
        B ≤ k →
          (Finset.filter Nat.Prime (Finset.Ioc (k / 2) B)).card ≤
            ∑ q ∈ Finset.Icc (n / B) (2 * n / k), ((n - k) / (q - 1) - n / (q + 1)) := by
  sorry

theorem Erdos1093.not_exc_of_count_sum :
    ∀ {n k B : ℕ},
      B ≤ k →
        ∑ q ∈ Finset.Icc (n / B) (2 * n / k), ((n - k) / (q - 1) - n / (q + 1)) <
            (Finset.filter Nat.Prime (Finset.Ioc (k / 2) B)).card →
          (n, k) ∉ Erdos1093.Exc := by
  sorry

theorem Erdos1093.exc_card_primes_le :
    ∀ {n k B : ℕ},
      (n, k) ∈ Erdos1093.Exc →
        B ≤ k →
          B * (2 * B) ≤ n + B * (k + 1) → (Finset.filter Nat.Prime (Finset.Ioc (k / 2) B)).card ≤ 2 * n / k + 1 - n / B := by
  sorry

theorem Erdos1093.not_exc_of_count :
    ∀ {n k B : ℕ},
      B ≤ k →
        B * (2 * B) ≤ n + B * (k + 1) →
          2 * n / k + 1 - n / B < (Finset.filter Nat.Prime (Finset.Ioc (k / 2) B)).card → (n, k) ∉ Erdos1093.Exc := by
  sorry

theorem Erdos1093.exc_card_primes_le_mul :
    ∀ {n k B W : ℕ},
      (n, k) ∈ Erdos1093.Exc →
        B ≤ k →
          2 * B ≤ k + 1 + (W + 1) * (n / B) →
            (Finset.filter Nat.Prime (Finset.Ioc (k / 2) B)).card ≤ (W + 1) * (2 * n / k + 1 - n / B) := by
  sorry

theorem Erdos1093.not_exc_of_count_mul :
    ∀ {n k B W : ℕ},
      B ≤ k →
        2 * B ≤ k + 1 + (W + 1) * (n / B) →
          (W + 1) * (2 * n / k + 1 - n / B) < (Finset.filter Nat.Prime (Finset.Ioc (k / 2) B)).card → (n, k) ∉ Erdos1093.Exc := by
  sorry

end