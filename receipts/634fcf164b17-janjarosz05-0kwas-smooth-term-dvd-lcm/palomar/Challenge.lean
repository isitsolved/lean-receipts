module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 634fcf164b17; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Erdos1093.Exc
--   Erdos1093.known14
--   Erdos1093.Exc.Finite
--   Erdos1094Rule.passes
--   Erdos1094Finds.Exc
--   Erdos680.Good

theorem Erdos1093.smooth_term_dvd_lcm :
    ∀ {n k i : ℕ},
      (∀ (q : ℕ), Nat.Prime q → q ≤ k → ¬q ∣ n.choose k) →
        i < k → i ≤ n → (∀ (q : ℕ), Nat.Prime q → q ∣ n - i → q ≤ k) → n - i ∣ (Finset.Icc 1 k).lcm id := by
  sorry

theorem Erdos1093.lt_lcm_add_of_smooth_term :
    ∀ {n k i : ℕ},
      (∀ (q : ℕ), Nat.Prime q → q ≤ k → ¬q ∣ n.choose k) →
        i < k → i ≤ n → (∀ (q : ℕ), Nat.Prime q → q ∣ n - i → q ≤ k) → n < (Finset.Icc 1 k).lcm id + k := by
  sorry

theorem Erdos1093.two_smooth_terms :
    ∀ {n k i j : ℕ},
      (∀ (q : ℕ), Nat.Prime q → q ≤ k → ¬q ∣ n.choose k) →
        i < j →
          j < k →
            j ≤ n →
              (∀ (q : ℕ), Nat.Prime q → q ∣ n - i → q ≤ k) →
                (∀ (q : ℕ), Nat.Prime q → q ∣ n - j → q ≤ k) → (n - j) * (n - i) ≤ (Finset.Icc 1 k).lcm id * (j - i) := by
  sorry

theorem Erdos1093.exc_multiple_dvd_lcm :
    ∀ {n k : ℕ}, (n, k) ∈ Erdos1093.Exc → k * (n / k) ∣ (Finset.Icc 1 k).lcm id := by
  sorry

theorem Erdos1093.exc_lt_lcm_add :
    ∀ {n k : ℕ}, (n, k) ∈ Erdos1093.Exc → n < (Finset.Icc 1 k).lcm id + k := by
  sorry

theorem Erdos1093.exc_classification :
    ∀ {n k : ℕ}, (n, k) ∈ Erdos1093.Exc → k ≤ 30 → (n, k) ∈ Erdos1093.known14 := by
  sorry

theorem Erdos1093.exc_iff_of_le_30 :
    ∀ {n k : ℕ}, k ≤ 30 → ((n, k) ∈ Erdos1093.Exc ↔ (n, k) ∈ Erdos1093.known14) := by
  sorry

theorem Erdos1093.exc_finite_iff_bounded :
    Erdos1093.Exc.Finite ↔ ∃ K, ∀ (n k : ℕ), (n, k) ∈ Erdos1093.Exc → k ≤ K := by
  sorry

theorem Erdos1093.exc_floor_prime :
    ∀ {n k m : ℕ},
      (n, k) ∈ Erdos1093.Exc →
        k * k ≤ n → k < 2 * m → m ≤ k → Nat.Prime (n / m) ∨ ∀ (q : ℕ), Nat.Prime q → q ∣ m * (n / m) → q ≤ k := by
  sorry

theorem Erdos1093.exc_floor_struct :
    ∀ {n k u s : ℕ},
      (n, k) ∈ Erdos1093.Exc →
        k * k ≤ n →
          s < k / u →
            (∀ (q : ℕ), Nat.Prime q → q ∣ u * (n / u - s) → q ≤ k) ∨
              ∃ q b, Nat.Prime q ∧ n / k < q ∧ n / u - s = b * q ∧ u * b < k := by
  sorry

theorem Erdos1093.dvd_choose_of_window :
    ∀ {n k N p : ℕ},
      Nat.Prime p → k < 2 * p → p ≤ k → N * p ≤ n → n + p < N * p + k → p ∣ n.choose k := by
  sorry

theorem Erdos1093.exc_no_window :
    ∀ {n k N p : ℕ},
      (n, k) ∈ Erdos1093.Exc → Nat.Prime p → k < 2 * p → p ≤ k → N * p ≤ n → n + p < N * p + k → False := by
  sorry

theorem Erdos1094Rule.not_dvd_choose_iff_passes :
    ∀ {p : ℕ},
      Nat.Prime p → ∀ (k n : ℕ), ¬p ∣ n.choose k ↔ Erdos1094Rule.passes p n k := by
  sorry

theorem Erdos1094Finds.exc_284_28 :
    (284, 28) ∈ Erdos1094Finds.Exc := by
  sorry

theorem Erdos680.long_gap_of_bad :
    ∀ {n p q : ℕ}, ¬Erdos680.Good n → Nat.Prime q → p ≤ n → n < q → q ≤ (q - p) ^ 2 + 1 := by
  sorry

theorem Erdos680.prime_far_of_bad :
    ∀ {n q : ℕ}, ¬Erdos680.Good n → Nat.Prime q → n < q → q ≤ (q - n) ^ 2 + 1 := by
  sorry

end