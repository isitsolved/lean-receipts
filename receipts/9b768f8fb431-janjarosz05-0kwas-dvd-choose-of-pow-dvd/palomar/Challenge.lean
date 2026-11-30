module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 9b768f8fb431; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Erdos1093.bigM

theorem Erdos1093.dvd_choose_of_pow_dvd :
    ∀ {p r M k : ℕ},
      Nat.Prime p → p ^ r ∣ M → 0 < k → k < p ^ r → p ∣ (M + k - 1).choose k := by
  sorry

theorem Erdos1093.prime_dvd_choose_bigM :
    ∀ {k p : ℕ}, 0 < k → Nat.Prime p → p ≤ k → p ∣ (Erdos1093.bigM k + k - 1).choose k := by
  sorry

theorem Erdos1093.two_dvd_choose_bigM :
    ∀ {k : ℕ}, 2 ≤ k → 2 ∣ (Erdos1093.bigM k + k - 1).choose k := by
  sorry

theorem Erdos1093.minFac_choose_bigM :
    ∀ {k : ℕ}, 2 ≤ k → ((Erdos1093.bigM k + k - 1).choose k).minFac = 2 := by
  sorry

theorem Erdos1093.not_good_choose_bigM :
    ∀ {k : ℕ},
      2 ≤ k → ¬∀ (q : ℕ), Nat.Prime q → q ∣ (Erdos1093.bigM k + k - 1).choose k → k < q := by
  sorry

theorem Erdos1093.bigM_two :
    Erdos1093.bigM 2 = 4 ∧ (Erdos1093.bigM 2 + 2 - 1).choose 2 = 10 := by
  sorry

theorem Erdos1093.bigM_ne_term :
    ∀ {n k i : ℕ},
      2 ≤ k → (∀ (q : ℕ), Nat.Prime q → q ≤ k → ¬q ∣ n.choose k) → i < k → i ≤ n → n - i ≠ Erdos1093.bigM k := by
  sorry

theorem Erdos1093.prime_pow_le_of_dvd_term :
    ∀ {n k i p e : ℕ},
      (∀ (q : ℕ), Nat.Prime q → q ≤ k → ¬q ∣ n.choose k) → i < k → i ≤ n → Nat.Prime p → p ≤ k → p ^ e ∣ n - i → p ^ e ≤ k := by
  sorry

theorem Erdos1093.smooth_term_dvd_lcm :
    ∀ {n k i : ℕ},
      (∀ (q : ℕ), Nat.Prime q → q ≤ k → ¬q ∣ n.choose k) →
        i < k → i ≤ n → (∀ (q : ℕ), Nat.Prime q → q ∣ n - i → q ≤ k) → n - i ∣ (Finset.Icc 1 k).lcm id := by
  sorry

end