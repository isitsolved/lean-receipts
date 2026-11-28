module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 2215e6cb44fd; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   FibDen.term
--   FibDen.common
--   FibDen.loss
--   FibDen.blockProduct

theorem FibDen.denominator_recovery :
    ∀ {ι : Type u_1} (s : Finset ι) (f : ι → ℚ) {b : ℕ},
      b ≠ 0 → (∀ i ∈ s, ∀ j ∈ s, i ≠ j → (f i).den.gcd (f j).den ∣ b) → ∀ i ∈ s, (f i).den ∣ (∑ j ∈ s, f j).den.lcm b := by
  sorry

theorem FibDen.product_bound :
    ∀ {ι : Type u_1} (s : Finset ι) (f : ι → ℚ) {b : ℕ},
      b ≠ 0 → (∀ i ∈ s, ∀ j ∈ s, i ≠ j → (f i).den.gcd (f j).den ∣ b) → ∏ i ∈ s, (f i).den ∣ (∑ i ∈ s, f i).den * b ^ s.card := by
  sorry

theorem FibDen.half_interval :
    ∀ (n k : ℕ),
      (∑ i ∈ Finset.Icc 1 n, FibDen.term k i).den.lcm (FibDen.common (n / 2) k) = FibDen.common n k := by
  sorry

theorem FibDen.window :
    ∀ (a m k : ℕ),
      0 < a →
        have s := Finset.Icc a (a + m);
        (∑ i ∈ s, FibDen.term k i).den.lcm (FibDen.common m k) = (s.lcm fun i => Nat.fib i ^ k).lcm (FibDen.common m k) := by
  sorry

theorem FibDen.reduced_block :
    ∀ (a m k : ℕ),
      0 < a → (∑ i ∈ Finset.range (m + 1), FibDen.term k (a + i)).den * FibDen.loss a m k = FibDen.blockProduct a m k := by
  sorry

theorem FibDen.bounded_loss :
    ∀ (a m k : ℕ), 0 < a → FibDen.loss a m k ∣ FibDen.common m k ^ (m + 1) := by
  sorry

theorem FibDen.periodic_loss :
    ∀ (m k : ℕ), ∃ t > 0, ∀ a > 0, FibDen.loss (a + t) m k = FibDen.loss a m k := by
  sorry

end