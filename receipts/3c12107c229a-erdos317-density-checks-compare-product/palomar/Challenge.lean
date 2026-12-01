module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 3c12107c229a; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Erdos317Density.scale
--   Erdos317Density.signed
--   Erdos317Density.upperPrimes
--   Erdos317Density.num
--   Erdos317Density.value

theorem Erdos317Density.compare_product :
    ∀ {n m R : ℕ},
      n ≤ m →
        Erdos317Density.scale m = R * Erdos317Density.scale n →
          ∀ (f g : ℕ → ℤ),
            (∀ k ∈ Finset.Icc 1 n, Erdos317Density.signed (f k)) →
              (∀ k ∈ Finset.Icc 1 m, Erdos317Density.signed (g k)) →
                ↑(∏ p ∈ Erdos317Density.upperPrimes n m, p) ∣
                  Erdos317Density.num n f * Erdos317Density.num m g *
                    ((↑R * Erdos317Density.num n f) ^ 2 - Erdos317Density.num m g ^ 2) := by
  sorry

theorem Erdos317Density.strict_500 :
    ∀ n ∈ Finset.Icc 5 500,
      ∀ (f : ℕ → ℤ),
        (∀ k ∈ Finset.Icc 1 n, Erdos317Density.signed (f k)) →
          Erdos317Density.value n f ≠ 0 → 1 / ↑(Erdos317Density.scale n) < |Erdos317Density.value n f| := by
  sorry

theorem Erdos317Density.compare_num :
    ∀ {n m p R : ℕ},
      Nat.Prime p →
        p ≤ n →
          n ≤ m →
            m < 2 * p →
              Erdos317Density.scale m = R * Erdos317Density.scale n →
                ∀ (f g : ℕ → ℤ),
                  Erdos317Density.signed (f p) →
                    Erdos317Density.signed (g p) →
                      ↑p ∣
                        Erdos317Density.num n f * Erdos317Density.num m g *
                          ((↑R * Erdos317Density.num n f) ^ 2 - Erdos317Density.num m g ^ 2) := by
  sorry

end