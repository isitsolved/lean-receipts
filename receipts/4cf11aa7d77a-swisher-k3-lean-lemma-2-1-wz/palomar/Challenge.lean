module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 4cf11aa7d77a; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   SwisherK3.F0
--   SwisherK3.G0
--   SwisherK3.A
--   SwisherK3.F
--   SwisherK3.C
--   SwisherK3.T
--   SwisherK3.Theorem1
--   SwisherK3.Conjecture1
--   SwisherK3.Corollary2Exact

theorem SwisherK3.lemma_2_1_wz :
    ∀ (m : ℕ) (k : ℤ),
      SwisherK3.F0 (↑m) (k - 1) - SwisherK3.F0 (↑m) k = SwisherK3.G0 (↑m + 1) k - SwisherK3.G0 (↑m) k := by
  sorry

theorem SwisherK3.lemma_2_1_F0_zero :
    ∀ (m : ℕ), SwisherK3.F0 (↑m) 0 = SwisherK3.A m := by
  sorry

theorem SwisherK3.lemma_2_1_G0_zero_left :
    ∀ (k : ℤ), SwisherK3.G0 0 k = 0 := by
  sorry

theorem SwisherK3.lemma_2_1_F0_vanish :
    ∀ (m : ℕ) (k : ℤ), 2 * ↑m + 2 ≤ k → SwisherK3.F0 (↑m) k = 0 := by
  sorry

theorem SwisherK3.lemma_2_2_identity_odd :
    ∀ (n : ℕ),
      n % 2 = 1 → SwisherK3.F n = ↑n * SwisherK3.C n ^ 3 * (2 * SwisherK3.T n - 3) := by
  sorry

theorem SwisherK3.theorem1_13_3 :
    SwisherK3.Theorem1 13 3 := by
  sorry

theorem SwisherK3.conjecture1_7_3 :
    SwisherK3.Conjecture1 7 3 := by
  sorry

theorem SwisherK3.corollary2Exact_43_2 :
    SwisherK3.Corollary2Exact 43 2 := by
  sorry

end