module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt db00d9c6cd4b; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Supercongruences.Ksum
--   Supercongruences.c
--   Supercongruences.Bsum
--   Supercongruences.VanHammeWZ.GW
--   Supercongruences.VanHammeWZ.FW
--   Supercongruences.VanHammeWZ.T
--   Supercongruences.VanHammeWZ.closedForm
--   Supercongruences.VanHamme51
--   Supercongruences.VanHamme53
--   Supercongruences.euler

theorem Supercongruences.vanHamme_transform :
    ∀ (n : ℕ),
      Supercongruences.Ksum n = 32 * ↑n * Supercongruences.c n * Supercongruences.Bsum (2 * n) (↑n - 1 / 2) := by
  sorry

theorem Supercongruences.VanHammeWZ.wz :
    ∀ (n k : ℕ),
      Supercongruences.VanHammeWZ.GW n k - Supercongruences.VanHammeWZ.GW n (k + 1) =
        Supercongruences.VanHammeWZ.FW n k - Supercongruences.VanHammeWZ.FW (n + 1) k := by
  sorry

theorem Supercongruences.VanHammeWZ.closedForm_instances :
    ∀ N < 31,
      1 ≤ N → Supercongruences.VanHammeWZ.T N = Supercongruences.VanHammeWZ.closedForm N := by
  sorry

theorem Supercongruences.vanHamme51_13_2 :
    Supercongruences.VanHamme51 13 2 := by
  sorry

theorem Supercongruences.vanHamme53_13_2 :
    Supercongruences.VanHamme53 13 2 := by
  sorry

theorem Supercongruences.euler_recurrence :
    ∀ (n : ℕ),
      (∑ k ∈ Finset.range (n + 2), if (n + 1 - k) % 2 = 0 then ↑((n + 1).choose k) * Supercongruences.euler k else 0) = 0 := by
  sorry

end