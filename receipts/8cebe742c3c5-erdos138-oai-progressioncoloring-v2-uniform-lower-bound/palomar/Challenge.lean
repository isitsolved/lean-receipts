module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 8cebe742c3c5; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   OAI.QuantitativeVanDerWaerden.W

theorem OAI.QuantitativeVanDerWaerden.uniform_lower_bound :
    ∃ K,
      ∀ k ≥ K, ∀ r ≥ 2, ↑k ^ (1 / 100000 * ↑k * ↑(Nat.log 2 r)) < ↑(OAI.QuantitativeVanDerWaerden.W r k) := by
  sorry

theorem OAI.QuantitativeVanDerWaerden.kthRoot_tendsto :
    ∀ {r : ℕ},
      2 ≤ r → Filter.Tendsto (fun k => ↑(OAI.QuantitativeVanDerWaerden.W r k) ^ (1 / ↑k)) Filter.atTop Filter.atTop := by
  sorry

theorem OAI.QuantitativeVanDerWaerden.exists_uniform_lower_bound :
    ∃ c,
      0 < c ∧ ∃ K, ∀ k ≥ K, ∀ r ≥ 2, ↑k ^ (c * ↑k * ↑(Nat.log 2 r)) < ↑(OAI.QuantitativeVanDerWaerden.W r k) := by
  sorry

end