module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt ffe7c88a9c4c; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem LongtailProofs.LewisWonRepair.finite_transitions :
    ∀ (m : ℕ),
      2 ≤ m →
        m < 128 →
          ∃ e,
            (↑e ≤ Real.log ↑m / Real.log (↑m / ↑(m - 1)) ∧ Real.log ↑m / Real.log (↑m / ↑(m - 1)) < ↑e + 1) ∧
              have n := 2 * (m - 1) + e;
              n ≤ 864 ∧
                (2 * (m + 1) ≤ n ↔ 4 ≤ m) ∧
                  (2 * (m + 1) ≤ n → LongtailProofs.LewisWon317.value n (m + 1) < LongtailProofs.LewisWon317.value n m) := by
  sorry

end