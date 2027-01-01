module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 3755c4d303d9; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem Erdos404.DigitGain.firstCrossing :
    ∀ (V : ℕ → ℕ),
      (∀ (i : ℕ), V i < V (i + 1)) → ∀ (i n : ℕ), 0 < n → ∃ j, i < j ∧ j ≤ i + n ∧ n ≤ V j - V i ∧ V (j - 1) < V i + n := by
  sorry

theorem Erdos404.DigitGain.blockBudget :
    ∀ (V : ℕ → ℕ) (F : ℕ → ℕ → ℝ) (B E : ℕ → ℝ) (a : ℝ),
      0 ≤ a →
        ∀ (n m : ℕ),
          0 < n →
            (∀ (i : ℕ), V i < V (i + 1)) →
              Monotone B →
                Monotone E →
                  (∀ (j : ℕ), 0 < j → ↑(V j - V (j - 1)) ≤ ↑m + (E j - E (j - 1))) →
                    (∀ (i l : ℕ), F i l ≤ ↑l) →
                      (∀ (i l : ℕ), n ≤ l → F i l ≤ F i n + ↑(l - n)) →
                        (∀ (i : ℕ), F i n + ↑m ≤ a * ↑n + (B (i + 1) - B i)) →
                          (∀ (i j l : ℕ), i < j → V j - V i < l → F i l ≤ F i (V j - V i) + F j (l - (V j - V i))) →
                            ∀ (i l : ℕ), F i l ≤ a * ↑l + ↑n + (B (i + l) - B i) + (E (i + l) - E i) := by
  sorry

end