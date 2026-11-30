module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 0313b88d5993; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Erdos1112.Question
--   Erdos1112.QuestionInt
--   Erdos1112.RatioWorks
--   Erdos1112.IsVarLacunaryWith
--   Erdos1112.HasGapsIn
--   Erdos1112.kFoldSumset

theorem Erdos1112.erdos_1112 :
    ∀ (k d₁ d₂ : ℕ), 3 ≤ k → 1 ≤ d₁ → d₁ < d₂ → (Erdos1112.Question k d₁ d₂ ↔ k + 1 ≤ d₂) := by
  sorry

theorem Erdos1112.erdos_1112_int :
    ∀ (k d₁ d₂ : ℕ), 3 ≤ k → 1 ≤ d₁ → d₁ < d₂ → (Erdos1112.QuestionInt k d₁ d₂ ↔ k + 1 ≤ d₂) := by
  sorry

theorem Erdos1112.erdos_1112_existence_bound :
    ∀ (k d₁ d₂ : ℕ),
      3 ≤ k → 1 ≤ d₁ → d₁ < d₂ → k + 1 ≤ d₂ → Erdos1112.RatioWorks k d₁ d₂ (d₂ + 2) := by
  sorry

theorem Erdos1112.erdos_1112_strong_nonexistence :
    ∀ (k d₁ d₂ : ℕ),
      3 ≤ k →
        1 ≤ d₁ →
          d₁ < d₂ →
            d₂ ≤ k →
              ∀ (R : ℕ → ℕ),
                ∃ b,
                  Erdos1112.IsVarLacunaryWith R b ∧
                    ∀ (a : ℕ → ℕ), Erdos1112.HasGapsIn d₁ d₂ a → (Erdos1112.kFoldSumset k a ∩ Set.range b).Nonempty := by
  sorry

theorem Erdos1112.question_iff_questionInt :
    ∀ (k d₁ d₂ : ℕ), Erdos1112.Question k d₁ d₂ ↔ Erdos1112.QuestionInt k d₁ d₂ := by
  sorry

end