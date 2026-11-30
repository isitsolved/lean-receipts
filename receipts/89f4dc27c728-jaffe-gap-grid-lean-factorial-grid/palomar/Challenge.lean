module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 89f4dc27c728; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Jaffe.PrimitiveRep
--   Jaffe.GreatestGap
--   Jaffe.FourGap

theorem Jaffe.factorial_grid :
    ∀ (L a b : ℕ),
      a.Coprime b →
        have M := (L + 2).factorial;
        ∃ F,
          Function.Injective F ∧
            ∀ (z : Fin (b / M) × Fin (a / M)),
              L * a * b ≤ F z ∧ F z < (L + 2) * a * b ∧ M ∣ F z ∧ ¬Jaffe.PrimitiveRep a b (F z) := by
  sorry

theorem Jaffe.uniform_lower_bound :
    ∀ (L a b g : ℕ),
      (L + 2).factorial ≤ a → (L + 2).factorial ≤ b → a.Coprime b → Jaffe.GreatestGap a b g → L * a * b ≤ g := by
  sorry

theorem Jaffe.factor_four_gap :
    ∀ (a b : ℕ), 2 ≤ a → 2 ≤ b → a.Coprime b → Jaffe.FourGap a b := by
  sorry

theorem Jaffe.conjecture72 :
    ∀ (a b g : ℕ), 2 ≤ a → 2 ≤ b → a.Coprime b → Jaffe.GreatestGap a b g → 4 * (a * b - a - b) ≤ g := by
  sorry

theorem Jaffe.counterexample_gaps :
    ¬Jaffe.PrimitiveRep 770 3 13090 ∧
      ¬Jaffe.PrimitiveRep 770 9 82110 ∧ ¬Jaffe.PrimitiveRep 1120 3 20570 ∧ ¬Jaffe.PrimitiveRep 1120 9 129030 := by
  sorry

theorem Jaffe.successor_examples :
    IsLeast {k | 3 < k ∧ k.Coprime 770} 9 ∧ IsLeast {k | 3 < k ∧ k.Coprime 1120} 9 := by
  sorry

end