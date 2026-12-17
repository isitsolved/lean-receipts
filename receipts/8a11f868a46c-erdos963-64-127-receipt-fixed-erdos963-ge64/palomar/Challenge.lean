module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 8a11f868a46c; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem Erdos963.Erdos963_ge64 :
    ∀ (A : Finset ℝ),
      64 ≤ A.card → ∃ B ⊆ A, B.card = 6 ∧ ∀ (S T : Finset ℝ), S ⊆ B → T ⊆ B → S.sum id = T.sum id → S = T := by
  sorry

theorem Erdos963.Erdos963_64_127 :
    ∀ (A : Finset ℝ),
      64 ≤ A.card → A.card ≤ 127 → ∃ B ⊆ A, B.card = 6 ∧ ∀ (S T : Finset ℝ), S ⊆ B → T ⊆ B → S.sum id = T.sum id → S = T := by
  sorry

theorem referee963 :
    ∀ (A : Finset ℝ),
      64 ≤ A.card →
        A.card ≤ 127 →
          ∃ B ⊆ A, (2 ^ B.card ≤ A.card ∧ A.card < 2 ^ (B.card + 1)) ∧ Set.InjOn (fun s => ∑ x ∈ s, x) ↑B.powerset := by
  sorry

end