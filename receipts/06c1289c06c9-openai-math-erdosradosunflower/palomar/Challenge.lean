module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 06c1289c06c9; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem OAI.Combinatorics.Sunflower.erdosRadoSunflower :
    ∀ (r : ℕ),
      3 ≤ r →
        ∃ C,
          1 ≤ C ∧
            ∀ (k : ℕ) (α : Type u_1) (F : Finset (Finset α)),
              (∀ A ∈ F, A.card = k) → C ^ k < F.card → ∃ G ⊆ F, G.card = r ∧ ∃ K, ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K := by
  sorry

end