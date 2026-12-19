module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 6d9fb652b657; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Frankl78.Family
--   Frankl78.UC
--   Frankl78.HasNonemptyMember
--   Frankl78.HalfPoint

theorem frankl78_expanded :
    ∀ {α : Type u_1} [inst : DecidableEq α] (F : Finset (Finset α)),
      (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
        (∃ A ∈ F, A.Nonempty) → F.card ≤ 78 → ∃ x ∈ F.biUnion id, F.card ≤ 2 * {A ∈ F | x ∈ A}.card := by
  sorry

theorem frankl78_witness :
    ∀ {α : Type u_1} (F : Finset (Finset α)),
      (∀ A ∈ F, ∀ B ∈ F, ∃ C ∈ F, ∀ (x : α), x ∈ C ↔ x ∈ A ∨ x ∈ B) →
        (∃ A ∈ F, ∃ x, x ∈ A) → F.card ≤ 78 → ∃ x, ∃ G ⊆ F, (∀ A ∈ G, x ∈ A) ∧ F.card ≤ 2 * G.card := by
  sorry

theorem frankl78_exact :
    ∀ {α : Type u_1} (F : Finset (Finset α)),
      (∀ A ∈ F, ∀ B ∈ F, ∃ C ∈ F, ∀ (x : α), x ∈ C ↔ x ∈ A ∨ x ∈ B) →
        F.card = 78 → ∃ x, ∃ G ⊆ F, (∀ A ∈ G, x ∈ A) ∧ 39 ≤ G.card := by
  sorry

theorem Frankl78.frankl_at_most_78_v54 :
    ∀ {α : Type u_1} [inst : DecidableEq α] {F : Frankl78.Family α},
      Frankl78.UC F → Frankl78.HasNonemptyMember F → Finset.card F ≤ 78 → Frankl78.HalfPoint F := by
  sorry

end