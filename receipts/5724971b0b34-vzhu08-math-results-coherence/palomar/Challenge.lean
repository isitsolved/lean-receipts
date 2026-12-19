module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 5724971b0b34; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   FamilyPacking.Good
--   FamilyPacking.cost
--   FamilyPacking.Family
--   FamilyPacking.Packing
--   FamilyPacking.Saturates
--   FamilyPacking.Attains
--   FamilyPacking.Large
--   FamilyPacking.spare

theorem FamilyPacking.coherence :
    ∀ (F : Set (Finset ℕ)) (E : ℕ → Finset ℕ),
      (∀ (j : ℕ), E j ∈ F) →
        (∀ (k : ℕ), ∃ w, FamilyPacking.Good F w ∧ FamilyPacking.cost E w k ≤ 1 / 2) →
          ∃ w, FamilyPacking.Good F w ∧ ∀ (k : ℕ), FamilyPacking.cost E w k ≤ 1 / 2 := by
  sorry

theorem FamilyPacking.packing_iff :
    ∀ {F : Set (Finset ℕ)},
      FamilyPacking.Family F →
        ∀ (B : Set ℕ), FamilyPacking.Packing F B ↔ ∃ w, FamilyPacking.Good F w ∧ FamilyPacking.Saturates F B w := by
  sorry

theorem FamilyPacking.attainment_iff :
    ∀ (K : Type) [inst : RCLike K] {F : Set (Finset ℕ)},
      FamilyPacking.Family F →
        ∀ (B : Set ℕ) {p q : ℝ}, 1 ≤ p → 0 < q → q ≤ p → (FamilyPacking.Attains K F B p q ↔ FamilyPacking.Packing F B) := by
  sorry

theorem FamilyPacking.vanishing :
    ∀ {F : Set (Finset ℕ)},
      FamilyPacking.Large F → ∀ {w : ℕ → ℝ}, FamilyPacking.Good F w → Filter.Tendsto w Filter.atTop (nhds 0) := by
  sorry

theorem FamilyPacking.no_spare :
    ∀ (K : Type) [inst : RCLike K] {F : Set (Finset ℕ)},
      FamilyPacking.Family F →
        FamilyPacking.Large F →
          ∀ (B : Set ℕ) {p q : ℝ}, 1 ≤ p → 0 < q → q ≤ p → ¬FamilyPacking.Attains K (FamilyPacking.spare F) B p q := by
  sorry

end