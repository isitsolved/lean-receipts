module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 1facef871749; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Prescribed.Simple
--   Prescribed.Product
--   Prescribed.coupled
--   Prescribed.complete
--   Prescribed.Rainbow
--   Prescribed.Solvable
--   Prescribed.Cover
--   Prescribed.Determines

theorem Prescribed.complete_iff :
    ∀ {V D : Type} [inst : Fintype V] [inst_1 : Fintype D] [inst_2 : DecidableEq D] [Nonempty D]
      (R : V → V → ℕ),
      (∃ C, Prescribed.Simple C ∧ Prescribed.Product (Prescribed.coupled R) C Prescribed.complete) ↔ Prescribed.Rainbow D R := by
  sorry

theorem Prescribed.factor_iff :
    ∀ {X Y D : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype D]
      [inst_3 : DecidableEq D] [Nonempty D] (I : X → Y → ℕ), Prescribed.Solvable D I ↔ Prescribed.Cover D I := by
  sorry

theorem Prescribed.principal :
    ∀ {V : Type} [inst : Fintype V] {B C E A : V → V → ℕ} {S : Set V},
      Prescribed.Determines B S →
        Prescribed.Simple C →
          Prescribed.Simple E →
            Prescribed.Product B C A → Prescribed.Product B E A → (∀ i ∈ S, ∀ j ∈ S, C i j = E i j) → C = E := by
  sorry

end