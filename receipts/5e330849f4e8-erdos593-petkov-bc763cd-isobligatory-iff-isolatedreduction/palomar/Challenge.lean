module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 5e330849f4e8; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem Erdos593.TripleSystem.isObligatory_iff_isolatedReduction_intrinsic :
    ∀ {V E : Type u_1} (F : Erdos593.TripleSystem V E)
      [Fintype V] [Fintype E], F.IsObligatory ↔ F.isolatedReduction.Intrinsic := by
  sorry

theorem Erdos593.TripleSystem.isObligatory_iff_constructible_isolatedReduction :
    ∀ {V E : Type u_1}
      (F : Erdos593.TripleSystem V E) [Fintype V] [Fintype E], F.IsObligatory ↔ F.isolatedReduction.Constructible := by
  sorry

theorem Erdos593.TripleSystem.not_isObligatory_of_not_linear :
    ∀ {V : Type u_1} {E : Type u_2} (F : Erdos593.TripleSystem V E),
      ¬F.Linear → ¬F.IsObligatory := by
  sorry

end