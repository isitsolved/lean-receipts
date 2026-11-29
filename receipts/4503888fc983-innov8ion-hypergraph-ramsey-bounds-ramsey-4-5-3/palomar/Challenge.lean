module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 4503888fc983; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   RamseyBounds.IsRamseyColouring

theorem RamseyBounds.ramsey_4_5_3 :
    ∃ c, RamseyBounds.IsRamseyColouring 3 4 5 c := by
  sorry

theorem RamseyBounds.ramsey_4_6_3 :
    ∃ c, RamseyBounds.IsRamseyColouring 3 4 6 c := by
  sorry

theorem RamseyBounds.ramsey_5_5_3 :
    ∃ c, RamseyBounds.IsRamseyColouring 3 5 5 c := by
  sorry

theorem RamseyBounds.ramsey_6_6_4 :
    ∃ c, RamseyBounds.IsRamseyColouring 4 6 6 c := by
  sorry

theorem RamseyBounds.ramsey_6_6_5 :
    ∃ c, RamseyBounds.IsRamseyColouring 5 6 6 c := by
  sorry

theorem RamseyBounds.not_forall_exists_monochromatic_98 :
    ¬∀ (c : Finset (Fin 98) → Bool),
        ∃ S, S.card = 5 ∧ ∃ color, ∀ e ⊆ S, e.card = 3 → c e = color := by
  sorry

theorem RamseyBounds.not_forall_exists_monochromatic_600 :
    ¬∀ (c : Finset (Fin 600) → Bool),
        ∃ S, S.card = 6 ∧ ∃ color, ∀ e ⊆ S, e.card = 4 → c e = color := by
  sorry

theorem RamseyBounds.not_forall_exists_monochromatic_83 :
    ¬∀ (c : Finset (Fin 83) → Bool),
        ∃ S, S.card = 6 ∧ ∃ color, ∀ e ⊆ S, e.card = 5 → c e = color := by
  sorry

end