module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 3ae0e9970652; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   EFXNPlusFive.ExactStatement

theorem EFXNPlusFive.excess_five :
    ∀ {I : Type u_1} {G : Type u_2} [inst : Fintype I] [inst_1 : Fintype G]
      [inst_2 : DecidableEq G], EFXNPlusFive.ExactStatement I G := by
  sorry

end