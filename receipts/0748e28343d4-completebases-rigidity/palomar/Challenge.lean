module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 0748e28343d4; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem CompleteBases.rigidity :
    ∀ {D I : Type} [inst : Fintype D] [inst_1 : DecidableEq D] [inst_2 : Fintype I] [Nonempty D]
      {B : I → N3.Mat D},
      N3.IsMUB B →
        Fintype.card I = Fintype.card D + 1 →
          ∀ {X : I → N3.Mat D},
            N3.Stationary (N3.atoms B) X →
              ∃ Y, ∀ (i : I) (a : D), N3.move (X i) (N3.atoms B i a) = N3.move Y (N3.atoms B i a) := by
  sorry

theorem CompleteBases.algebraic :
    ∀ {D I : Type} [inst : Fintype D] [inst_1 : DecidableEq D] {B : I → N3.Mat D} {r s : I}
      {e : D} [inst_2 : Fintype I],
      N3.Normal B r s e → N3.IsMUB B → Fintype.card I = Fintype.card D + 1 → N3.AlgebraicEntries B := by
  sorry

theorem CompleteBases.finite_solutions :
    ∀ {I D : Type} [inst : Fintype D] [inst_1 : DecidableEq D] [inst_2 : Fintype I]
      (r s : I) (e : D), r ≠ s → Fintype.card I = Fintype.card D + 1 → (N3.solutions r s e).Finite := by
  sorry

end