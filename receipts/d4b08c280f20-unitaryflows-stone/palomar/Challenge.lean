module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt d4b08c280f20; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem UnitaryFlows.stone :
    ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℂ E]
      (F : Theory.Stone.Flow E) [inst_2 : CompleteSpace E],
      ∃! A,
        IsSelfAdjoint A ∧
          (∀ (x : ↥A.domain) (t : ℝ), HasDerivAt (fun s => (F.U s) ↑x) (-Complex.I • (F.U t) (↑A x)) t) ∧
            ∀ (x : E) (t : ℝ), x ∈ A.domain ↔ DifferentiableAt ℝ (fun s => (F.U s) x) t := by
  sorry

theorem UnitaryFlows.stone_iff :
    ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℂ E]
      [inst_2 : CompleteSpace E] (A : E →ₗ.[ℂ] E), IsSelfAdjoint A ↔ ∃! F, Theory.Stone.generator F = A := by
  sorry

theorem UnitaryFlows.invariant :
    ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℂ E]
      (F : Theory.Stone.Flow E) (x : ↥(Theory.Stone.generator F).domain) (t : ℝ),
      (F.U t) ↑x ∈ (Theory.Stone.generator F).domain := by
  sorry

theorem UnitaryFlows.equation :
    ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℂ E]
      (F : Theory.Stone.Flow E) (x : ↥(Theory.Stone.generator F).domain) (t : ℝ),
      Complex.I • deriv (fun s => (F.U s) ↑x) t = ↑(Theory.Stone.generator F) ⟨(F.U t) ↑x, ⋯⟩ := by
  sorry

end