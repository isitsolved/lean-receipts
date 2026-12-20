module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 6f0bcbafba9b; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem LindbladGenerators.characterization :
    ∀ {n : Type u_1} [inst : Fintype n] [inst_1 : DecidableEq n] [Nonempty n]
      (L : Theory.Lindblad.Op n), Theory.Lindblad.ExponentialChannels L ↔ Theory.Lindblad.GKSL L := by
  sorry

theorem LindbladGenerators.generator :
    ∀ {n : Type u_1} [inst : Fintype n] [inst_1 : DecidableEq n] [Nonempty n]
      {f : ℝ → Theory.Lindblad.Op n},
      Theory.Lindblad.Semigroup f → ∃ L, Theory.Lindblad.GKSL L ∧ ∀ (t : ℝ), 0 ≤ t → f t = NormedSpace.exp (t • L) := by
  sorry

theorem LindbladGenerators.exponential :
    ∀ {n : Type u_1} [inst : Fintype n] [inst_1 : DecidableEq n]
      (L : Theory.Lindblad.Op n), Theory.Lindblad.GKSL L → Theory.Lindblad.Semigroup fun t => NormedSpace.exp (t • L) := by
  sorry

end