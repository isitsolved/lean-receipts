module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt a32ac0e6ef92; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Axial.AdditiveAction
--   Axial.Vec
--   Axial.Mat
--   Axial.Normalized
--   Axial.AxialUnion
--   Axial.Multiplicative.conjugate
--   Axial.Multiplicative.axis

theorem Axial.AdditiveAction.subgroup :
    ∀ {n : ℕ} (g : Axial.AdditiveAction n) (axis : Axial.Vec n),
      (∀ (t : ℚ), Matrix.mulVec (g.matrix t) axis = axis) →
        ∀ (A : Axial.Mat n) (scale : ℚ → ℚ),
          (∀ (s : ℚ), Axial.Normalized (g.conjugate A s) (scale s)) → ∃ H, ↑H = Axial.AxialUnion (g.conjugate A) scale axis := by
  sorry

theorem Axial.Multiplicative.counterexample :
    ∃ scale,
      (∀ (t : ℚˣ), Axial.Normalized (Axial.Multiplicative.conjugate t) (scale t)) ∧
        ¬∃ H, ↑H = Axial.AxialUnion Axial.Multiplicative.conjugate scale Axial.Multiplicative.axis := by
  sorry

theorem Axial.no_minimum_at_zero :
    ∀ {n : ℕ} (t : ℚ), ¬Axial.Normalized 0 t := by
  sorry

end