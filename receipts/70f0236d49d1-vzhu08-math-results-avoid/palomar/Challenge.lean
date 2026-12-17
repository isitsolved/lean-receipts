module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 70f0236d49d1; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Escape.shadowing
--   Escape.slice
--   Escape.deletable

theorem Escape.avoid :
    ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [CompleteSpace E]
      (T : E ≃L[ℝ] E),
      Escape.shadowing T →
        ¬FiniteDimensional ℝ E →
          ∀ (K : Set E), IsCompact K → ∀ (M r : ℝ), 0 < M → 0 < r → ∃ v, ‖v‖ < r ∧ ∀ k ∈ K, k + v ∉ Escape.slice T M := by
  sorry

theorem Escape.conjugate :
    ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] (T : E ≃L[ℝ] E),
      Escape.deletable T →
        ∀ (ε : ℝ), 0 < ε → ∃ g, (∀ (x : E), ‖g x - T x‖ ≤ ε / 2) ∧ ∀ (y : E) (M : ℝ), ∃ j, M < ‖(g ^ j) y‖ := by
  sorry

end