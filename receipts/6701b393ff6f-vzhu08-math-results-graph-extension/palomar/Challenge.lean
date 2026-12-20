module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 6701b393ff6f; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   SmallRows.Witness
--   SmallRows.Domain

theorem SmallRows.graph_extension :
    ∀ {K : Type u_1} {R : Type u_2} {X : Type u_3} [inst : RCLike K]
      [inst_1 : NormedAddCommGroup R] [inst_2 : NormedSpace K R] [inst_3 : NormedAddCommGroup X] [inst_4 : NormedSpace K X]
      (T : R →ₗ[K] X) (w : X →L[K] K) (M : ℝ),
      0 ≤ M → (∀ (a : R), ‖w (T a)‖ ≤ M * max ‖T a‖ ‖a‖) → ∃ h, ‖h‖ ≤ M ∧ ∀ (a : R), ‖(w - h) (T a)‖ ≤ M * ‖a‖ := by
  sorry

theorem SmallRows.missing_row :
    ∀ {K : Type u_1} {R : Type u_2} {X : Type u_3} [inst : RCLike K]
      [inst_1 : NormedAddCommGroup R] [inst_2 : NormedSpace K R] [inst_3 : NormedAddCommGroup X] [inst_4 : NormedSpace K X]
      {T : R →ₗ[K] X} {w : X →L[K] K} {b : ℝ}, 0 ≤ b → ¬SmallRows.Witness T w b → ∃ u, SmallRows.Domain T u ∧ ‖w - u‖ ≤ b := by
  sorry

theorem SmallRows.threshold_iff :
    ∀ {K : Type u_1} {R : Type u_2} {X : Type u_3} [inst : RCLike K]
      [inst_1 : NormedAddCommGroup R] [inst_2 : NormedSpace K R] [inst_3 : NormedAddCommGroup X] [inst_4 : NormedSpace K X]
      (T : R →ₗ[K] X) (w : X →L[K] K) (d : ℝ),
      (∀ (u : X →L[K] K), SmallRows.Domain T u → d ≤ ‖w - u‖) ↔ ∀ (b : ℝ), 0 ≤ b → b < d → SmallRows.Witness T w b := by
  sorry

theorem SmallRows.positive_iff :
    ∀ {K : Type u_1} {R : Type u_2} {X : Type u_3} [inst : RCLike K]
      [inst_1 : NormedAddCommGroup R] [inst_2 : NormedSpace K R] [inst_3 : NormedAddCommGroup X] [inst_4 : NormedSpace K X]
      (T : R →ₗ[K] X) (w : X →L[K] K),
      (∃ d, 0 < d ∧ ∀ (u : X →L[K] K), SmallRows.Domain T u → d ≤ ‖w - u‖) ↔ ∃ b, 0 < b ∧ SmallRows.Witness T w b := by
  sorry

end