module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt fa9040d70e22; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Theory.MomentApproximation.OrderedSlopes
--   Theory.MomentApproximation.Peaks

theorem Theory.MomentApproximation.two :
    ∀ {ι : Type u_1} [inst : LinearOrder ι] [inst_1 : Fintype ι] [Nonempty ι]
      {s M : ι → ℝ},
      StrictMono s →
        (∀ (i : ι), 0 < M i) →
          (Theory.MomentApproximation.OrderedSlopes s fun i => Real.log (M i)) →
            ∃ a x,
              (∀ (i : ι), 0 ≤ a i) ∧
                (∀ (i : ι), 0 < x i) ∧ ∀ (j : ι), M j < ∑ i, a i * x i ^ s j ∧ ∑ i, a i * x i ^ s j < 2 * M j := by
  sorry

theorem Theory.MomentApproximation.combine :
    ∀ {ι : Type u_1} [inst : LinearOrder ι] [inst_1 : Fintype ι] [Nonempty ι]
      {K : ι → ι → ℝ},
      Theory.MomentApproximation.Peaks K →
        ∃ w, (∀ (i : ι), 0 ≤ w i) ∧ ∀ (j : ι), 1 < ∑ i, w i * K i j ∧ ∑ i, w i * K i j < 2 := by
  sorry

theorem Theory.MomentApproximation.finite_prefix :
    ∀ {M : ℕ → ℝ},
      (∀ (i : ℕ), 0 < M i) →
        Theory.SymmetricMoments.Adjacent M →
          ∀ (m : ℕ),
            ∃ a x,
              (∀ (i : Fin (m + 1)), 0 ≤ a i) ∧
                (∀ (i : Fin (m + 1)), 0 < x i) ∧ ∀ j ≤ m, M j < ∑ i, a i * x i ^ j ∧ ∑ i, a i * x i ^ j < 2 * M j := by
  sorry

theorem Theory.MomentApproximation.three_fifths :
    ∀ {A B C D g : ℝ},
      0 < A →
        0 < B →
          0 < g →
            A < C →
              C < 2 * A →
                B < D →
                  D < 2 * B →
                    (1 - 3 / 5) * (g * (A / B)) < 4 / 5 * g * (C / D) ∧ 4 / 5 * g * (C / D) < (1 + 3 / 5) * (g * (A / B)) := by
  sorry

end