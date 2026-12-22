module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 5cb06766a3f6; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Theory.MomentSharp.StrictSlopes
--   Theory.MomentSharp.Universal
--   Theory.MomentSharp.data
--   Theory.MomentSharp.Fits

theorem Theory.MomentSharp.two_optimal :
    ∀ {F : ℝ},
      F < 2 →
        ∃ s M,
          StrictMono s ∧
            (∀ (i : Fin 5), 0 < M i) ∧
              (Theory.MomentApproximation.OrderedSlopes s fun i => Real.log (M i)) ∧
                (Theory.MomentSharp.StrictSlopes s fun i => Real.log (M i)) ∧
                  ∀ (κ : Type u_1) [inst : Fintype κ] (a x : κ → ℝ),
                    (∀ (k : κ), 0 ≤ a k) →
                      (∀ (k : κ), 0 < x k) → ¬∀ (j : Fin 5), M j ≤ ∑ k, a k * x k ^ s j ∧ ∑ k, a k * x k ^ s j ≤ F * M j := by
  sorry

theorem Theory.MomentSharp.factor_iff :
    ∀ (F : ℝ),
      (∀ (s M : Fin 5 → ℝ),
          StrictMono s →
            (∀ (i : Fin 5), 0 < M i) →
              (Theory.MomentApproximation.OrderedSlopes s fun i => Real.log (M i)) →
                ∃ a x,
                  (∀ (i : Fin 5), 0 ≤ a i) ∧
                    (∀ (i : Fin 5), 0 < x i) ∧ ∀ (j : Fin 5), M j < ∑ i, a i * x i ^ s j ∧ ∑ i, a i * x i ^ s j < F * M j) ↔
        2 ≤ F := by
  sorry

theorem Theory.MomentSharp.ratio_readings :
    ∀ {ι : Type u_1} [inst : LinearOrder ι] [inst_1 : Fintype ι] [Nonempty ι]
      {ρ : Type u_2} {Γ : Type u_3} {s M : ι → ℝ},
      StrictMono s →
        (∀ (i : ι), 0 < M i) →
          (Theory.MomentApproximation.OrderedSlopes s fun i => Real.log (M i)) →
            ∀ (num den : ρ → ι) (grp : ρ → Γ) (g : Γ → ℝ),
              (∀ (q : Γ), 0 < g q) →
                ∃ a x,
                  (∀ (i : ι), 0 ≤ a i) ∧
                    (∀ (i : ι), 0 < x i) ∧
                      ∀ (r : ρ),
                        (1 - 3 / 5) * (g (grp r) * (M (num r) / M (den r))) <
                            4 / 5 * g (grp r) * ((∑ i, a i * x i ^ s (num r)) / ∑ i, a i * x i ^ s (den r)) ∧
                          4 / 5 * g (grp r) * ((∑ i, a i * x i ^ s (num r)) / ∑ i, a i * x i ^ s (den r)) <
                            (1 + 3 / 5) * (g (grp r) * (M (num r) / M (den r))) := by
  sorry

theorem Theory.MomentSharp.universal_iff :
    ∀ (δ : ℝ), Theory.MomentSharp.Universal δ ↔ 3 / 5 ≤ δ := by
  sorry

theorem Theory.MomentSharp.line_slopes :
    ∀ {T : ℝ},
      0 ≤ T →
        ∀ (p d : ℝ × ℝ) {ι : Type u_1} [inst : LinearOrder ι] [Fintype ι] {s : ι → ℝ},
          StrictMono s →
            Theory.MomentApproximation.OrderedSlopes s fun i => Real.log (Theory.MomentSharp.data T (p + s i • d)) := by
  sorry

theorem Theory.MomentSharp.no_universal :
    ∀ {δ : ℝ},
      δ < 1 →
        ∃ n T,
          0 < T ∧
            ∀ (κ : Type u_1) [inst : Fintype κ] (a x y : κ → ℝ) (g : ℕ → ℝ),
              (∀ (k : κ), 0 ≤ a k) → (∀ (k : κ), 0 < x k) → (∀ (k : κ), 0 < y k) → ¬Theory.MomentSharp.Fits δ T n a x y g := by
  sorry

end