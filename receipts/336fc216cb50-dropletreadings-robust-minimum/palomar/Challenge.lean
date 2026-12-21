module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 336fc216cb50; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Theory.Droplet.MomentFit.excludes
--   Theory.Droplet.MomentFit.Represents
--   Theory.Droplet.MomentFit.compatible
--   Theory.Droplet.MomentFit.four
--   Theory.Droplet.MomentFit.pairMargin

theorem Theory.Droplet.MomentFit.robust_minimum :
    ∀ {N n : ℕ} {δ : ℝ},
      2 ≤ N → 0 ≤ δ → δ ≤ 7 / 10000 → (Theory.Droplet.MomentFit.excludes N n δ ↔ 7 ≤ N ∧ 4 ≤ n ∨ 26 ≤ N ∧ 2 ≤ n) := by
  sorry

theorem Theory.Droplet.MomentFit.interpolate :
    ∀ {X Y Z : ℝ} {p q r : ℕ},
      0 < X →
        X < Y →
          Y < Z →
            0 < p →
              0 < r →
                0 < q →
                  ∀ (m : ℕ),
                    ∃ A g,
                      Theory.Droplet.MomentFit.Represents A ∧
                        0 < g ∧
                          g * (A (m + q) / A m) = X ∧
                            g * (A (m + p + q) / A (m + p)) = Y ∧ g * (A (m + p + r + q) / A (m + p + r)) = Z := by
  sorry

theorem Theory.Droplet.MomentFit.four_fails :
    ∀ {N : ℕ},
      7 ≤ N → ∀ {δ : ℝ}, δ ≤ 7 / 10000 → ¬Theory.Droplet.MomentFit.compatible N Theory.Droplet.MomentFit.four δ := by
  sorry

theorem Theory.Droplet.MomentFit.pair_uniform :
    ∀ {δ : ℝ},
      (∀ (N : ℕ), 26 ≤ N → ¬Theory.Droplet.MomentFit.compatible N {(6, 2), (5, 2)} δ) ↔
        δ < Theory.Droplet.MomentFit.pairMargin := by
  sorry

theorem Theory.Droplet.MomentFit.solution :
    UnsolvedTargets.dropletMomentThreshold := by
  sorry

end