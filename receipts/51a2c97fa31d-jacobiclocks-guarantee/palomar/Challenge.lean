module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 51a2c97fa31d; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Theory.JacobiBounds.altered
--   Theory.JacobiBounds.observation

theorem Theory.JacobiBounds.guarantee :
    ∀ {h ε : ℝ},
      0 < h → h ≤ 1 / 1000 → ε ∈ Set.Icc 0 (h ^ 2) → UnsolvedTargets.MovingProbe.succeeds h ε (1200 * h + 20 * (ε / h ^ 2)) := by
  sorry

theorem Theory.JacobiBounds.altered_report :
    ∀ {h ε : ℝ} (hh : 0 < h) (hi : h ≤ 1 / 1000) (he : ε ∈ Set.Icc 0 (h ^ 2)),
      (Theory.JacobiBounds.altered hh hi he).reports ε (Theory.JacobiBounds.observation h) := by
  sorry

theorem Theory.JacobiBounds.impossible :
    ∀ {h ε : ℝ},
      0 < h →
        h ≤ 1 / 1000 →
          ε ∈ Set.Icc 0 (h ^ 2) →
            ∀ {R : ℝ}, 2 * R < 3 * (h + ε / h ^ 2) / 1000 → ¬UnsolvedTargets.MovingProbe.succeeds h ε R := by
  sorry

theorem Theory.JacobiBounds.solution :
    UnsolvedTargets.movingClockDensity := by
  sorry

end