module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt ab90cb55b4ed; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem Theory.RadialEnvelope.effective :
    ∀ {M : ℝ} (X Y : UnsolvedTargets.HeightProbe.Product) {h : ℝ},
      0 < h →
        M = 1 + X.budget + Y.budget →
          M ≤ h ^ 2 →
            3 / 4 ≤ X.value h ∧
              3 / 4 ≤ Y.value h ∧ |(X.value h / Y.value h) ^ 2 - 1 - 2 * (X.slope - Y.slope) / h ^ 2| ≤ 2 * M ^ 2 / h ^ 4 := by
  sorry

theorem Theory.RadialEnvelope.distinguish_iff :
    ∀ (P ε : ℝ), UnsolvedTargets.HeightProbe.distinguish P ε ↔ 2 * ε < |P - 1| := by
  sorry

theorem Theory.RadialEnvelope.solution :
    UnsolvedTargets.finiteHeightResolution := by
  sorry

end