module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 6e9b04f61e0d; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Theory.GaussianString.gaussianLoops
--   Theory.GaussianString.zeroTemp
--   Theory.GaussianString.thermalDiff
--   Theory.GaussianString.zeroPoint
--   Theory.GaussianString.thermalLimit

theorem Theory.GaussianString.staticForce_iff :
    ∀ (σ : ℝ) {R : ℕ},
      0 < R → ∀ (z : ℝ), (Theory.GaussianString.gaussianLoops σ).staticForce R z ↔ z = σ + Real.pi / (12 * ↑R ^ 2) := by
  sorry

theorem Theory.GaussianString.force_eq :
    ∀ (σ : ℝ) {R T : ℕ},
      1 ≤ R →
        1 ≤ T →
          ∀ (v k : ℕ),
            (Theory.GaussianString.gaussianLoops σ).force R T v k =
              σ + Theory.GaussianString.zeroTemp ↑R ↑(k + 1) + ↑(k + 1) ^ 2 * Theory.GaussianString.thermalDiff R T (k + 1) := by
  sorry

theorem Theory.GaussianString.zeroPoint_eq :
    ∀ {r : ℕ},
      1 ≤ r → Theory.GaussianString.zeroPoint r = (Real.pi / (4 * ↑r)).cot - 1 := by
  sorry

theorem Theory.GaussianString.abs_zeroTemp_sub_le :
    ∀ {R d : ℝ},
      1 ≤ R → 1 ≤ d → |Theory.GaussianString.zeroTemp R d - Real.pi / (12 * R ^ 2)| ≤ (Real.pi / 12 + Real.pi ^ 3 / 32) / d := by
  sorry

theorem Theory.GaussianString.tendsto_thermalDiff :
    ∀ {R T : ℕ},
      1 ≤ R →
        1 ≤ T →
          Filter.Tendsto (fun d => ↑d ^ 2 * Theory.GaussianString.thermalDiff R T d) Filter.atTop
            (nhds (Theory.GaussianString.thermalLimit R T)) := by
  sorry

theorem Theory.GaussianString.tendsto_force :
    ∀ (σ : ℝ) {R T : ℕ},
      1 ≤ R →
        1 ≤ T →
          ∀ (v : ℕ),
            Filter.Tendsto (fun k => (Theory.GaussianString.gaussianLoops σ).force R T v k) Filter.atTop
              (nhds (σ + Real.pi / (12 * ↑R ^ 2) + Theory.GaussianString.thermalLimit R T)) := by
  sorry

theorem Theory.GaussianString.thermalLimit_pos :
    ∀ {R T : ℕ}, 1 ≤ R → 1 ≤ T → 0 < Theory.GaussianString.thermalLimit R T := by
  sorry

theorem Theory.GaussianString.tendsto_thermalLimit :
    ∀ {R : ℕ},
      1 ≤ R → Filter.Tendsto (fun T => Theory.GaussianString.thermalLimit R T) Filter.atTop (nhds 0) := by
  sorry

theorem Theory.GaussianString.confiningStringForce_gaussian :
    ∀ {σ : ℝ},
      0 < σ → UnsolvedTargets.confiningStringForce fun x => Theory.GaussianString.gaussianLoops σ := by
  sorry

end