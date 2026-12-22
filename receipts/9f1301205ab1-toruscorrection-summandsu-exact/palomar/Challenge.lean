module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 9f1301205ab1; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Theory.EuclideanWord.Strings.Diagram
--   Theory.EuclideanWord.Strings.size
--   Theory.EuclideanWord.Strings.summandSU
--   Theory.EuclideanWord.Strings.content
--   Theory.EuclideanWord.Strings.transpose
--   Theory.EuclideanWord.Strings.torusZSU
--   Theory.EuclideanWord.Strings.torusCorrection

theorem Theory.EuclideanWord.Strings.summandSU_exact :
    ∀ {N : ℕ},
      1 ≤ N →
        ∀ (t : ℝ) {δ δ' : Theory.EuclideanWord.Strings.Diagram},
          8 * (Theory.EuclideanWord.Strings.size δ + Theory.EuclideanWord.Strings.size δ') ≤ N →
            Theory.EuclideanWord.Strings.summandSU N t (δ, δ') =
              Real.exp (-(t / 2 * ↑(Theory.EuclideanWord.Strings.size δ + Theory.EuclideanWord.Strings.size δ'))) *
                Real.exp
                  (-(t * ↑(Theory.EuclideanWord.Strings.content δ + Theory.EuclideanWord.Strings.content δ')) / ↑N +
                    t / 2 * (↑(Theory.EuclideanWord.Strings.size δ) - ↑(Theory.EuclideanWord.Strings.size δ')) ^ 2 / ↑N ^ 2) := by
  sorry

theorem Theory.EuclideanWord.Strings.content_transpose :
    ∀ (δ : Theory.EuclideanWord.Strings.Diagram),
      Theory.EuclideanWord.Strings.content (Theory.EuclideanWord.Strings.transpose δ) =
        -Theory.EuclideanWord.Strings.content δ := by
  sorry

theorem Theory.EuclideanWord.Strings.torusZSU_first_order :
    ∀ {t : ℝ},
      0 < t →
        Filter.Tendsto
          (fun N => ↑N * (Theory.EuclideanWord.Strings.torusZSU N t - (Theory.ThermalCircle.euler (t / 2))⁻¹ ^ 2))
          Filter.atTop (nhds 0) := by
  sorry

theorem Theory.EuclideanWord.Strings.torusZSU_second_order :
    ∀ {t : ℝ},
      0 < t →
        Filter.Tendsto
          (fun N => ↑N ^ 2 * (Theory.EuclideanWord.Strings.torusZSU N t - (Theory.ThermalCircle.euler (t / 2))⁻¹ ^ 2))
          Filter.atTop (nhds (Theory.EuclideanWord.Strings.torusCorrection t)) := by
  sorry

theorem Theory.EuclideanWord.Strings.torusCorrection_pos :
    ∀ {t : ℝ},
      0 < t → 0 < Theory.EuclideanWord.Strings.torusCorrection t := by
  sorry

theorem Theory.EuclideanWord.Strings.torusCorrection_closed :
    ∀ {t : ℝ},
      0 < t →
        Theory.EuclideanWord.Strings.torusCorrection t =
          t ^ 2 * (Theory.ThermalCircle.euler (t / 2))⁻¹ *
              ∑' (δ : Theory.EuclideanWord.Strings.Diagram),
                ↑(Theory.EuclideanWord.Strings.content δ) ^ 2 * Real.exp (-(t / 2)) ^ Theory.EuclideanWord.Strings.size δ +
            t * (Theory.ThermalCircle.euler (t / 2))⁻¹ ^ 2 *
              ∑' (n : ℕ+), ↑↑n * ↑((ArithmeticFunction.sigma 1) ↑n) * Real.exp (-(t / 2)) ^ ↑n := by
  sorry

end