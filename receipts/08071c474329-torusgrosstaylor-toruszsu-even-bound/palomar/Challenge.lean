module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 08071c474329; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Theory.EuclideanWord.Strings.torusZSU
--   Theory.EuclideanWord.Strings.coefSU
--   Theory.EuclideanWord.Hurwitz.coverCount
--   Theory.EuclideanWord.Hurwitz.diagrams
--   Theory.EuclideanWord.Strings.content
--   Theory.EuclideanWord.Hurwitz.classSpace
--   Theory.EuclideanWord.Hurwitz.swapOpClass
--   Theory.EuclideanWord.Hurwitz.CutJoin
--   Theory.EuclideanWord.Hurwitz.Independent
--   Theory.EuclideanWord.Strings.sheetCoef

theorem Theory.EuclideanWord.Strings.torusZSU_even_bound :
    ∀ {t : ℝ},
      0 < t →
        ∀ (h : ℕ),
          ∃ K,
            ∀ (N : ℕ),
              1 ≤ N →
                |Theory.EuclideanWord.Strings.torusZSU N t -
                      ∑ j ∈ Finset.range (h + 1), Theory.EuclideanWord.Strings.coefSU (2 * j) t / ↑N ^ (2 * j)| ≤
                  K / ↑N ^ (2 * h + 2) := by
  sorry

theorem Theory.EuclideanWord.Strings.torusZSU_even_orders :
    ∀ {t : ℝ},
      0 < t →
        ∀ (h : ℕ),
          Filter.Tendsto
            (fun N =>
              ↑N ^ (2 * h) *
                (Theory.EuclideanWord.Strings.torusZSU N t -
                  ∑ j ∈ Finset.range h, Theory.EuclideanWord.Strings.coefSU (2 * j) t / ↑N ^ (2 * j)))
            Filter.atTop (nhds (Theory.EuclideanWord.Strings.coefSU (2 * h) t)) := by
  sorry

theorem Theory.EuclideanWord.Strings.coefSU_odd :
    ∀ (m : ℕ) (t : ℝ), Theory.EuclideanWord.Strings.coefSU (2 * m + 1) t = 0 := by
  sorry

theorem Theory.EuclideanWord.Hurwitz.coverCount_eq :
    ∀ (n k : ℕ),
      ↑(Theory.EuclideanWord.Hurwitz.coverCount n k) =
        ↑n.factorial * ∑ δ ∈ Theory.EuclideanWord.Hurwitz.diagrams n, Theory.EuclideanWord.Strings.content δ ^ k := by
  sorry

theorem Theory.EuclideanWord.Hurwitz.coverCount_eq_trace :
    ∀ (n k : ℕ),
      ↑(Theory.EuclideanWord.Hurwitz.coverCount n k) =
        ↑n.factorial *
          (LinearMap.trace ℚ ↥(Theory.EuclideanWord.Hurwitz.classSpace n)) (Theory.EuclideanWord.Hurwitz.swapOpClass n ^ k) := by
  sorry

theorem Theory.EuclideanWord.Hurwitz.cutJoin :
    ∀ (N n : ℕ), Theory.EuclideanWord.Hurwitz.CutJoin N n := by
  sorry

theorem Theory.EuclideanWord.Hurwitz.independent :
    ∀ (n : ℕ), Theory.EuclideanWord.Hurwitz.Independent n := by
  sorry

theorem Theory.EuclideanWord.Strings.hasSum_coefSU_covers :
    ∀ {t : ℝ},
      0 < t →
        ∀ (j : ℕ),
          HasSum (fun p => Real.exp (-(t / 2)) ^ (p.1 + p.2) * Theory.EuclideanWord.Strings.sheetCoef t j p.1 p.2)
            (Theory.EuclideanWord.Strings.coefSU j t) := by
  sorry

theorem Theory.EuclideanWord.Strings.torusZSU_even_bound_covers :
    ∀ {t : ℝ},
      0 < t →
        ∀ (h : ℕ),
          ∃ K,
            ∀ (N : ℕ),
              1 ≤ N →
                |Theory.EuclideanWord.Strings.torusZSU N t -
                      ∑ j ∈ Finset.range (h + 1),
                        (∑' (p : ℕ × ℕ),
                            Real.exp (-(t / 2)) ^ (p.1 + p.2) * Theory.EuclideanWord.Strings.sheetCoef t (2 * j) p.1 p.2) /
                          ↑N ^ (2 * j)| ≤
                  K / ↑N ^ (2 * h + 2) := by
  sorry

theorem Theory.EuclideanWord.Strings.sheetCoef_odd :
    ∀ (t : ℝ) {j : ℕ},
      Odd j → ∀ (n m : ℕ), Theory.EuclideanWord.Strings.sheetCoef t j n m = 0 := by
  sorry

theorem Theory.EuclideanWord.Strings.coefSU_lower :
    ∀ {t : ℝ},
      0 < t → ∀ (k : ℕ), (Real.exp (-(t / 2)) * (t / 2) * ↑k) ^ k ≤ Theory.EuclideanWord.Strings.coefSU (2 * k) t := by
  sorry

theorem Theory.EuclideanWord.Strings.expansion_diverges :
    ∀ {t z : ℝ},
      0 < t → z ≠ 0 → ¬Summable fun k => Theory.EuclideanWord.Strings.coefSU (2 * k) t * z ^ (2 * k) := by
  sorry

end