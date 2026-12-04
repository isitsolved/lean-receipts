module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 6c1e09d7583c; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   OMA.S_mo_511513.claim

theorem OMA.disproof :
    ¬OMA.S_mo_511513.claim := by
  sorry

theorem SparseWalk.unbounded_ratios :
    ∀ (b : ℕ → ℝ),
      (∀ (n : ℕ), 0 < b n) →
        ∀ {ρ : ℝ},
          0 < ρ →
            ρ < 1 →
              (∀ (n : ℕ), b n ≤ ρ ^ n) →
                ∀ (s : ℕ → ℕ),
                  Filter.Tendsto s Filter.atTop Filter.atTop →
                    (∀ᶠ (n : ℕ) in Filter.atTop, 1 ≤ s n) →
                      (∀ᶠ (n : ℕ) in Filter.atTop, s n ≤ n) → ∀ {M : ℝ}, 0 < M → ∀ (N : ℕ), ∃ n ≥ N, M < b (n - s n) / b n := by
  sorry

theorem SparseWalk.unbounded_returns_for_shift :
    ∀ (s : ℕ → ℕ),
      Filter.Tendsto s Filter.atTop Filter.atTop →
        (∀ᶠ (n : ℕ) in Filter.atTop, s n ≤ n) →
          ∃ P X,
            MeasureTheory.IsProbabilityMeasure P ∧
              (∀ (i : ℕ), Measurable (X i)) ∧
                ProbabilityTheory.iIndepFun X P ∧
                  (∀ (i : ℕ), MeasureTheory.Measure.map (X i) P = MeasureTheory.Measure.map (X 0) P) ∧
                    MeasureTheory.Integrable (fun ω => ↑(X 0 ω)) P ∧
                      ∫ (ω : ℕ → ℕ), ↑(X 0 ω) ∂P = 0 ∧
                        0 < P {ω | X 0 ω = 0} ∧
                          0 < P {ω | X 0 ω = 1} ∧
                            (∀ (u b : ℤ), 1 < u → ∃ z ∈ {z | 0 < P {ω | X 0 ω = z}}, ¬u ∣ z - b) ∧
                              (∀ (n : ℕ), 0 < P.real {ω | ∑ i ∈ Finset.range n, X i ω = 0}) ∧
                                ∀ (j : ℕ),
                                  ∃ n ≥ j + 1,
                                    ↑(j + 1) <
                                      P.real {ω | ∑ i ∈ Finset.range (n - s n), X i ω = 0} /
                                        P.real {ω | ∑ i ∈ Finset.range n, X i ω = 0} := by
  sorry

end