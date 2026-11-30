module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 7660d165dd28; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   AffineIP.Rich

theorem AffineIP.ae_infinite_sums_and_products :
    ∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
      [MeasureTheory.IsProbabilityMeasure μ] {E : ℕ → Set Ω},
      (∀ (i : ℕ), MeasurableSet (E i)) →
        ProbabilityTheory.iIndepSet E μ →
          ∀ {p : ENNReal},
            0 < p →
              p ≤ 1 →
                (∀ (i : ℕ), 0 < i → p ≤ μ (E i)) →
                  ∀ᵐ (w : Ω) ∂μ,
                    ∃ B,
                      B.Infinite ∧
                        (∀ i ∈ B, 0 < i) ∧ ∀ (t : Finset ℕ), ↑t ⊆ B → t.Nonempty → w ∈ E (∑ i ∈ t, i) ∧ w ∈ E (∏ i ∈ t, i) := by
  sorry

theorem AffineIP.infinite_sums_and_products :
    ∀ {A : Set ℕ},
      AffineIP.Rich A →
        ∃ B, B.Infinite ∧ (∀ i ∈ B, 0 < i) ∧ ∀ (t : Finset ℕ), ↑t ⊆ B → t.Nonempty → ∑ i ∈ t, i ∈ A ∧ ∏ i ∈ t, i ∈ A := by
  sorry

end