module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 686d1bfa0c88; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   SparseHits.Sample
--   SparseHits.poi
--   SparseHits.iterReal

theorem SparseHits.truncation_real :
    ∀ (s : ℕ → SparseHits.Sample) (R : ℕ) (M t : ℝ),
      0 ≤ t →
        (∀ (n i : ℕ), i ∈ (s n).I → ((s n).B i).card ≤ R) →
          (∀ (n : ℕ), (s n).mean (s n).I ≤ M) →
            ∀ (δ : ℕ → ℝ),
              Filter.Tendsto δ Filter.atTop (nhds 0) →
                (∀ (n i : ℕ), i ∈ (s n).I → (s n).q i ≤ δ n) →
                  ((∀ (k : ℕ), Filter.Tendsto (fun n => (s n).pmf k) Filter.atTop (nhds (SparseHits.poi t k))) ↔
                    Filter.Tendsto
                      (fun z =>
                        have g := s z.2;
                        have J := g.keepReal z.1;
                        |g.mean J - t| + |g.var J - t| + g.bad J)
                      SparseHits.iterReal (nhds 0)) := by
  sorry

end