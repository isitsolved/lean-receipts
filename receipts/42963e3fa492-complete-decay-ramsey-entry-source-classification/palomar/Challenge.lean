module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 42963e3fa492; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   DecayClassification.Admissible
--   DecayClassification.DecayRamsey
--   DecayClassification.Classification
--   DecayClassification.TailTest
--   DecayClassification.SmallTails
--   DecayClassification.edges
--   DecayClassification.Bounded
--   DecayClassification.RegularModels
--   DecayClassification.PaletteGraph
--   DecayClassification.PaletteGraph.weight
--   ErdosProblems.MulticolourTriangleRamsey.triangleRamseyNumber

theorem DecayClassification.source_classification :
    ∀ (a : ℕ → ℝ),
      DecayClassification.Admissible a →
        (DecayClassification.DecayRamsey a ↔
          Summable a ∧ ∀ (C : ℝ), 0 < C → ∀ (N : ℕ), ∃ r ≥ max 2 N, ∑' (j : ℕ), a (r + j) < ↑r ^ (-(C * ↑r))) := by
  sorry

theorem DecayClassification.decay_ramsey_classification :
    DecayClassification.Classification := by
  sorry

theorem DecayClassification.decay_ramsey_iff_tail_test :
    ∀ (a : ℕ → ℝ),
      DecayClassification.Admissible a → (DecayClassification.DecayRamsey a ↔ DecayClassification.TailTest a) := by
  sorry

theorem DecayClassification.tail_test_iff_small_tails :
    ∀ (a : ℕ → ℝ),
      (∀ (i : ℕ), 0 ≤ a i) → (DecayClassification.TailTest a ↔ DecayClassification.SmallTails a) := by
  sorry

theorem DecayClassification.edges_card_choose_two :
    ∀ (n : ℕ), (DecayClassification.edges n).card = n.choose 2 := by
  sorry

theorem DecayClassification.bounded_iff_choose_two :
    ∀ {n : ℕ} (a : ℕ → ℝ) (c : Fin n × Fin n → ℕ),
      DecayClassification.Bounded a c ↔ ∀ (i : ℕ), ↑{e ∈ DecayClassification.edges n | c e = i}.card ≤ a i * ↑(n.choose 2) := by
  sorry

theorem DecayClassification.regular_models :
    DecayClassification.RegularModels := by
  sorry

theorem DecayClassification.eventually_triangle_models :
    ∃ R,
      32 ≤ R ∧ ∀ r ≥ R, Nonempty (DecayClassification.PaletteGraph (r ^ (r / 16)) r 2) := by
  sorry

theorem DecayClassification.PaletteGraph.apart_fits :
    ∀ {n m r s k h A D : ℕ} (G : DecayClassification.PaletteGraph n r k)
      (H : DecayClassification.PaletteGraph m s h),
      G.Fits A D → 1 ≤ A → DecayClassification.PaletteGraph.weight D (r + s) ≤ n → (G.apart H).Fits A D := by
  sorry

theorem DecayClassification.powered_order :
    ∀ (D r : ℕ),
      32 ≤ r → DecayClassification.PaletteGraph.weight (D + 1) (4 * r) ≤ (r ^ (r / 16)) ^ (256 * (D + 1) + 1) := by
  sorry

theorem DecayClassification.remove_scale :
    ∀ (a : ℕ → ℝ),
      DecayClassification.Admissible a →
        ∀ {γ : ℝ}, 1 ≤ γ → (¬DecayClassification.DecayRamsey fun i => γ * a i) → ¬DecayClassification.DecayRamsey a := by
  sorry

theorem DecayClassification.tail_implies_decay_ramsey :
    ∀ (a : ℕ → ℝ),
      DecayClassification.TailTest a → DecayClassification.DecayRamsey a := by
  sorry

theorem DecayClassification.scaled_counterexamples :
    DecayClassification.RegularModels →
      ∀ (a : ℕ → ℝ),
        Antitone a →
          (∀ (i : ℕ), 0 < a i) →
            ¬DecayClassification.TailTest a → ∃ γ, 1 ≤ γ ∧ ¬DecayClassification.DecayRamsey fun i => γ * a i := by
  sorry

theorem ErdosProblems.MulticolourTriangleRamsey.triangleRamseyNumber_log_eventually_bounds :
    ∀ᶠ (k : ℕ) in Filter.atTop,
      1 / 6 * ↑k * Real.log ↑k ≤ Real.log ↑(ErdosProblems.MulticolourTriangleRamsey.triangleRamseyNumber k) ∧
        Real.log ↑(ErdosProblems.MulticolourTriangleRamsey.triangleRamseyNumber k) ≤ 2 * ↑k * Real.log ↑k := by
  sorry

end