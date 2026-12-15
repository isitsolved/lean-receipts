module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt bdf6a572f694; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   CausalHellyDeSitter.DeSitterPhases.threshold
--   CausalHellyDeSitter.DeSitterPhases.dSHelly
--   CausalHellyDeSitter.Kasner.Iinf
--   CausalHellyDeSitter.Kasner.Ifour
--   CausalHellyDeSitter.Kasner.WindowHelly
--   CausalHellyDeSitter.Kasner.nK
--   CausalHellyDeSitter.Kasner.faK
--   CausalHellyDeSitter.Kasner.fbK
--   CausalHellyDeSitter.Kasner.Lam
--   CausalHellyDeSitter.Kasner.WindowHellyC

theorem CausalHellyDeSitter.DeSitterPhases.dSHelly_eq_five :
    ∀ {ℓ : ℝ},
      0 < ℓ →
        ∀ {T : ℝ},
          0 ≤ T → T < CausalHellyDeSitter.DeSitterPhases.threshold ℓ → CausalHellyDeSitter.DeSitterPhases.dSHelly ℓ T = 5 := by
  sorry

theorem CausalHellyDeSitter.DeSitterPhases.dSHelly_eq_four :
    ∀ {ℓ : ℝ},
      0 < ℓ →
        ∀ {T : ℝ}, CausalHellyDeSitter.DeSitterPhases.threshold ℓ ≤ T → CausalHellyDeSitter.DeSitterPhases.dSHelly ℓ T = 4 := by
  sorry

theorem CausalHellyDeSitter.InfinitePhases.dSHelly_eq_top :
    ∀ {ℓ : ℝ},
      0 < ℓ → ∀ {T : ℝ}, T < 0 → CausalHellyDeSitter.DeSitterPhases.dSHelly ℓ T = ⊤ := by
  sorry

theorem CausalHellyDeSitter.Kasner.kasner_switching :
    ∀ {j : ℕ},
      3 ≤ j →
        (CausalHellyDeSitter.Kasner.Iinf j).Nonempty ∧
          (CausalHellyDeSitter.Kasner.Ifour j).Nonempty ∧
            (∀ s ∈ CausalHellyDeSitter.Kasner.Iinf j, ∀ s' ∈ CausalHellyDeSitter.Kasner.Ifour j, s < s') ∧
              (∀ s ∈ CausalHellyDeSitter.Kasner.Ifour j, ∀ s' ∈ CausalHellyDeSitter.Kasner.Iinf (j + 1), s < s') ∧
                (∀ s ∈ CausalHellyDeSitter.Kasner.Iinf j,
                    ∀ (k : ℕ),
                      ¬CausalHellyDeSitter.Kasner.WindowHelly CausalHellyDeSitter.Kasner.nK CausalHellyDeSitter.Kasner.faK
                          CausalHellyDeSitter.Kasner.fbK CausalHellyDeSitter.Kasner.Lam (s ^ 3) 1 k) ∧
                  ∀ s ∈ CausalHellyDeSitter.Kasner.Ifour j,
                    CausalHellyDeSitter.Kasner.WindowHelly CausalHellyDeSitter.Kasner.nK CausalHellyDeSitter.Kasner.faK
                        CausalHellyDeSitter.Kasner.fbK CausalHellyDeSitter.Kasner.Lam (s ^ 3) 1 4 ∧
                      ¬CausalHellyDeSitter.Kasner.WindowHelly CausalHellyDeSitter.Kasner.nK CausalHellyDeSitter.Kasner.faK
                          CausalHellyDeSitter.Kasner.fbK CausalHellyDeSitter.Kasner.Lam (s ^ 3) 1 3 := by
  sorry

theorem CausalHellyDeSitter.Kasner.kasner_ae_eventually_four_curves_time :
    ∀ᵐ (n :
      ↑(Metric.sphere 0 1)) ∂MeasureTheory.volume.toSphere,
      ∃ T,
        ∀ t ≥ T,
          CausalHellyDeSitter.Kasner.WindowHellyC CausalHellyDeSitter.Kasner.Lam t 1 4 ∧
            ¬CausalHellyDeSitter.Kasner.WindowHellyC CausalHellyDeSitter.Kasner.Lam t 1 3 := by
  sorry

end