module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 2714a54c82ce; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Theory.BellSigns.Gain
--   Theory.BellSigns.Conclusion
--   Theory.BellSigns.Contractive
--   Theory.BellSigns.pairing
--   Theory.BellSigns.align
--   Theory.BellSigns.Qutrit.state
--   Theory.BellSigns.partialB
--   Theory.BellSigns.Erasure.state
--   Theory.BellSigns.Distillable
--   Theory.BellSigns.LocalAt

theorem Theory.BellSigns.manyCopyNonlocality_of_gain :
    ∀ {m n : ℕ} {ρ : UnsolvedTargets.Mat (Fin m × Fin n)},
      UnsolvedTargets.density ρ → Theory.BellSigns.Gain ρ → Theory.BellSigns.Conclusion ρ := by
  sorry

theorem Theory.BellSigns.manyCopyNonlocality_of_score :
    ∀ {m n : ℕ} {ρ : UnsolvedTargets.Mat (Fin m × Fin n)},
      UnsolvedTargets.density ρ →
        ∀ {T : Fin m × Fin m → Fin n × Fin n → ℂ},
          Theory.BellSigns.Contractive T →
            1 < ‖Theory.BellSigns.pairing T (Theory.BellSigns.align ρ)‖ → Theory.BellSigns.Conclusion ρ := by
  sorry

theorem Theory.BellSigns.manyCopyNonlocality_ppt_qutrit :
    ∀ {t : ℝ},
      2 < t →
        have ρ := Theory.BellSigns.Qutrit.state t;
        UnsolvedTargets.density ρ ∧
          Matrix.PosDef ρ ∧ (Theory.BellSigns.partialB ρ).PosDef ∧ ¬Theory.Locc.Separable ρ ∧ Theory.BellSigns.Conclusion ρ := by
  sorry

theorem Theory.BellSigns.delayed_nonlocality :
    ∀ {m n : ℕ} [NeZero n] {R : UnsolvedTargets.Mat (Fin m × Fin n)},
      Matrix.PosDef R →
        Matrix.trace R = 1 →
          (Theory.BellSigns.partialB R).PosDef →
            ∀ {T : Fin m × Fin m → Fin n × Fin n → ℂ},
              Theory.BellSigns.Contractive T →
                1 < ‖Theory.BellSigns.pairing T (Theory.BellSigns.align R)‖ →
                  ∀ (N : ℕ),
                    ∀ᶠ (r : ℝ) in nhdsWithin 0 (Set.Ioi 0),
                      have ρ := Theory.BellSigns.Erasure.state R r;
                      UnsolvedTargets.density ρ ∧
                        Matrix.PosDef ρ ∧
                          (Theory.BellSigns.partialB ρ).PosDef ∧
                            ¬Theory.Locc.Separable ρ ∧
                              ¬Theory.BellSigns.Distillable ρ ∧
                                (∀ k ≤ N, Theory.BellSigns.LocalAt ρ k) ∧ Theory.BellSigns.Conclusion ρ := by
  sorry

theorem Theory.BellSigns.ppt_no_uniform_copy_bound :
    ∀ (N : ℕ),
      ∃ ρ,
        UnsolvedTargets.density ρ ∧
          Matrix.PosDef ρ ∧
            (Theory.BellSigns.partialB ρ).PosDef ∧
              ¬Theory.Locc.Separable ρ ∧
                ¬Theory.BellSigns.Distillable ρ ∧ (∀ k ≤ N, Theory.BellSigns.LocalAt ρ k) ∧ Theory.BellSigns.Conclusion ρ := by
  sorry

theorem Theory.BellSigns.manyCopyNonlocality_iff_full_rank_gain :
    UnsolvedTargets.manyCopyNonlocality ↔
      ∀ (m n : ℕ) (ρ : UnsolvedTargets.Mat (Fin m × Fin n)),
        UnsolvedTargets.density ρ →
          Matrix.PosDef ρ → ¬Theory.Locc.Separable ρ → ¬Theory.BellSigns.Gain ρ → Theory.BellSigns.Conclusion ρ := by
  sorry

end