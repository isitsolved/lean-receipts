module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 411b4502c3a0; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem PowerTransitiveOperators.l2_separable :
    TopologicalSpace.SeparableSpace ↥(lp (fun x => ℂ) 2) := by
  sorry

theorem PowerTransitiveOperators.l2_not_finiteDimensional :
    ¬FiniteDimensional ℂ ↥(lp (fun x => ℂ) 2) := by
  sorry

theorem PowerTransitiveOperators.exists_rank_one_operator_l2 :
    ∃ F, Module.finrank ℂ ↥(↑F).range = 1 := by
  sorry

theorem PowerTransitiveOperators.halmos_all_powers_isp_with_arbitrary_decay_l2 :
    ∀ (φ : ℕ → ℝ),
      (∀ (k : ℕ), 0 < φ k) →
        ∃ T,
          ‖T‖ ≤ 1 ∧
            (∀ (k : ℕ), 1 ≤ k → ‖T ^ k‖ ≤ φ k ^ k) ∧
              ∀ (m : ℕ),
                1 ≤ m → ∀ (M : Submodule ℂ ↥(lp (fun x => ℂ) 2)), IsClosed ↑M → (∀ x ∈ M, (T ^ m) x ∈ M) → M = ⊥ ∨ M = ⊤ := by
  sorry

theorem PowerTransitiveOperators.all_powers_tcaciuc_counterexample_l2 :
    ∃ T,
      ‖T‖ ≤ 1 ∧
        (∀ (k : ℕ), 1 ≤ k → ‖T ^ k‖ ≤ ((↑k + 1) ^ 2)⁻¹ ^ k) ∧
          ∀ (m : ℕ),
            1 ≤ m →
              (∀ (M : Submodule ℂ ↥(lp (fun x => ℂ) 2)), IsClosed ↑M → (∀ x ∈ M, (T ^ m) x ∈ M) → M = ⊥ ∨ M = ⊤) ∧
                (∀ (C : ℝ), 0 < C → ∃ M, 0 < M ∧ ∀ (n : ℕ), ‖(T ^ m) ^ n‖ ≤ M * (C ^ n / ↑n.factorial)) ∧
                  Filter.Tendsto (fun k => ↑k * ‖(T ^ m) ^ k‖ ^ (1 / ↑k)) Filter.atTop (nhds 0) ∧
                    spectrum ℂ (T ^ m) = {0} ∧
                      spectralRadius ℂ (T ^ m) = 0 ∧
                        ∀ (F : ↥(lp (fun x => ℂ) 2) →L[ℂ] ↥(lp (fun x => ℂ) 2)),
                          Module.finrank ℂ ↥(↑F).range = 1 →
                            (∀ (α : ℂ),
                                α ≠ 0 →
                                  {μ | μ ≠ 0 ∧ ∃ v, v ≠ 0 ∧ (T ^ m + α • F) v = μ • v}.Infinite ∧
                                    (spectrum ℂ (T ^ m + α • F) \ {0}).Infinite ∧ 0 < spectralRadius ℂ (T ^ m + α • F)) ∧
                              {α | spectralRadius ℂ (T ^ m + α • F) ≤ spectralRadius ℂ (T ^ m)} = {0} := by
  sorry

theorem PowerTransitiveOperators.exists_separable_hilbert_all_powers_tcaciuc :
    ∃ H x x_1,
      ∃ (_ : CompleteSpace H),
        TopologicalSpace.SeparableSpace H ∧
          ¬FiniteDimensional ℂ H ∧
            ∃ T,
              ‖T‖ ≤ 1 ∧
                ∀ (m : ℕ),
                  1 ≤ m →
                    (∀ (M : Submodule ℂ H), IsClosed ↑M → (∀ x_3 ∈ M, (T ^ m) x_3 ∈ M) → M = ⊥ ∨ M = ⊤) ∧
                      spectrum ℂ (T ^ m) = {0} ∧
                        spectralRadius ℂ (T ^ m) = 0 ∧
                          ∀ (F : H →L[ℂ] H),
                            Module.finrank ℂ ↥(↑F).range = 1 →
                              ∀ (α : ℂ),
                                α ≠ 0 →
                                  {μ | μ ≠ 0 ∧ ∃ v, v ≠ 0 ∧ (T ^ m + α • F) v = μ • v}.Infinite ∧
                                    0 < spectralRadius ℂ (T ^ m + α • F) := by
  sorry

theorem PowerTransitiveOperators.not_tcaciuc_question_one_l2 :
    ¬∀ (Q : ↥(lp (fun x => ℂ) 2) →L[ℂ] ↥(lp (fun x => ℂ) 2)),
        spectrum ℂ Q = {0} →
          ∃ F, Module.finrank ℂ ↥(↑F).range = 1 ∧ (spectrum ℂ (Q + F) = {0} ∨ spectralRadius ℂ (Q + F) = 0) := by
  sorry

end