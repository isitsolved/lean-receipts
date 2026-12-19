module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 038e93ef7aaa; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   ForestMerges.Merges
--   ForestMerges.potential
--   Agreement.A
--   Agreement.dup
--   OrbitLabels.s
--   OMA.S_mo_221066.Graph
--   OMA.S_mo_221066.IsCanonical
--   OMA.S_mo_221066.expectedGap
--   OMA.S_mo_221066.bestOverlap
--   OMA.S_mo_221066.overlap
--   OMA.S_mo_221066.iidLaw

theorem ForestMerges.loss_bound :
    ∀ {k : ℕ},
      1 ≤ k →
        ∀ {s t : Multiset ℕ} {b : ℕ},
          ForestMerges.Merges k s t b → b * k + ForestMerges.potential k t ≤ ForestMerges.potential k s ∧ b * k ≤ s.sum := by
  sorry

theorem Agreement.trimmed_score :
    ∀ {V : Type u_1} [inst : Fintype V] [inst_1 : DecidableEq V] (f g : V → V),
      Function.Injective f →
        Function.Injective g →
          ∀ (w : V → V → ℝ),
            (∀ (i j : V), 0 ≤ w i j ∧ w i j ≤ 1) →
              ∀ (t c : ℝ),
                t ≤ ∑ i, ∑ j, w i j →
                  ∑ i ∈ Agreement.A f g, ∑ j ∈ Agreement.A f g, w i j ≤ c →
                    t - c - ↑(Fintype.card V) ≤ ∑ i, ∑ j, if Agreement.dup f g i j then 0 else w i j := by
  sorry

theorem OrbitLabels.bias_bound :
    ∀ {I : Type u_1} {J : Type u_2} [inst : Fintype I] [inst_1 : DecidableEq I]
      [inst_2 : Fintype J] [Nonempty J] (T : J → Equiv.Perm (I → Bool)) (pick : (I → Bool) → J),
      ∑ i, ((∑ x, OrbitLabels.s ((T (pick x)) x i)) / ↑(Fintype.card (I → Bool))) ^ 2 ≤ 2 * Real.log ↑(Fintype.card J) := by
  sorry

theorem OMA.S_mo_221066.main :
    ∀ (n : ℕ) (label : OMA.S_mo_221066.Graph n → OMA.S_mo_221066.Graph n),
      OMA.S_mo_221066.IsCanonical label →
        (∀ (μ : PMF (OMA.S_mo_221066.Graph n × OMA.S_mo_221066.Graph n)),
            0 ≤ OMA.S_mo_221066.expectedGap label μ ∧
              OMA.S_mo_221066.expectedGap label μ =
                2 *
                  ∑ z,
                    (μ z).toReal *
                      (↑(OMA.S_mo_221066.bestOverlap z.1 z.2) - ↑(OMA.S_mo_221066.overlap (label z.1) (label z.2)))) ∧
          (4 ≤ n →
            ∃ ν ξ,
              OMA.S_mo_221066.expectedGap label (OMA.S_mo_221066.iidLaw ν) = 0 ∧
                0 < OMA.S_mo_221066.expectedGap label (OMA.S_mo_221066.iidLaw ξ)) := by
  sorry

end