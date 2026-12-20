module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 0dd4e67fe152; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem QuarticScalar.field_construction :
    ∃ ε,
      0 < ε ∧
        ∀ t ∈ Set.Ioc 0 ε,
          ∃ (h : Theory.SmearFourth.Weak t) (hs : 2 * t ≤ Theory.UniformClustering.radius),
            Theory.SchwingerAxioms.Euclidean h (Theory.SchwingerFunctions.distribution h hs) ∧
              Theory.SchwingerReconstruction.Dynamics h hs ∧
                Theory.SchwingerLocal.Probes h ∧
                  let B := Theory.ScalarTransfer.build h;
                  ∃ N U,
                    Theory.ScalarAxioms.Field (Theory.WightmanDomain.Ω N) (Theory.TimeExcitation.φ B N) U.U ∧
                      Theory.ScalarAxioms.Clustering (Theory.WightmanDomain.Ω N) U.U ∧
                        Theory.ChargedScalarField.Continuation B N ∧ Theory.ChargedScalarField.Equivalent h hs N U := by
  sorry

theorem QuarticScalar.converges :
    ∀ {k : ℕ} {t : ℝ},
      Theory.SmearFourth.Weak t →
        2 * t ≤ Theory.UniformClustering.radius →
          ∀ (F : Theory.SchwingerGrowth.Joint k),
            Filter.Tendsto (fun n => Theory.SchwingerGrowth.sample t n ⇑F) Filter.atTop
              (nhds (Theory.SchwingerFunctions.value t ⇑F)) := by
  sorry

theorem QuarticScalar.schwinger_construction :
    ∃ ε,
      0 < ε ∧
        ∀ t ∈ Set.Ioc 0 ε,
          ∃ (ht : Theory.SmearFourth.Weak t) (hs : 2 * t ≤ Theory.UniformClustering.radius),
            Theory.SchwingerAxioms.Euclidean ht (Theory.SchwingerFunctions.distribution ht hs) ∧
              Theory.SchwingerAxioms.Massive t ht ∧
                (Theory.BulkState.state ht) ((Theory.BulkDistribution.Φ ht) Theory.BulkDistribution.probe ^ 4) -
                      3 *
                        (Theory.BulkState.state ht) ((Theory.BulkDistribution.Φ ht) Theory.BulkDistribution.probe ^ 2) ^ 2 <
                    0 ∧
                  (∀ (f : Fin 4 → Theory.BulkDistribution.Test) (F : Theory.SchwingerGrowth.Joint 4),
                      (∀ (x : Theory.SchwingerGrowth.Points 4), F x = ∏ i, (f i) (x i)) →
                        (Theory.SchwingerDefect.cumulant ht hs) F = Theory.SchwingerDefect.connected ht f) ∧
                    ∃ F,
                      HasCompactSupport ⇑F ∧
                        (∀ x ∈ tsupport ⇑F, Function.Injective fun i => (x i).1) ∧
                          (Theory.SchwingerDefect.cumulant ht hs) F < 0 := by
  sorry

theorem QuarticScalar.support :
    ∀ {t : ℝ} {ht : Theory.SmearFourth.Weak t} (A : Theory.ScalarTransfer.Model ht)
      (M : Theory.TimeRealization.Space A) (D : Theory.WightmanDomain.Motion M Theory.PlanePoincare) (x : M.F),
      (Theory.PlaneMomentum.law A M D x).support ⊆ Theory.PlaneMass.shell := by
  sorry

theorem QuarticScalar.interacting :
    ∀ {t : ℝ} {ht : Theory.SmearFourth.Weak t} (A : Theory.ScalarTransfer.Model ht)
      (M : Theory.TimeRealization.Space A),
      2 * t ≤ Theory.UniformClustering.radius →
        Theory.ScalarAxioms.Interacting (Theory.WightmanDomain.Ω M) (Theory.TimeExcitation.φ A M) := by
  sorry

end