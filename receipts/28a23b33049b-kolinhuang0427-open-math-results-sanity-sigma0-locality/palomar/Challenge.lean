module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 28a23b33049b; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   OpenMath.Kuske2008SigmaNGaifman.SphereIso
--   OpenMath.Kuske2008SigmaNGaifman.GraphFO
--   OpenMath.Kuske2008SigmaNGaifman.quantifierDepth
--   OpenMath.Kuske2008SigmaNGaifman.freeVars
--   OpenMath.Kuske2008SigmaNGaifman.eval
--   OpenMath.Kuske2008SigmaNGaifman.A_graph
--   OpenMath.Kuske2008SigmaNGaifman.a1
--   OpenMath.Kuske2008SigmaNGaifman.phi
--   OpenMath.Kuske2008SigmaNGaifman.b1
--   AlgorithmicMethodSmallFieldPrgR1.ConjectureStatementGaloisField
--   AlgorithmicMethodSmallFieldPrgR1.ConjectureStatement
--   OpenMath.Salamon2009SeriesParallelSlowdown.IsExtension
--   OpenMath.Salamon2009SeriesParallelSlowdown.Z_net
--   OpenMath.Salamon2009SeriesParallelSlowdown.IsSP
--   OpenMath.Salamon2009SeriesParallelSlowdown.makespan
--   OpenMath.Salamon2009SeriesParallelSlowdown.Z_workload
--   OpenMath.Salamon2009SeriesParallelSlowdown.H0_net

theorem OpenMath.Kuske2008SigmaNGaifman.sanity_sigma0_locality_holds :
    ∀ {V : Type} (G : SimpleGraph V) (D : ℕ) (a b : V),
      OpenMath.Kuske2008SigmaNGaifman.SphereIso G D a b →
        ∀ (φ : OpenMath.Kuske2008SigmaNGaifman.GraphFO),
          OpenMath.Kuske2008SigmaNGaifman.quantifierDepth φ = 0 →
            (∀ v ∈ OpenMath.Kuske2008SigmaNGaifman.freeVars φ, v = 0) →
              (OpenMath.Kuske2008SigmaNGaifman.eval G (fun x => a) φ ↔
                OpenMath.Kuske2008SigmaNGaifman.eval G (fun x => b) φ) := by
  sorry

theorem OpenMath.Kuske2008SigmaNGaifman.sanity_small_La_regime :
    OpenMath.Kuske2008SigmaNGaifman.eval
        (OpenMath.Kuske2008SigmaNGaifman.A_graph 2 7) (fun x => OpenMath.Kuske2008SigmaNGaifman.a1 2 7)
        (OpenMath.Kuske2008SigmaNGaifman.phi 3 2 1) ∧
      ¬OpenMath.Kuske2008SigmaNGaifman.eval (OpenMath.Kuske2008SigmaNGaifman.A_graph 2 7)
          (fun x => OpenMath.Kuske2008SigmaNGaifman.b1 2 7 ⋯) (OpenMath.Kuske2008SigmaNGaifman.phi 3 2 1) := by
  sorry

theorem AlgorithmicMethodSmallFieldPrgR1.not_conjecture_galoisField :
    ¬AlgorithmicMethodSmallFieldPrgR1.ConjectureStatementGaloisField := by
  sorry

theorem AlgorithmicMethodSmallFieldPrgR1.not_conjecture_algorithmic_method_small_field_prg_r1 :
    ¬AlgorithmicMethodSmallFieldPrgR1.ConjectureStatement := by
  sorry

theorem OpenMath.Salamon2009SeriesParallelSlowdown.sanity_Z2_satisfies_four_thirds :
    ∃ H,
      OpenMath.Salamon2009SeriesParallelSlowdown.IsExtension (OpenMath.Salamon2009SeriesParallelSlowdown.Z_net 2) H ∧
        OpenMath.Salamon2009SeriesParallelSlowdown.IsSP H ∧
          ((OpenMath.Salamon2009SeriesParallelSlowdown.makespan H fun v =>
                ↑(OpenMath.Salamon2009SeriesParallelSlowdown.Z_workload 2 v)) /
              OpenMath.Salamon2009SeriesParallelSlowdown.makespan (OpenMath.Salamon2009SeriesParallelSlowdown.Z_net 2)
                fun v => ↑(OpenMath.Salamon2009SeriesParallelSlowdown.Z_workload 2 v)) =
            4 / 3 := by
  sorry

theorem OpenMath.Salamon2009SeriesParallelSlowdown.sanity_Z_makespan_lt_sp_lower_bound :
    ∀ (m : ℕ),
      2 ≤ m →
        OpenMath.Salamon2009SeriesParallelSlowdown.makespan (OpenMath.Salamon2009SeriesParallelSlowdown.Z_net m)
            (OpenMath.Salamon2009SeriesParallelSlowdown.Z_workload m) <
          OpenMath.Salamon2009SeriesParallelSlowdown.makespan (OpenMath.Salamon2009SeriesParallelSlowdown.H0_net m)
            (OpenMath.Salamon2009SeriesParallelSlowdown.Z_workload m) := by
  sorry

end