module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 919c2fc6917b; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Theory.RenyiRange.qubits
--   Theory.RenyiRange.window
--   Theory.RenyiRange.Pair
--   Theory.RenyiRange.quantumAffinity
--   Theory.RenyiRange.affinity
--   Theory.RenyiRange.petz
--   Theory.RenyiRange.directed
--   Theory.RenyiRange.feasible
--   Theory.RenyiRange.symmetric
--   Theory.RenyiRange.symD

theorem Theory.RenyiRange.qubits_iff :
    ∀ {α f v : ℝ},
      0 < |2 * α - 1| →
        |2 * α - 1| ≠ 1 → 0 < f → (Theory.RenyiRange.qubits α f v ↔ Theory.RenyiRange.window |2 * α - 1| f v) := by
  sorry

theorem Theory.RenyiRange.spectral_pair :
    ∀ {ι : Type u_1} [inst : Fintype ι] [inst_1 : DecidableEq ι] {ρ σ : Matrix ι ι ℂ},
      ρ.PosDef →
        σ.PosDef →
          ρ.trace = 1 →
            σ.trace = 1 →
              ∃ W P Q,
                Theory.RenyiRange.Pair W P Q ∧
                  Theory.RenyiRange.quantumAffinity ρ σ = Theory.RenyiRange.affinity W P Q ∧
                    (∀ (α : ℝ), Theory.RenyiRange.petz ρ σ α = Theory.RenyiRange.directed W P Q α) ∧
                      ∀ (α : ℝ), Theory.RenyiRange.petz σ ρ α = Theory.RenyiRange.directed W Q P α := by
  sorry

theorem Theory.RenyiRange.exact_range :
    ∀ {f v α : ℝ},
      0 < |2 * α - 1| →
        |2 * α - 1| ≠ 1 → 0 < f → (Theory.RenyiRange.feasible α f v ↔ Theory.RenyiRange.window |2 * α - 1| f v) := by
  sorry

theorem Theory.RenyiRange.quantum_window :
    ∀ {ι : Type u_1} [inst : Fintype ι] [inst_1 : DecidableEq ι] {ρ σ : Matrix ι ι ℂ}
      {α : ℝ},
      ρ.PosDef →
        σ.PosDef →
          ρ.trace = 1 →
            σ.trace = 1 →
              0 < |2 * α - 1| →
                |2 * α - 1| ≠ 1 →
                  0 < Theory.RenyiRange.quantumAffinity ρ σ ∧
                    Theory.RenyiRange.window |2 * α - 1| (Theory.RenyiRange.quantumAffinity ρ σ)
                      (Theory.RenyiRange.symmetric ρ σ α) := by
  sorry

theorem Theory.RenyiRange.quantum_log :
    ∀ {ι : Type u_1} [inst : Fintype ι] [inst_1 : DecidableEq ι] {ρ σ : Matrix ι ι ℂ},
      ρ.PosDef →
        σ.PosDef →
          ρ.trace = 1 →
            σ.trace = 1 → ∀ (α : ℝ), Theory.RenyiRange.symD ρ σ α = Real.log (Theory.RenyiRange.symmetric ρ σ α) / (α - 1) := by
  sorry

end