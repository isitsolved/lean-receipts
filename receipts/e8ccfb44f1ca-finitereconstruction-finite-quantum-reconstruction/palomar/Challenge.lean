module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt e8ccfb44f1ca; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem FiniteReconstruction.finite_quantum_reconstruction :
    ∀ {F : ℕ → Theory.StateCount.System}
      {O : Theory.QuantumTheory.Family F} {d : Theory.FiniteData F} {n : ℕ} {p : Fin n → ↑(O 2).effects}
      (D : Theory.FiniteData.Normalized O d p),
      Theory.Axioms.ClosedControls.devices (O 4) →
        Theory.FiniteRecords.LargeBefore O →
          (∀ (k : ℕ) (hk : 1 ≤ k),
              ∀ e ∈ (O k).effects,
                ∀ f ∈ (O 2).effects,
                  Theory.Axioms.A3 (O (k * 2))
                    (Theory.JointOutcomes.table (Theory.FiniteData.labs O d ⋯ ⋯ ⋯ ⋯ ⋯) hk ⋯ e f)) →
            Theory.Axioms.ClosedControls.devices (O 2) →
              Theory.FiniteData.BitTransport O →
                Theory.FiniteData.PairTransport O d →
                  Theory.Axioms.BitCompleteness (O 2) →
                    Theory.Axioms.IdleSlots (Theory.Laboratory.tables (Theory.FiniteData.labs O d ⋯ ⋯ ⋯ ⋯ ⋯)) O →
                      Theory.TestExtension.Embeddings O →
                        Theory.Axioms.A19.finite O →
                          (F 2).count = 4 ∧ ∀ (N : ℕ), 1 ≤ N → Theory.QuantumTheory.Reconstructed O N := by
  sorry

end