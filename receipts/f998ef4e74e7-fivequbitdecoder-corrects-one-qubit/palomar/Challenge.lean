module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt f998ef4e74e7; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem FiveQubitDecoder.corrects_one_qubit :
    ∃ R,
      Theory.QuantumChannels.IsChannel R ∧
        ∀ (i : Theory.QuantumCode.Five.Site) (ι : Type) [inst : Fintype ι] (K : ι → Theory.QuantumCode.Five.Gate),
          ∑ j, Matrix.conjTranspose (K j) * K j = 1 →
            ∀ (ρ : Theory.QuantumCode.Five.Gate),
              R
                  (Theory.QuantumChannels.evolve (fun j => Theory.QuantumCode.Five.site i (K j))
                    (Theory.QuantumCode.Five.encode * ρ * Theory.QuantumCode.Five.encode.conjTranspose)) =
                ρ := by
  sorry

theorem FiveQubitDecoder.isometry :
    Theory.QuantumCode.Five.encode.conjTranspose * Theory.QuantumCode.Five.encode = 1 := by
  sorry

theorem FiveQubitDecoder.criterion :
    Theory.QuantumCode.ScalarBlocks Theory.QuantumCode.Five.pauli := by
  sorry

theorem FiveQubitDecoder.exact_iff :
    ∀ {n : Type u_1} {k : Type u_2} {ι : Type u_3} [inst : Fintype n] [inst_1 : Fintype k]
      [Fintype ι] [DecidableEq n] [inst_4 : DecidableEq k] [Nonempty k] (A : ι → Matrix n k ℂ),
      Theory.QuantumCode.Correctable A ↔ Theory.QuantumCode.ScalarBlocks A := by
  sorry

end