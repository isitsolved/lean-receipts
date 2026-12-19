module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt a3e31fa5a4c3; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem PolynomialFock.fock_commutator :
    ∀ {M : Type u_1} [inst : DecidableEq M] (i j : M),
      Theory.QuantumField.fockLower i * Theory.QuantumField.fockRaise j -
          Theory.QuantumField.fockRaise j * Theory.QuantumField.fockLower i =
        if i = j then 1 else 0 := by
  sorry

theorem PolynomialFock.fockRaise_comm :
    ∀ {M : Type u_1} (i j : M),
      Theory.QuantumField.fockRaise i * Theory.QuantumField.fockRaise j =
        Theory.QuantumField.fockRaise j * Theory.QuantumField.fockRaise i := by
  sorry

theorem PolynomialFock.fockLower_comm :
    ∀ {M : Type u_1} (i j : M),
      Theory.QuantumField.fockLower i * Theory.QuantumField.fockLower j =
        Theory.QuantumField.fockLower j * Theory.QuantumField.fockLower i := by
  sorry

theorem PolynomialFock.fock_quanta_ne_zero :
    ∀ {M : Type u_1} (ks : List M),
      Theory.QuantumField.quanta Theory.QuantumField.fockRaise 1 ks ≠ 0 := by
  sorry

end