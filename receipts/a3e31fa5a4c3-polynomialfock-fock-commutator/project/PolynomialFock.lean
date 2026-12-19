import math.QuantumField

/-!
# Canonical commutators on polynomial Fock space

Each declaration copies the exact type and proof of the imported result.
The names in this module correspond to the numbered statements in the note.
-/

namespace PolynomialFock

theorem fock_commutator : type_of% @Theory.QuantumField.fock_commutator :=
  @Theory.QuantumField.fock_commutator

theorem fockRaise_comm : type_of% @Theory.QuantumField.fockRaise_comm :=
  @Theory.QuantumField.fockRaise_comm

theorem fockLower_comm : type_of% @Theory.QuantumField.fockLower_comm :=
  @Theory.QuantumField.fockLower_comm

theorem fock_quanta_ne_zero : type_of% @Theory.QuantumField.fock_quanta_ne_zero :=
  @Theory.QuantumField.fock_quanta_ne_zero

end PolynomialFock

#print axioms PolynomialFock.fock_commutator
#print axioms PolynomialFock.fockRaise_comm
#print axioms PolynomialFock.fockLower_comm
#print axioms PolynomialFock.fock_quanta_ne_zero
