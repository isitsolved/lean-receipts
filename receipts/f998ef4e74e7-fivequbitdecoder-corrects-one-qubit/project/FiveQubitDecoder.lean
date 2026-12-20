import math.FiveGraph
import math.CodeRecovery

/-!
# One decoder for arbitrary single-site noise on the five-qubit code

Each declaration copies the exact type and proof of the imported result.
The names in this module correspond to the numbered statements in the note.
-/

namespace FiveQubitDecoder

theorem corrects_one_qubit : type_of% @Theory.QuantumCode.Five.corrects_one_qubit :=
  @Theory.QuantumCode.Five.corrects_one_qubit

theorem isometry : type_of% @Theory.QuantumCode.Five.isometry :=
  @Theory.QuantumCode.Five.isometry

theorem criterion : type_of% @Theory.QuantumCode.Five.criterion :=
  @Theory.QuantumCode.Five.criterion

theorem exact_iff : type_of% @Theory.QuantumCode.exact_iff :=
  @Theory.QuantumCode.exact_iff

end FiveQubitDecoder

#print axioms FiveQubitDecoder.corrects_one_qubit
#print axioms FiveQubitDecoder.isometry
#print axioms FiveQubitDecoder.criterion
#print axioms FiveQubitDecoder.exact_iff
