import math.PhotonLocality
import math.PhotonEquations

/-!
# Covariance and locality of the free Maxwell field

Each declaration copies the exact type and proof of the imported result.
The names in this module correspond to the numbered statements in the note.
-/

namespace MaxwellField

theorem free_maxwell : type_of% @Theory.MaxwellReadings.free_maxwell :=
  @Theory.MaxwellReadings.free_maxwell

theorem free_vacuum : type_of% @Theory.MaxwellReadings.free_vacuum :=
  @Theory.MaxwellReadings.free_vacuum

theorem spacelike_commutation : type_of% @Theory.MaxwellReadings.spacelike_commutation :=
  @Theory.MaxwellReadings.spacelike_commutation

theorem hilbert_commutation : type_of% @Theory.MaxwellReadings.hilbert_commutation :=
  @Theory.MaxwellReadings.hilbert_commutation

end MaxwellField

#print axioms MaxwellField.free_maxwell
#print axioms MaxwellField.free_vacuum
#print axioms MaxwellField.spacelike_commutation
#print axioms MaxwellField.hilbert_commutation
