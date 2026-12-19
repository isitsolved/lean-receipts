import math.StrongSubadditivity

/-!
# A variational proof of strong subadditivity for positive semidefinite matrices

Each declaration copies the exact type and proof of the imported result.
The names in this module correspond to the numbered statements in the note.
-/

namespace EntropyInequality

theorem strong_subadditivity : type_of% @Theory.StrongSubadditivity.strong_subadditivity :=
  @Theory.StrongSubadditivity.strong_subadditivity

theorem conditional_entropy_variational : type_of% @Theory.StrongSubadditivity.conditional_entropy_variational :=
  @Theory.StrongSubadditivity.conditional_entropy_variational

end EntropyInequality

#print axioms EntropyInequality.strong_subadditivity
#print axioms EntropyInequality.conditional_entropy_variational
