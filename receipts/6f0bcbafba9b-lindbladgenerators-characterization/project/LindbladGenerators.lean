import math.LindbladFlow

/-!
# Lindblad generators of finite-dimensional quantum channel semigroups

Each declaration copies the exact type and proof of the imported result.
The names in this module correspond to the numbered statements in the note.
-/

namespace LindbladGenerators

theorem characterization : type_of% @Theory.Lindblad.characterization :=
  @Theory.Lindblad.characterization

theorem generator : type_of% @Theory.Lindblad.generator :=
  @Theory.Lindblad.generator

theorem exponential : type_of% @Theory.Lindblad.exponential :=
  @Theory.Lindblad.exponential

end LindbladGenerators

#print axioms LindbladGenerators.characterization
#print axioms LindbladGenerators.generator
#print axioms LindbladGenerators.exponential
