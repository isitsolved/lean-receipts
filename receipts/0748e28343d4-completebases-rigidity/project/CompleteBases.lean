import N3.Finite
import N3.Gauge
import N3.Algebraic

/-!
# Rigidity, algebraicity and finiteness of complete mutually unbiased bases

Each declaration copies the exact type and proof of the imported result.
The names in this module correspond to the numbered statements in the note.
-/

namespace CompleteBases

theorem finite_solutions : type_of% @N3.finite_solutions :=
  @N3.finite_solutions

theorem rigidity : type_of% @N3.IsMUB.rigidity :=
  @N3.IsMUB.rigidity

theorem algebraic : type_of% @N3.Normal.algebraic :=
  @N3.Normal.algebraic

end CompleteBases

#print axioms CompleteBases.finite_solutions
#print axioms CompleteBases.rigidity
#print axioms CompleteBases.algebraic
