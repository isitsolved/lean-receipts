import math.Entanglement

/-!
# Equal reduced entropies and the deficit in the Araki–Lieb inequality

Each declaration copies the exact type and proof of the imported result.
The names in this module correspond to the numbered statements in the note.
-/

namespace ReducedEntropies

theorem pure_reduced_entropy : type_of% @Theory.Entanglement.pure_reduced_entropy :=
  @Theory.Entanglement.pure_reduced_entropy

theorem pure_nonzero_spectrum : type_of% @Theory.Entanglement.pure_nonzero_spectrum :=
  @Theory.Entanglement.pure_nonzero_spectrum

theorem triangle_gap : type_of% @Theory.Entanglement.triangle_gap :=
  @Theory.Entanglement.triangle_gap

theorem araki_lieb : type_of% @Theory.Entanglement.araki_lieb :=
  @Theory.Entanglement.araki_lieb

end ReducedEntropies

#print axioms ReducedEntropies.pure_reduced_entropy
#print axioms ReducedEntropies.pure_nonzero_spectrum
#print axioms ReducedEntropies.triangle_gap
#print axioms ReducedEntropies.araki_lieb
