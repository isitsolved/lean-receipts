import math.GisinTheorem

/-!
# One-copy Bell violation for every finite-dimensional entangled pure state

Each declaration copies the exact type and proof of the imported result.
The names in this module correspond to the numbered statements in the note.
-/

namespace PureStateBell

theorem manyCopyNonlocality_pure : type_of% @Theory.GisinTheorem.manyCopyNonlocality_pure :=
  @Theory.GisinTheorem.manyCopyNonlocality_pure

theorem gisin : type_of% @Theory.GisinTheorem.gisin :=
  @Theory.GisinTheorem.gisin

theorem manyCopyNonlocality_of_mixed : type_of% @Theory.GisinTheorem.manyCopyNonlocality_of_mixed :=
  @Theory.GisinTheorem.manyCopyNonlocality_of_mixed

end PureStateBell

#print axioms PureStateBell.manyCopyNonlocality_pure
#print axioms PureStateBell.gisin
#print axioms PureStateBell.manyCopyNonlocality_of_mixed
