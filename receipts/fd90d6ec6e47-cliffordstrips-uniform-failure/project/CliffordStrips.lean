import A43.Clifford.Main

/-!
# A four-copy obstruction to the joint Scrooge conjecture for Clifford strips

Each declaration copies the exact type and proof of the imported result.
The names in this module correspond to the numbered statements in the note.
-/

namespace CliffordStrips

theorem refutation : type_of% @A43.Strip.refutation :=
  @A43.Strip.refutation

theorem refutation_every_depth : type_of% @A43.Strip.refutation_every_depth :=
  @A43.Strip.refutation_every_depth

theorem uniform_failure : type_of% @A43.Strip.uniform_failure :=
  @A43.Strip.uniform_failure

end CliffordStrips

#print axioms CliffordStrips.refutation
#print axioms CliffordStrips.refutation_every_depth
#print axioms CliffordStrips.uniform_failure
