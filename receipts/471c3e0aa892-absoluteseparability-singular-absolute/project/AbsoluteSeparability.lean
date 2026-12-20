import E19.BoundaryOrbit
import E19.Normalized

/-!
# Absolute separability for singular spectra and a sharp two-qutrit threshold

Each declaration copies the exact type and proof of the imported result.
The names in this module correspond to the numbered statements in the note.
-/

namespace AbsoluteSeparability

theorem singular_absolute : type_of% @E19.Minimum.singular_absolute :=
  @E19.Minimum.singular_absolute

theorem rank_two_endpoint : type_of% @E19.rank_two_endpoint :=
  @E19.rank_two_endpoint

end AbsoluteSeparability

#print axioms AbsoluteSeparability.singular_absolute
#print axioms AbsoluteSeparability.rank_two_endpoint
