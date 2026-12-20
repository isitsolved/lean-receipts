import B26.Fourteen
import B26.Eight
import B26.SlaterWitness

/-!
# Sharp bounds for fermionic reduced density matrices through fourteen orbitals

Each declaration copies the exact type and proof of the imported result.
The names in this module correspond to the numbered statements in the note.
-/

namespace FermionBounds

theorem sharp_through_fourteen : type_of% @B26.Color.sharp_through_fourteen :=
  @B26.Color.sharp_through_fourteen

theorem all_eight : type_of% @B26.Fock.all_eight :=
  @B26.Fock.all_eight

theorem sharp_eight : type_of% @B26.Fock.sharp_eight :=
  @B26.Fock.sharp_eight

theorem sharp_two_holes : type_of% @B26.Fock.sharp_two_holes :=
  @B26.Fock.sharp_two_holes

end FermionBounds

#print axioms FermionBounds.sharp_through_fourteen
#print axioms FermionBounds.all_eight
#print axioms FermionBounds.sharp_eight
#print axioms FermionBounds.sharp_two_holes
