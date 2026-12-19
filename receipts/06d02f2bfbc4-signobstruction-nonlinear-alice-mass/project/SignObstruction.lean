import N18.Restriction.Result

/-!
# A sign-rule obstruction for exact one-bit simulations of qubit pairs

Each declaration copies the exact type and proof of the imported result.
The names in this module correspond to the numbered statements in the note.
-/

namespace SignObstruction

theorem nonlinear_alice_mass : type_of% @N18.nonlinear_alice_mass :=
  @N18.nonlinear_alice_mass

theorem no_alice_sign : type_of% @N18.no_alice_sign :=
  @N18.no_alice_sign

end SignObstruction

#print axioms SignObstruction.nonlinear_alice_mass
#print axioms SignObstruction.no_alice_sign
