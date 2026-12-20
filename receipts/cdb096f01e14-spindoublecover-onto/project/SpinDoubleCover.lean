import math.SpinPoincare

/-!
# The spin double cover of the proper orthochronous Poincaré group

Each declaration copies the exact type and proof of the imported result.
The names in this module correspond to the numbered statements in the note.
-/

namespace SpinDoubleCover

theorem covering : type_of% @Theory.SpinPoincare.covering :=
  @Theory.SpinPoincare.covering

theorem two_lifts : type_of% @Theory.SpinPoincare.two_lifts :=
  @Theory.SpinPoincare.two_lifts

theorem onto : type_of% @Theory.SpinPoincare.onto :=
  @Theory.SpinPoincare.onto

end SpinDoubleCover

#print axioms SpinDoubleCover.covering
#print axioms SpinDoubleCover.two_lifts
#print axioms SpinDoubleCover.onto
