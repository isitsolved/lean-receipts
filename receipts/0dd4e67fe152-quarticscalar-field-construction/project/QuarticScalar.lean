import math.ChargedScalarField
import math.SchwingerAxioms
import math.SchwingerFunctions
import math.PlaneMomentum
import math.TimeExcitation

/-!
# A local quartic scalar field with a mass gap in 1+1 dimensions

Each declaration copies the exact type and proof of the imported result.
The names in this module correspond to the numbered statements in the note.
-/

namespace QuarticScalar

theorem field_construction : type_of% @Theory.ChargedScalarField.construction :=
  @Theory.ChargedScalarField.construction

theorem schwinger_construction : type_of% @Theory.SchwingerAxioms.construction :=
  @Theory.SchwingerAxioms.construction

theorem converges : type_of% @Theory.SchwingerFunctions.converges :=
  @Theory.SchwingerFunctions.converges

theorem support : type_of% @Theory.PlaneMomentum.support :=
  @Theory.PlaneMomentum.support

theorem interacting : type_of% @Theory.TimeExcitation.interacting :=
  @Theory.TimeExcitation.interacting

end QuarticScalar

#print axioms QuarticScalar.field_construction
#print axioms QuarticScalar.schwinger_construction
#print axioms QuarticScalar.converges
#print axioms QuarticScalar.support
#print axioms QuarticScalar.interacting
