import math.WernerVisibility
import math.WernerProjectors
import math.MomentVisibility

/-!
# Rational enclosures and a convergent series for projective Werner visibility

Each declaration copies the exact type and proof of the imported result.
The names in this module correspond to the numbered statements in the note.
-/

namespace WernerEnclosures

theorem certified : type_of% @Theory.WernerLocality.certified :=
  @Theory.WernerLocality.certified

theorem visibility : type_of% @Theory.WernerLocality.visibility :=
  @Theory.WernerLocality.visibility

theorem exact_series : type_of% @Theory.MomentVisibility.exact_series :=
  @Theory.MomentVisibility.exact_series

theorem truncation : type_of% @Theory.MomentVisibility.truncation :=
  @Theory.MomentVisibility.truncation

theorem endpoint : type_of% @Theory.MomentVisibility.endpoint :=
  @Theory.MomentVisibility.endpoint

theorem povm_upper : type_of% @Theory.MomentVisibility.povm_upper :=
  @Theory.MomentVisibility.povm_upper

end WernerEnclosures

#print axioms WernerEnclosures.certified
#print axioms WernerEnclosures.visibility
#print axioms WernerEnclosures.exact_series
#print axioms WernerEnclosures.truncation
#print axioms WernerEnclosures.endpoint
#print axioms WernerEnclosures.povm_upper
