import math.EntropyObstruction

/-!
# Submodularity and weak monotonicity do not imply the Zhang–Yeung inequality

Each declaration copies the exact type and proof of the imported result.
The names in this module correspond to the numbered statements in the note.
-/

namespace EntropyObstruction

theorem obstruction : type_of% @Theory.ZhangYeung.obstruction :=
  @Theory.ZhangYeung.obstruction

theorem sharp : type_of% @Theory.ZhangYeung.sharp :=
  @Theory.ZhangYeung.sharp

end EntropyObstruction

#print axioms EntropyObstruction.obstruction
#print axioms EntropyObstruction.sharp
