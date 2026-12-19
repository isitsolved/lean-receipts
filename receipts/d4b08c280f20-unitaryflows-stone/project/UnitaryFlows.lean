import math.StoneConverse
import math.Stone

/-!
# Stone’s theorem in both directions for strongly continuous unitary groups

Each declaration copies the exact type and proof of the imported result.
The names in this module correspond to the numbered statements in the note.
-/

namespace UnitaryFlows

theorem stone_iff : type_of% @Theory.StoneConverse.stone_iff :=
  @Theory.StoneConverse.stone_iff

theorem stone : type_of% @Theory.Stone.stone :=
  @Theory.Stone.stone

theorem invariant : type_of% @Theory.Stone.invariant :=
  @Theory.Stone.invariant

theorem equation : type_of% @Theory.Stone.equation :=
  @Theory.Stone.equation

end UnitaryFlows

#print axioms UnitaryFlows.stone_iff
#print axioms UnitaryFlows.stone
#print axioms UnitaryFlows.invariant
#print axioms UnitaryFlows.equation
