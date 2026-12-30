module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 5461307005b5; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem Race.bound :
    EndStatement.ThreeSum.SolvedInTime
      (2314660535729124411113049065677423553615 / 1272646153932320120170046354046606550262) := by
  sorry

theorem Race.improves :
    2314660535729124411113049065677423553615 / 1272646153932320120170046354046606550262 <
      1883799112582219444554276157557467858643 / 1035629400129171912428911630540604384195 := by
  sorry

end