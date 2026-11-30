module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt c04fdecd499e; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   CubeGrid.box
--   CubeGrid.cubeCount
--   CubeGrid.Point
--   CubeGrid.profile
--   CubeGrid.expansion
--   CubeGrid.anchors
--   CubeGrid.occupancy
--   CubeGrid.opposite

theorem CubeGrid.exact_maximum :
    (∀ S ⊆ CubeGrid.box 4 4, S.card = 81 → CubeGrid.cubeCount S ≤ 17) ∧
      ∃ S ⊆ CubeGrid.box 4 4, S.card = 81 ∧ CubeGrid.cubeCount S = 17 := by
  sorry

theorem CubeGrid.at_most_seventeen :
    ∀ (S : Finset (CubeGrid.Point 4)), S.card ≤ 81 → CubeGrid.cubeCount S ≤ 17 := by
  sorry

theorem CubeGrid.sharp_grid :
    (CubeGrid.box 4 3).card = 81 ∧ CubeGrid.cubeCount (CubeGrid.box 4 3) = 17 := by
  sorry

theorem CubeGrid.profile_bound :
    ∀ d ≤ 4,
      ∀ A ⊆ CubeGrid.box d 3, A.card ≤ 17 → CubeGrid.profile d A.card ≤ (CubeGrid.expansion d A).card := by
  sorry

theorem CubeGrid.unit_bound_outer :
    ∀ (S : Finset (CubeGrid.Point 4)),
      S.card ≤ 81 → 0 < (CubeGrid.anchors S 3).card → (CubeGrid.anchors S 1).card ≤ 15 := by
  sorry

theorem CubeGrid.packing_if_thirteen :
    ∀ (S : Finset (CubeGrid.Point 4)),
      S.card ≤ 81 → 13 ≤ (CubeGrid.anchors S 1).card → (CubeGrid.anchors S 2).card ≤ 1 := by
  sorry

theorem CubeGrid.pair_capacity :
    ∀ (S : Finset (CubeGrid.Point 4)) {p : CubeGrid.Point 4},
      p ∈ CubeGrid.box 4 2 →
        (CubeGrid.anchors S 1).card ≤ CubeGrid.occupancy S p * CubeGrid.occupancy S (CubeGrid.opposite 4 p) := by
  sorry

end