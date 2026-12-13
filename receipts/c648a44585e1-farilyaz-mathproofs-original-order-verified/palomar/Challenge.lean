module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt c648a44585e1; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Searles.representedBy
--   Searles.weights
--   Searles.originalOrder
--   Searles.flippablePairs
--   Searles.witnesses.all
--   Searles.flippedOrder
--   Searles.wallVerified

theorem Searles.original_order_verified :
    Searles.representedBy Searles.weights Searles.originalOrder = true := by
  sorry

theorem Searles.exact_flippable_count :
    (Searles.flippablePairs Searles.originalOrder).length = 35 := by
  sorry

theorem Searles.every_flip_represented :
    (Searles.witnesses.all fun x =>
        match x with
        | (pair, w) => Searles.representedBy w (Searles.flippedOrder Searles.originalOrder pair)) =
      true := by
  sorry

theorem Searles.every_wall_verified :
    (Searles.witnesses.all fun x =>
        match x with
        | (pair, w) => Searles.wallVerified pair w) =
      true := by
  sorry

end