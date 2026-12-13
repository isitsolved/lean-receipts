module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt eb129b35d14b; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Trip.M
--   Trip.A488.f
--   Trip.A488.claim
--   Trip.A488.Shape
--   Trip.Perm.p23
--   Trip.Perm.e
--   Trip.Perm.p123
--   Trip.Perm
--   Trip.Rule
--   Trip.peak
--   Trip.walk
--   Trip.fullStep

theorem Trip.A488.recTail :
    ∀ (n : Nat),
      56 ≤ n →
        Trip.M Trip.A488.f n + 15 * Trip.M Trip.A488.f (n - 16) + 4 * Trip.M Trip.A488.f (n - 36) =
          4 * Trip.M Trip.A488.f (n - 4) + 15 * Trip.M Trip.A488.f (n - 24) + Trip.M Trip.A488.f (n - 40) := by
  sorry

theorem Trip.A488.exception55 :
    ¬Trip.A488.claim 55 := by
  sorry

theorem Trip.A488.shape :
    ∀ (n : Nat), 16 ≤ n → Trip.A488.Shape n (Trip.M Trip.A488.f n) := by
  sorry

theorem Trip.mirror488 :
    Trip.M (Trip.Perm.p23, Trip.Perm.e) = Trip.M (Trip.Perm.p123, Trip.Perm.p23) := by
  sorry

theorem Trip.full_max :
    ∀ (p : Trip.Perm) (F : Trip.Rule) (n m : Nat),
      Trip.M F n ≤ m ↔ ∀ (w : List Bool), w.length = n → Trip.peak (Trip.walk (Trip.fullStep p F) w) ≤ m := by
  sorry

end