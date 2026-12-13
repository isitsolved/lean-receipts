module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt f49f95f1bbe2; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Trip.Triple
--   Trip.Family
--   Trip.cases96
--   Trip.rowProperty
--   Trip.M
--   Trip.representative
--   Trip.law
--   Trip.cases96.length
--   Trip.initial
--   Trip.A486.linear
--   Trip.A486.Formula
--   Trip.A486.f
--   Trip.A486.Safe
--   Trip.A486.seed
--   Trip.A488.f
--   Trip.A488.claim
--   Trip.relation
--   Trip.Mode.neg
--   Trip.A485.f
--   Trip.Mode.two
--   Trip.A487.f
--   Trip.Mode.one
--   Trip.A489.f

theorem Trip.allMaxima :
    ∀ (t : Trip.Triple) (g : Trip.Family),
      (t, g) ∈ Trip.cases96 →
        Trip.rowProperty t (Trip.M (Trip.representative g)) ∧ Trip.law g (Trip.M (Trip.representative g)) := by
  sorry

theorem Trip.count96 :
    Trip.cases96.length = 96 ∧ (List.map Prod.fst Trip.cases96).Nodup := by
  sorry

theorem Trip.distinct :
    ∀ (g h : Trip.Family), Trip.M (Trip.representative g) = Trip.M (Trip.representative h) ↔ g = h := by
  sorry

theorem Trip.initial_ok :
    ∀ (g : Trip.Family), List.map (Trip.M (Trip.representative g)) (List.range 8) = Trip.initial g := by
  sorry

theorem Trip.A486.linear24 :
    ∀ (n : Nat), 24 ≤ n → Trip.A486.linear n := by
  sorry

theorem Trip.A486.ok23 :
    ¬Trip.A486.linear 23 := by
  sorry

theorem Trip.A486.formula :
    ∀ (n : Nat), 100 ≤ n → Trip.A486.Formula n ↑(Trip.M Trip.A486.f n) := by
  sorry

theorem Trip.A486.characterization :
    ∀ (n m : Nat),
      43 ≤ n → (Trip.M Trip.A486.f (n + 10) ≤ m ↔ Trip.A486.Safe n Trip.A486.seed m) := by
  sorry

theorem Trip.A488.recTail :
    ∀ (n : Nat),
      56 ≤ n →
        Trip.M Trip.A488.f n + 15 * Trip.M Trip.A488.f (n - 16) + 4 * Trip.M Trip.A488.f (n - 36) =
          4 * Trip.M Trip.A488.f (n - 4) + 15 * Trip.M Trip.A488.f (n - 24) + Trip.M Trip.A488.f (n - 40) := by
  sorry

theorem Trip.A488.exception55 :
    ¬Trip.A488.claim 55 := by
  sorry

theorem Trip.A485.recTail :
    ∀ (n : Nat),
      6 ≤ n →
        Trip.relation Trip.Mode.neg (Trip.M Trip.A485.f (n - 6)) (Trip.M Trip.A485.f (n - 4)) (Trip.M Trip.A485.f (n - 2))
          (Trip.M Trip.A485.f n) := by
  sorry

theorem Trip.A487.recTail :
    ∀ (n : Nat),
      10 ≤ n →
        Trip.relation Trip.Mode.two (Trip.M Trip.A487.f (n - 9)) (Trip.M Trip.A487.f (n - 6)) (Trip.M Trip.A487.f (n - 3))
          (Trip.M Trip.A487.f n) := by
  sorry

theorem Trip.A489.recTail :
    ∀ (n : Nat),
      14 ≤ n →
        Trip.relation Trip.Mode.one (Trip.M Trip.A489.f (n - 9)) (Trip.M Trip.A489.f (n - 6)) (Trip.M Trip.A489.f (n - 3))
          (Trip.M Trip.A489.f n) := by
  sorry

theorem Trip.exception13 :
    Trip.M Trip.A489.f 13 ≠ 2 * Trip.M Trip.A489.f 10 + Trip.M Trip.A489.f 7 + Trip.M Trip.A489.f 4 := by
  sorry

end