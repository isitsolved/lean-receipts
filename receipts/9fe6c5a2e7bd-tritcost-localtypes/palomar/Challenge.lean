module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 9fe6c5a2e7bd; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   TritCost.orbit
--   TritCost.representatives
--   TritCost.data.length
--   TritCost.data.zipIdx.all
--   TritCost.checkRow
--   TritCost.data

theorem TritCost.localTypes :
    (List.flatMap TritCost.orbit TritCost.representatives).Perm
      (List.flatMap (fun u => List.map (fun i => (u, i + 2)) (List.range 6)) (List.range 8)) := by
  sorry

theorem TritCost.period :
    (List.map (fun i => 157 ^ i % 43) (List.range 42)).Perm (List.map (fun i => i + 1) (List.range 42)) := by
  sorry

theorem TritCost.overhead :
    3 ^ 185 < 8 * 157 ^ 40 ∧ 8 * 157 ^ 40 < 3 ^ 186 := by
  sorry

theorem TritCost.intervals :
    TritCost.data.length = 72 ∧
      (TritCost.data.zipIdx.all fun p => TritCost.checkRow p.snd p.fst) = true := by
  sorry

theorem TritCost.totals :
    (List.map (fun t => t.snd.fst) TritCost.data).sum + 186 = 4558 ∧
      (List.map (fun t => t.snd.snd.snd.fst) TritCost.data).sum = 5255 ∧ 1365 + 186 = 1551 := by
  sorry

end