module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 21457cdeedbc; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Bianchi326.surviving
--   Bianchi326.cubicRows
--   Bianchi326.resolventRows
--   Bianchi326.evaluate
--   Bianchi326.points

theorem Bianchi326.cubic_screen :
    Bianchi326.surviving 3 Bianchi326.cubicRows = [] := by
  sorry

theorem Bianchi326.resolvent_screen :
    Bianchi326.surviving 5 Bianchi326.resolventRows = [[0, 0, 0, 0, 1], [1, 0, 0, 0, 1]] := by
  sorry

theorem Bianchi326.separator :
    List.map (fun c => Bianchi326.evaluate c [1, 1, 1, 0, 0])
        (Bianchi326.surviving 5 Bianchi326.resolventRows) =
      [0, 1] := by
  sorry

theorem Bianchi326.count167 :
    Bianchi326.points = 164 := by
  sorry

theorem Bianchi326.curve_trace167 :
    167 + 1 - Bianchi326.points = 4 := by
  sorry

end