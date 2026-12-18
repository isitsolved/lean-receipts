module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt d2174f1c104e; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Sextic.X3.length
--   Sextic.X3.all
--   Sextic.good
--   Sextic.cross
--   Sextic.X3
--   Sextic.C3
--   Sextic.C3.Nodup
--   Sextic.X5.length
--   Sextic.X5.all
--   Sextic.X5
--   Sextic.C5
--   Sextic.C5.Nodup
--   Sextic.quartic
--   Sextic.F3
--   Sextic.F5

theorem Sextic.covers3 :
    Sextic.X3.length = 29 ∧
      Sextic.X3.all (Sextic.good 3) = true ∧ List.map (Sextic.cross 3) Sextic.X3 = Sextic.C3 ∧ Sextic.C3.Nodup := by
  sorry

theorem Sextic.covers5 :
    Sextic.X5.length = 129 ∧
      Sextic.X5.all (Sextic.good 5) = true ∧ List.map (Sextic.cross 5) Sextic.X5 = Sextic.C5 ∧ Sextic.C5.Nodup := by
  sorry

theorem Sextic.sums3 :
    List.map (Sextic.quartic 3) Sextic.X3 = Sextic.F3 := by
  sorry

theorem Sextic.sums5 :
    List.map (Sextic.quartic 5) Sextic.X5 = Sextic.F5 := by
  sorry

end