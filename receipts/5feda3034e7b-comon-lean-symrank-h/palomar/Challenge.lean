module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 5feda3034e7b; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Comon.symRank
--   Comon.H
--   Comon.HasSymDecomp
--   Comon.cpRank
--   Comon.HasCPDecomp
--   Comon.H6
--   Comon.H5c

theorem Comon.symRank_H :
    Comon.symRank Comon.H = 10 := by
  sorry

theorem Comon.sym_upper :
    Comon.HasSymDecomp Comon.H 10 := by
  sorry

theorem Comon.sym_lower :
    ∀ k ≤ 9, ¬Comon.HasSymDecomp Comon.H k := by
  sorry

theorem Comon.cpRank_H_le :
    Comon.cpRank Comon.H ≤ 9 := by
  sorry

theorem Comon.cp_upper :
    Comon.HasCPDecomp Comon.H 9 := by
  sorry

theorem Comon.comon_fails :
    Comon.cpRank Comon.H < Comon.symRank Comon.H := by
  sorry

theorem Comon.symRank_H6 :
    Comon.symRank Comon.H6 = 12 := by
  sorry

theorem Comon.sym_upper6 :
    Comon.HasSymDecomp Comon.H6 12 := by
  sorry

theorem Comon.sym_lower6 :
    ∀ k ≤ 11, ¬Comon.HasSymDecomp Comon.H6 k := by
  sorry

theorem Comon.cpRank_H6_le :
    Comon.cpRank Comon.H6 ≤ 11 := by
  sorry

theorem Comon.cp_upper6 :
    Comon.HasCPDecomp Comon.H6 11 := by
  sorry

theorem Comon.comon_fails6 :
    Comon.cpRank Comon.H6 < Comon.symRank Comon.H6 := by
  sorry

theorem Comon.symRank_H5c :
    Comon.symRank Comon.H5c = 9 := by
  sorry

theorem Comon.sym_upper_c :
    Comon.HasSymDecomp Comon.H5c 9 := by
  sorry

theorem Comon.sym_lower_c :
    ∀ k ≤ 8, ¬Comon.HasSymDecomp Comon.H5c k := by
  sorry

theorem Comon.cpRank_H5c_le :
    Comon.cpRank Comon.H5c ≤ 9 := by
  sorry

end