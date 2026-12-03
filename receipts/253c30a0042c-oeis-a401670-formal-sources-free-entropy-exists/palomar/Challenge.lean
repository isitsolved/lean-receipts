module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 253c30a0042c; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   OMA.R_oeis_a401670_R1.H2
--   OMA.R_oeis_a401670_R1.H1
--   OMA.R_oeis_a401670_R1.H3

theorem KingDimer.free_entropy_exists :
    ∃ s,
      Filter.Tendsto (fun n => Real.log ↑(OMA.S_oeis_a401670.tilingCount false n) / (4 * ↑n ^ 2)) Filter.atTop (nhds s) := by
  sorry

theorem KingCollar.boundary_limit :
    OMA.R_oeis_a401670_R1.H2 := by
  sorry

theorem OMA.R_oeis_a401670_R1.main :
    OMA.R_oeis_a401670_R1.H1 →
      OMA.R_oeis_a401670_R1.H2 → OMA.R_oeis_a401670_R1.H3 → OMA.S_oeis_a401670.claim := by
  sorry

end