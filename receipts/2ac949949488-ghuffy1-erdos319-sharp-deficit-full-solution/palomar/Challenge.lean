module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 2ac949949488; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Erdos319Jsp.IsOriginalMaximum

theorem Erdos319Jsp.full_solution :
    (∀ (N : ℕ), Erdos319Jsp.IsOriginalMaximum N (Erdos319Formal.maxSize N)) ∧
      Filter.Tendsto
        (fun N => (↑N - ↑(Erdos319Formal.maxSize N)) * Real.log (Real.log ↑N) / (↑N * Real.log (Real.log (Real.log ↑N))))
        Filter.atTop (nhds (Real.exp (-Real.eulerMascheroniConstant))) := by
  sorry

theorem Erdos319Jsp.sharp_asymptotic_ratio :
    Filter.Tendsto
      (fun N =>
        (↑N - ↑(Erdos319Formal.maxSize N)) /
          (Real.exp (-Real.eulerMascheroniConstant) * ↑N * Real.log (Real.log (Real.log ↑N)) / Real.log (Real.log ↑N)))
      Filter.atTop (nhds 1) := by
  sorry

end