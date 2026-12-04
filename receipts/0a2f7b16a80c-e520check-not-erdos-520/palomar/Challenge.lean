module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 0a2f7b16a80c; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Erdos.Problem520.Omega
--   Erdos.Problem520.
--   Erdos.Problem520.partialSum
--   Erdos.Problem520.CriticalUpperBound

theorem Erdos.Problem520.not_erdos_520 :
    ¬∃ c,
        0 < c ∧
          ∀ᵐ (omega : Erdos.Problem520.Omega) ∂Erdos.Problem520.μ,
            Filter.limsup (fun N => Erdos.Problem520.partialSum omega N / √(↑N * Real.log (Real.log ↑N))) Filter.atTop = c := by
  sorry

theorem Erdos.Problem520.normalized_tendsto_zero :
    ∀ᵐ (omega : Erdos.Problem520.Omega) ∂Erdos.Problem520.μ,
      Filter.Tendsto (fun N => |Erdos.Problem520.partialSum omega N| / √(↑N * Real.log (Real.log ↑N))) Filter.atTop (nhds 0) := by
  sorry

theorem Erdos.Problem520.criticalUpperBound_unconditional :
    Erdos.Problem520.CriticalUpperBound Erdos.Problem520.μ
      Erdos.Problem520.partialSum := by
  sorry

end