module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 29d897ea1470; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem Erdos394.erdos_394.variants.hall_conjecture :
    ¬∀ c < Real.log 2,
        (fun x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ↑(Erdos394.t 2 n)) =o[Filter.atTop] fun x => x ^ 2 / Real.log x ^ c := by
  sorry

end