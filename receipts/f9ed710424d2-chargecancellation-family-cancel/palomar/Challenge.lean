module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt f9ed710424d2; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem ChargeCancellation.family_cancel :
    ∀ (qu qe : ℝ),
      Theory.AnomalyTraces.Cancel (Theory.Charges.family qu qe) ↔ qu = 2 / 3 ∧ qe = -1 := by
  sorry

theorem ChargeCancellation.extra_singlet :
    ∀ (qu qe : ℝ),
      Theory.Charges.Consistent (Theory.Charges.familyWithNeutrino qu qe) ↔ 3 * qu + qe = 1 := by
  sorry

end