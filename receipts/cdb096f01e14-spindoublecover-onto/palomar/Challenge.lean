module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt cdb096f01e14; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem SpinDoubleCover.onto :
    Function.Surjective ⇑Theory.SpinPoincare.projection := by
  sorry

theorem SpinDoubleCover.two_lifts :
    ∀ (g : Theory.SpinPoincare.Ordinary),
      ∃ u,
        u ≠ Theory.SpinPoincare.other u ∧
          ∀ (v : Theory.SpinPoincare.Lifted), Theory.SpinPoincare.projection v = g ↔ v = u ∨ v = Theory.SpinPoincare.other u := by
  sorry

theorem SpinDoubleCover.covering :
    IsCoveringMap ⇑Theory.SpinPoincare.projection := by
  sorry

end