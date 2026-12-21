module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 7e1eff1a922e; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem Theory.SingletFour.coefficient :
    ∀ {D : ℕ},
      0 < D →
        ∀ (G : UnsolvedTargets.SingletProbe.Propagator),
          UnsolvedTargets.SingletProbe.wick D G - UnsolvedTargets.SingletProbe.free G =
            4 / ↑D * UnsolvedTargets.SingletProbe.cross G := by
  sorry

theorem Theory.SingletFour.solution :
    UnsolvedTargets.singletFourPoint := by
  sorry

end