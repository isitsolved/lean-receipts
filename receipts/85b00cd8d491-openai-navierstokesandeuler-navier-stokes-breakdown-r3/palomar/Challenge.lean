module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 85b00cd8d491; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   NavierStokes.Comparator.InitialVelocityConditionDecay
--   NavierStokes.Comparator.ForceConditionDecay
--   NavierStokes.Comparator.NavierStokesExistenceAndSmoothnessRn
--   NavierStokes.Comparator.InitialVelocityConditionPeriodic
--   NavierStokes.Comparator.ForceConditionPeriodic
--   NavierStokes.Comparator.NavierStokesExistenceAndSmoothnessPeriodic

theorem NavierStokes.Comparator.navier_stokes_breakdown_R3 :
    ∀ nu > 0,
      ∃ u₀ f,
        NavierStokes.Comparator.InitialVelocityConditionDecay u₀ ∧
          NavierStokes.Comparator.ForceConditionDecay f ∧
            ¬∃ v p, NavierStokes.Comparator.NavierStokesExistenceAndSmoothnessRn nu u₀ f v p := by
  sorry

theorem NavierStokes.Comparator.navier_stokes_breakdown_periodic :
    ∀ nu > 0,
      ∃ u₀ f,
        NavierStokes.Comparator.InitialVelocityConditionPeriodic u₀ ∧
          NavierStokes.Comparator.ForceConditionPeriodic f ∧
            ¬∃ v p, NavierStokes.Comparator.NavierStokesExistenceAndSmoothnessPeriodic nu u₀ f v p := by
  sorry

end