module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 55fa78604648; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   OAI.Problem344.lowerAsymptoticDensity
--   OAI.Problem344.ratioIncreaseIndices
--   OAI.GaussianMoat.MainEndpoint
--   OAI.GaussianMoat.UniformEndpoint
--   OAI.AsymptoticallyMinimalLittlewood.MainStatement

theorem OAI.Problem344.positive_lower_density_prime_ratio_increases :
    0 <
      OAI.Problem344.lowerAsymptoticDensity OAI.Problem344.ratioIncreaseIndices := by
  sorry

theorem OAI.Erdos970.Erdos970Final.erdos_970_quadratic :
    OAI.Erdos970.NumberTheoryLean.Targets.JacobsthalQuadratic := by
  sorry

theorem OAI.GaussianMoat.fullMain :
    OAI.GaussianMoat.MainEndpoint ∧ OAI.GaussianMoat.UniformEndpoint := by
  sorry

theorem OAI.AsymptoticallyMinimalLittlewood.main :
    OAI.AsymptoticallyMinimalLittlewood.MainStatement := by
  sorry

end