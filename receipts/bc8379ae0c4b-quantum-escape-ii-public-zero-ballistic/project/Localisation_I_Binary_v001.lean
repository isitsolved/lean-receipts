module
public import Localisation_I_Observables_v001
@[expose] public section
noncomputable section
namespace Ballistic
open Filter Set MeasureTheory
open scoped Topology ComplexConjugate RealInnerProductSpace lp

/-- An explicit atomic law for checking the model assumptions. -/
def binaryLaw : Measure ℝ :=
  (2 : ENNReal)⁻¹ • Measure.dirac (-1) + (2 : ENNReal)⁻¹ • Measure.dirac 1

instance probBinary : IsProbabilityMeasure binaryLaw := by
  constructor
  simp [binaryLaw,ENNReal.inv_two_add_inv_two]

theorem binary_varies (a : ℝ) : binaryLaw ≠ Measure.dirac a := by
  intro h
  have e := congrArg (fun p : Measure ℝ => p {(-1:ℝ)}) h
  have k := congrArg (fun p : Measure ℝ => p {(1:ℝ)}) h
  by_cases ha : a = -1
  · subst a; norm_num [binaryLaw,Measure.dirac_apply] at k
  · simp [binaryLaw,ha] at e

/-- No hypotheses on the law or coupling remain in this concrete example. -/
theorem binary_example (d : ℕ) :
    (∀ j : Fin d, (modelAction binaryLaw 1 j).Q = 0) ∧
    Physical (law d binaryLaw) 1 :=
  physical_iid d binaryLaw 1 binary_varies one_ne_zero

#print axioms binary_example
end Ballistic
