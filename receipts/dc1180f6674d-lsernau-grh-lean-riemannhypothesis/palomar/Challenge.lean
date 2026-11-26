module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt dc1180f6674d; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem riemannHypothesis :
    RiemannHypothesis := by
  sorry

theorem riemannZeta_eq_zero_re :
    RiemannZetaZerosOnLine := by
  sorry

theorem LFunction_ne_zero_of_half_lt_re :
    DirichletLNonvanishingRightOfHalf := by
  sorry

theorem LFunction_eq_zero_re :
    DirichletLZerosOnLine := by
  sorry

theorem LFunction_eq_zero_re_of_isPrimitive :
    PrimitiveDirichletLZerosOnLine := by
  sorry

end