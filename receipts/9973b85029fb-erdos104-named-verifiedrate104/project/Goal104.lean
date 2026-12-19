import FormalConjectures.ErdosProblems.«104»
import Mathlib

/- Elaborated before any contribution by the solution authors.
   Only official definitions and trusted library dependencies are imported. -/
def ExactRate104 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (Erdos104.maxUnitCircleCount n : ℝ) ≤ (n : ℝ)^2 *
      Real.exp (-(c * Real.log (Real.log n) / Real.log (Real.log (Real.log n))))

#print Erdos104.unitCircleCount
#print Erdos104.possibleUnitCircleCounts
#print Erdos104.maxUnitCircleCount
#print ExactRate104
#print axioms ExactRate104
