import Solution104

/-! Unit circles through at least three points of a finite set in the plane. -/

open Filter
open scoped EuclideanGeometry

namespace Erdos104

open EuclideanGeometry

theorem solution :
    (fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  exact OMA.solution

end Erdos104

#print axioms Erdos104.solution
#print axioms OMA.solution
#print axioms Erdos104.candidate104
