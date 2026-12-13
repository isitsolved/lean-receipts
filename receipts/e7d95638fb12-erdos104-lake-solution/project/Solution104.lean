import OriginalSolution104

/-! Exact public statement, independent of the upstream proof body. -/
namespace OMA
open Filter

theorem solution :
    (fun n : ℕ => (Erdos104.maxUnitCircleCount n : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2) :=
  Erdos104.candidate104

end OMA

#print axioms OMA.solution
