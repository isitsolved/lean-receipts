import GeometryFrontier101
import CapTraceMean101
import CapChordGoal101

/-! Formal proof for the exact Erdős #101 statement, using its pinned definition. -/
open Filter Asymptotics

namespace OMA
theorem solution :
    (fun n => (Erdos101.numLinesWithFourPointMax n : ℝ)) =o[atTop]
      (fun n => (n : ℝ)^2) :=
  Erdos101Adapter.geometry_frontier CapCurveTail101.tail
    (CapTraceMean101.physical CapChordGoal101.goal)

#print axioms solution
#check (solution : (fun n => (Erdos101.numLinesWithFourPointMax n : ℝ)) =o[atTop]
    (fun n => (n : ℝ)^2))
end OMA
