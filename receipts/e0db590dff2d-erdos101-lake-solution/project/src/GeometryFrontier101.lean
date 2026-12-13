import ExactFrontier101
import CapContrastLog101

/-! Exact Erdős #101 reduced to the two remaining geometric inputs. -/
open Filter Asymptotics

namespace Erdos101Adapter

theorem geometry_frontier (curves : CapFieldSupply101.Curves) (affine : CapFieldSupply101.Affine) :
    (fun n => (Erdos101.numLinesWithFourPointMax n : ℝ)) =o[atTop] (fun n => (n : ℝ)^2) :=
  exact_frontier curves affine (CapContrastLog101.sparse affine)

#print axioms geometry_frontier
end Erdos101Adapter
