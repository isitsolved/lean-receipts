import FormalConjectures.ErdosProblems.«104»
import M2Retained104
import D2Offer104
import K0TraceFinish104

/-!
# Erdős problem 104: exact endpoint
Private assembly draft. The statement matches the pinned FormalConjectures
definition; the body never invokes the upstream placeholder theorem.
-/

namespace Erdos104
open Filter
open scoped Asymptotics

theorem candidate104 :
    (fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2) := by
  change Extract.target
  by_contra h
  exact Erdos104C4.Bridge.Dial.Final.no_supply
    UnitCircleNetwork.T4.QE.Concrete.slice
    (M2.sequential h M2.geometric_single_bound)

end Erdos104
