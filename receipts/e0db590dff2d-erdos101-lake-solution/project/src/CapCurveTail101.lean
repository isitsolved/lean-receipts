import CapRecordBound101
import CapGridChart101

namespace CapCurveTail101
noncomputable section
set_option autoImplicit false
theorem tail {ι:Type} (D:ℕ) (hD:2≤D) :
    ∃N, CapVal101.CurveTail ℝ ι D N :=
  CapGridChart101.tail hD (CapRecordBound101.bound D (D^5))
end
end CapCurveTail101
#print axioms CapCurveTail101.tail
