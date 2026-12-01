import RowCheck23

namespace RowObstructions

set_option maxHeartbeats 0

set_option maxRecDepth 1000000

private theorem piece0 : (List.range 3).all (fun j => decide (load pack (0 + j,25) ≤ cap)) = true := by decide +kernel

theorem capAt25 : (List.range 3).all (fun a => decide (load pack (a,25) ≤ cap)) = true := by
  apply List.all_eq_true.mpr
  intro a ha
  have upto := List.mem_range.mp ha

  by_cases h0 : a < 3
  · have eqn : 0 + (a - 0) = a := by omega
    have hp := (List.all_eq_true.mp piece0) (a-0) (List.mem_range.mpr (by omega))
    simpa only [eqn] using hp

  omega

end RowObstructions
