import RowCheck21

namespace RowObstructions

set_option maxHeartbeats 0

set_option maxRecDepth 1000000

private theorem piece0 : (List.range 5).all (fun j => decide (load pack (0 + j,23) ≤ cap)) = true := by decide +kernel

private theorem piece5 : (List.range 4).all (fun j => decide (load pack (5 + j,23) ≤ cap)) = true := by decide +kernel

theorem capAt23 : (List.range 9).all (fun a => decide (load pack (a,23) ≤ cap)) = true := by
  apply List.all_eq_true.mpr
  intro a ha
  have upto := List.mem_range.mp ha

  by_cases h0 : a < 5
  · have eqn : 0 + (a - 0) = a := by omega
    have hp := (List.all_eq_true.mp piece0) (a-0) (List.mem_range.mpr (by omega))
    simpa only [eqn] using hp

  by_cases h5 : a < 9
  · have eqn : 5 + (a - 5) = a := by omega
    have hp := (List.all_eq_true.mp piece5) (a-5) (List.mem_range.mpr (by omega))
    simpa only [eqn] using hp

  omega

end RowObstructions
