import CertData

namespace RowObstructions

set_option maxHeartbeats 0

set_option maxRecDepth 1000000

private theorem piece0 : (List.range 5).all (fun j => decide (load pack (0 + j,2) ≤ cap)) = true := by decide +kernel

private theorem piece5 : (List.range 5).all (fun j => decide (load pack (5 + j,2) ≤ cap)) = true := by decide +kernel

private theorem piece10 : (List.range 5).all (fun j => decide (load pack (10 + j,2) ≤ cap)) = true := by decide +kernel

private theorem piece15 : (List.range 5).all (fun j => decide (load pack (15 + j,2) ≤ cap)) = true := by decide +kernel

private theorem piece20 : (List.range 5).all (fun j => decide (load pack (20 + j,2) ≤ cap)) = true := by decide +kernel

private theorem piece25 : (List.range 5).all (fun j => decide (load pack (25 + j,2) ≤ cap)) = true := by decide +kernel

private theorem piece30 : (List.range 5).all (fun j => decide (load pack (30 + j,2) ≤ cap)) = true := by decide +kernel

private theorem piece35 : (List.range 5).all (fun j => decide (load pack (35 + j,2) ≤ cap)) = true := by decide +kernel

private theorem piece40 : (List.range 5).all (fun j => decide (load pack (40 + j,2) ≤ cap)) = true := by decide +kernel

private theorem piece45 : (List.range 5).all (fun j => decide (load pack (45 + j,2) ≤ cap)) = true := by decide +kernel

private theorem piece50 : (List.range 5).all (fun j => decide (load pack (50 + j,2) ≤ cap)) = true := by decide +kernel

private theorem piece55 : (List.range 5).all (fun j => decide (load pack (55 + j,2) ≤ cap)) = true := by decide +kernel

private theorem piece60 : (List.range 5).all (fun j => decide (load pack (60 + j,2) ≤ cap)) = true := by decide +kernel

private theorem piece65 : (List.range 5).all (fun j => decide (load pack (65 + j,2) ≤ cap)) = true := by decide +kernel

private theorem piece70 : (List.range 2).all (fun j => decide (load pack (70 + j,2) ≤ cap)) = true := by decide +kernel

theorem capAt2 : (List.range 72).all (fun a => decide (load pack (a,2) ≤ cap)) = true := by
  apply List.all_eq_true.mpr
  intro a ha
  have upto := List.mem_range.mp ha

  by_cases h0 : a < 5
  · have eqn : 0 + (a - 0) = a := by omega
    have hp := (List.all_eq_true.mp piece0) (a-0) (List.mem_range.mpr (by omega))
    simpa only [eqn] using hp

  by_cases h5 : a < 10
  · have eqn : 5 + (a - 5) = a := by omega
    have hp := (List.all_eq_true.mp piece5) (a-5) (List.mem_range.mpr (by omega))
    simpa only [eqn] using hp

  by_cases h10 : a < 15
  · have eqn : 10 + (a - 10) = a := by omega
    have hp := (List.all_eq_true.mp piece10) (a-10) (List.mem_range.mpr (by omega))
    simpa only [eqn] using hp

  by_cases h15 : a < 20
  · have eqn : 15 + (a - 15) = a := by omega
    have hp := (List.all_eq_true.mp piece15) (a-15) (List.mem_range.mpr (by omega))
    simpa only [eqn] using hp

  by_cases h20 : a < 25
  · have eqn : 20 + (a - 20) = a := by omega
    have hp := (List.all_eq_true.mp piece20) (a-20) (List.mem_range.mpr (by omega))
    simpa only [eqn] using hp

  by_cases h25 : a < 30
  · have eqn : 25 + (a - 25) = a := by omega
    have hp := (List.all_eq_true.mp piece25) (a-25) (List.mem_range.mpr (by omega))
    simpa only [eqn] using hp

  by_cases h30 : a < 35
  · have eqn : 30 + (a - 30) = a := by omega
    have hp := (List.all_eq_true.mp piece30) (a-30) (List.mem_range.mpr (by omega))
    simpa only [eqn] using hp

  by_cases h35 : a < 40
  · have eqn : 35 + (a - 35) = a := by omega
    have hp := (List.all_eq_true.mp piece35) (a-35) (List.mem_range.mpr (by omega))
    simpa only [eqn] using hp

  by_cases h40 : a < 45
  · have eqn : 40 + (a - 40) = a := by omega
    have hp := (List.all_eq_true.mp piece40) (a-40) (List.mem_range.mpr (by omega))
    simpa only [eqn] using hp

  by_cases h45 : a < 50
  · have eqn : 45 + (a - 45) = a := by omega
    have hp := (List.all_eq_true.mp piece45) (a-45) (List.mem_range.mpr (by omega))
    simpa only [eqn] using hp

  by_cases h50 : a < 55
  · have eqn : 50 + (a - 50) = a := by omega
    have hp := (List.all_eq_true.mp piece50) (a-50) (List.mem_range.mpr (by omega))
    simpa only [eqn] using hp

  by_cases h55 : a < 60
  · have eqn : 55 + (a - 55) = a := by omega
    have hp := (List.all_eq_true.mp piece55) (a-55) (List.mem_range.mpr (by omega))
    simpa only [eqn] using hp

  by_cases h60 : a < 65
  · have eqn : 60 + (a - 60) = a := by omega
    have hp := (List.all_eq_true.mp piece60) (a-60) (List.mem_range.mpr (by omega))
    simpa only [eqn] using hp

  by_cases h65 : a < 70
  · have eqn : 65 + (a - 65) = a := by omega
    have hp := (List.all_eq_true.mp piece65) (a-65) (List.mem_range.mpr (by omega))
    simpa only [eqn] using hp

  by_cases h70 : a < 72
  · have eqn : 70 + (a - 70) = a := by omega
    have hp := (List.all_eq_true.mp piece70) (a-70) (List.mem_range.mpr (by omega))
    simpa only [eqn] using hp

  omega

end RowObstructions
