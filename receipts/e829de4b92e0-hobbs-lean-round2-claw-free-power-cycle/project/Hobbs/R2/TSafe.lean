import Hobbs.R2.TBound
namespace Hobbs.MiddleGraph
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option Elab.async false

theorem safe00 : Safe d00 2 := by
  intro T A fit nd hm
  have chk : Known d00 := verified_cycles cert00
  have marks := marks_ok fit chk [0] (by decide +kernel) nd hm
  change A.length ≤ 1 at marks
  have h0 := target_ok fit chk [0,1] 0 rfl
  change 9 ≤ lowerAt T [0,1] at h0
  have h1 := target_ok fit chk [0,2] 1 rfl
  change 9 ≤ lowerAt T [0,2] at h1
  have h2 := target_ok fit chk [1,2] 2 rfl
  change 17 ≤ lowerAt T [1,2] at h2
  have gen := HobbsExact.Template.case00 (unitCost T 0) (unitCost T 1) (unitCost T 2)
    (unit_pos fit 0 (by decide +kernel)) (unit_pos fit 1 (by decide +kernel)) (unit_pos fit 2 (by decide +kernel))
  have sum : lowerEdges T = unitCost T 0 + unitCost T 1 + unitCost T 2 := by
    rw [units_total fit]
    change lowerAt T [0,1,2] = _
    simp only [lowerAt,unitCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.add_assoc]
  have bound : 17*2 + 6*1 ≤ 3*(lowerEdges T + 1 - 2) := by
    rw [sum]
    simp only [lowerAt,unitCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.add_assoc] at gen h0 h1 h2 ⊢
    exact gen h0 h1 h2
  clear sum gen h0 h1 h2
  omega

theorem safe01 : Safe d01 2 := by
  intro T A fit nd hm
  have chk : Known d01 := verified_cycles cert01
  have marks := marks_ok fit chk [] (by decide +kernel) nd hm
  change A.length ≤ 0 at marks
  have h0 := target_ok fit chk [0,1] 0 rfl
  change 9 ≤ lowerAt T [0,1] at h0
  have h1 := target_ok fit chk [0,2] 1 rfl
  change 9 ≤ lowerAt T [0,2] at h1
  have h2 := target_ok fit chk [1,2] 2 rfl
  change 9 ≤ lowerAt T [1,2] at h2
  have gen := HobbsExact.Template.case01 (unitCost T 0) (unitCost T 1) (unitCost T 2)
    (unit_pos fit 0 (by decide +kernel)) (unit_pos fit 1 (by decide +kernel)) (unit_pos fit 2 (by decide +kernel))
  have sum : lowerEdges T = unitCost T 0 + unitCost T 1 + unitCost T 2 := by
    rw [units_total fit]
    change lowerAt T [0,1,2] = _
    simp only [lowerAt,unitCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.add_assoc]
  have bound : 17*2 + 6*0 ≤ 3*(lowerEdges T + 1 - 2) := by
    rw [sum]
    simp only [lowerAt,unitCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.add_assoc] at gen h0 h1 h2 ⊢
    exact gen h0 h1 h2
  clear sum gen h0 h1 h2
  omega

theorem safe02 : Safe d02 3 := by
  intro T A fit nd hm
  have chk : Known d02 := verified_cycles cert02
  have marks := marks_ok fit chk [0] (by decide +kernel) nd hm
  change A.length ≤ 1 at marks
  have h0 := target_ok fit chk [0,1] 0 rfl
  change 9 ≤ lowerAt T [0,1] at h0
  have h1 := target_ok fit chk [0,2,3,4] 1 rfl
  change 9 ≤ lowerAt T [0,2,3,4] at h1
  have h2 := target_ok fit chk [0,2,3,5] 2 rfl
  change 9 ≤ lowerAt T [0,2,3,5] at h2
  have h3 := target_ok fit chk [1,2,3,4] 3 rfl
  change 17 ≤ lowerAt T [1,2,3,4] at h3
  have h4 := target_ok fit chk [1,2,3,5] 4 rfl
  change 17 ≤ lowerAt T [1,2,3,5] at h4
  have h5 := target_ok fit chk [4,5] 5 rfl
  change 9 ≤ lowerAt T [4,5] at h5
  have gen := HobbsExact.Template.case02 (unitCost T 0) (unitCost T 1) (unitCost T 2) (unitCost T 3) (unitCost T 4) (unitCost T 5)
    (unit_pos fit 0 (by decide +kernel)) (unit_pos fit 1 (by decide +kernel)) (unit_pos fit 2 (by decide +kernel)) (unit_pos fit 3 (by decide +kernel)) (unit_pos fit 4 (by decide +kernel)) (unit_pos fit 5 (by decide +kernel))
  have sum : lowerEdges T = unitCost T 0 + unitCost T 1 + unitCost T 2 + unitCost T 3 + unitCost T 4 + unitCost T 5 := by
    rw [units_total fit]
    change lowerAt T [0,1,2,3,4,5] = _
    simp only [lowerAt,unitCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.add_assoc]
  have bound : 17*3 + 6*1 ≤ 3*(lowerEdges T + 1 - 3) := by
    rw [sum]
    simp only [lowerAt,unitCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.add_assoc] at gen h0 h1 h2 h3 h4 h5 ⊢
    exact gen h0 h1 h2 h3 h4 h5
  clear sum gen h0 h1 h2 h3 h4 h5
  omega

theorem safe03 : Safe d03 3 := by
  intro T A fit nd hm
  have chk : Known d03 := verified_cycles cert03
  have marks := marks_ok fit chk [] (by decide +kernel) nd hm
  change A.length ≤ 0 at marks
  have h0 := target_ok fit chk [0,1,3] 0 rfl
  change 9 ≤ lowerAt T [0,1,3] at h0
  have h1 := target_ok fit chk [0,1,4,5] 1 rfl
  change 9 ≤ lowerAt T [0,1,4,5] at h1
  have h2 := target_ok fit chk [0,2,3,5] 2 rfl
  change 9 ≤ lowerAt T [0,2,3,5] at h2
  have h3 := target_ok fit chk [0,2,4] 3 rfl
  change 9 ≤ lowerAt T [0,2,4] at h3
  have h4 := target_ok fit chk [1,2,3,4] 4 rfl
  change 17 ≤ lowerAt T [1,2,3,4] at h4
  have h5 := target_ok fit chk [1,2,5] 5 rfl
  change 9 ≤ lowerAt T [1,2,5] at h5
  have h6 := target_ok fit chk [3,4,5] 6 rfl
  change 9 ≤ lowerAt T [3,4,5] at h6
  have gen := HobbsExact.Template.case03 (unitCost T 0) (unitCost T 1) (unitCost T 2) (unitCost T 3) (unitCost T 4) (unitCost T 5)
    (unit_pos fit 0 (by decide +kernel)) (unit_pos fit 1 (by decide +kernel)) (unit_pos fit 2 (by decide +kernel)) (unit_pos fit 3 (by decide +kernel)) (unit_pos fit 4 (by decide +kernel)) (unit_pos fit 5 (by decide +kernel))
  have sum : lowerEdges T = unitCost T 0 + unitCost T 1 + unitCost T 2 + unitCost T 3 + unitCost T 4 + unitCost T 5 := by
    rw [units_total fit]
    change lowerAt T [0,1,2,3,4,5] = _
    simp only [lowerAt,unitCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.add_assoc]
  have bound : 17*3 + 6*0 ≤ 3*(lowerEdges T + 1 - 3) := by
    rw [sum]
    simp only [lowerAt,unitCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.add_assoc] at gen h0 h1 h2 h3 h4 h5 h6 ⊢
    exact gen h0 h1 h2 h3 h4 h5 h6
  clear sum gen h0 h1 h2 h3 h4 h5 h6
  omega

theorem safe04 : Safe d04 3 := by
  intro T A fit nd hm
  have chk : Known d04 := verified_cycles cert04
  have marks := marks_ok fit chk [] (by decide +kernel) nd hm
  change A.length ≤ 0 at marks
  have h0 := target_ok fit chk [0,1,3] 0 rfl
  change 9 ≤ lowerAt T [0,1,3] at h0
  have h1 := target_ok fit chk [0,1,4,5] 1 rfl
  change 9 ≤ lowerAt T [0,1,4,5] at h1
  have h2 := target_ok fit chk [0,2,3,5] 2 rfl
  change 17 ≤ lowerAt T [0,2,3,5] at h2
  have h3 := target_ok fit chk [0,2,4] 3 rfl
  change 9 ≤ lowerAt T [0,2,4] at h3
  have h4 := target_ok fit chk [1,2,3,4] 4 rfl
  change 17 ≤ lowerAt T [1,2,3,4] at h4
  have h5 := target_ok fit chk [1,2,5] 5 rfl
  change 9 ≤ lowerAt T [1,2,5] at h5
  have h6 := target_ok fit chk [3,4,5] 6 rfl
  change 17 ≤ lowerAt T [3,4,5] at h6
  have gen := HobbsExact.Template.case04 (unitCost T 0) (unitCost T 1) (unitCost T 2) (unitCost T 3) (unitCost T 4) (unitCost T 5)
    (unit_pos fit 0 (by decide +kernel)) (unit_pos fit 1 (by decide +kernel)) (unit_pos fit 2 (by decide +kernel)) (unit_pos fit 3 (by decide +kernel)) (unit_pos fit 4 (by decide +kernel)) (unit_pos fit 5 (by decide +kernel))
  have sum : lowerEdges T = unitCost T 0 + unitCost T 1 + unitCost T 2 + unitCost T 3 + unitCost T 4 + unitCost T 5 := by
    rw [units_total fit]
    change lowerAt T [0,1,2,3,4,5] = _
    simp only [lowerAt,unitCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.add_assoc]
  have bound : 17*3 + 6*0 ≤ 3*(lowerEdges T + 1 - 3) := by
    rw [sum]
    simp only [lowerAt,unitCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.add_assoc] at gen h0 h1 h2 h3 h4 h5 h6 ⊢
    exact gen h0 h1 h2 h3 h4 h5 h6
  clear sum gen h0 h1 h2 h3 h4 h5 h6
  omega

theorem safe05 : Safe d05 3 := by
  intro T A fit nd hm
  have chk : Known d05 := verified_cycles cert05
  have marks := marks_ok fit chk [] (by decide +kernel) nd hm
  change A.length ≤ 0 at marks
  have h0 := target_ok fit chk [0,1,3] 0 rfl
  change 9 ≤ lowerAt T [0,1,3] at h0
  have h1 := target_ok fit chk [0,1,4,5] 1 rfl
  change 17 ≤ lowerAt T [0,1,4,5] at h1
  have h2 := target_ok fit chk [0,2,3,5] 2 rfl
  change 17 ≤ lowerAt T [0,2,3,5] at h2
  have h3 := target_ok fit chk [0,2,4] 3 rfl
  change 9 ≤ lowerAt T [0,2,4] at h3
  have h4 := target_ok fit chk [1,2,3,4] 4 rfl
  change 17 ≤ lowerAt T [1,2,3,4] at h4
  have h5 := target_ok fit chk [1,2,5] 5 rfl
  change 9 ≤ lowerAt T [1,2,5] at h5
  have h6 := target_ok fit chk [3,4,5] 6 rfl
  change 17 ≤ lowerAt T [3,4,5] at h6
  have gen := HobbsExact.Template.case05 (unitCost T 0) (unitCost T 1) (unitCost T 2) (unitCost T 3) (unitCost T 4) (unitCost T 5)
    (unit_pos fit 0 (by decide +kernel)) (unit_pos fit 1 (by decide +kernel)) (unit_pos fit 2 (by decide +kernel)) (unit_pos fit 3 (by decide +kernel)) (unit_pos fit 4 (by decide +kernel)) (unit_pos fit 5 (by decide +kernel))
  have sum : lowerEdges T = unitCost T 0 + unitCost T 1 + unitCost T 2 + unitCost T 3 + unitCost T 4 + unitCost T 5 := by
    rw [units_total fit]
    change lowerAt T [0,1,2,3,4,5] = _
    simp only [lowerAt,unitCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.add_assoc]
  have bound : 17*3 + 6*0 ≤ 3*(lowerEdges T + 1 - 3) := by
    rw [sum]
    simp only [lowerAt,unitCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.add_assoc] at gen h0 h1 h2 h3 h4 h5 h6 ⊢
    exact gen h0 h1 h2 h3 h4 h5 h6
  clear sum gen h0 h1 h2 h3 h4 h5 h6
  omega

theorem safe06 : Safe d06 4 := by
  intro T A fit nd hm
  have chk : Known d06 := verified_cycles cert06
  have marks := marks_ok fit chk [4] (by decide +kernel) nd hm
  change A.length ≤ 1 at marks
  have h0 := target_ok fit chk [0,1] 0 rfl
  change 9 ≤ lowerAt T [0,1] at h0
  have h1 := target_ok fit chk [0,2,3,4] 1 rfl
  change 9 ≤ lowerAt T [0,2,3,4] at h1
  have h2 := target_ok fit chk [0,2,3,5,6,7] 2 rfl
  change 17 ≤ lowerAt T [0,2,3,5,6,7] at h2
  have h3 := target_ok fit chk [0,2,3,5,6,8] 3 rfl
  change 17 ≤ lowerAt T [0,2,3,5,6,8] at h3
  have h4 := target_ok fit chk [1,2,3,4] 4 rfl
  change 9 ≤ lowerAt T [1,2,3,4] at h4
  have h5 := target_ok fit chk [1,2,3,5,6,7] 5 rfl
  change 17 ≤ lowerAt T [1,2,3,5,6,7] at h5
  have h6 := target_ok fit chk [1,2,3,5,6,8] 6 rfl
  change 17 ≤ lowerAt T [1,2,3,5,6,8] at h6
  have h7 := target_ok fit chk [4,5,6,7] 7 rfl
  change 9 ≤ lowerAt T [4,5,6,7] at h7
  have h8 := target_ok fit chk [4,5,6,8] 8 rfl
  change 9 ≤ lowerAt T [4,5,6,8] at h8
  have h9 := target_ok fit chk [7,8] 9 rfl
  change 9 ≤ lowerAt T [7,8] at h9
  have gen := HobbsExact.Template.case06 (unitCost T 0) (unitCost T 1) (unitCost T 2) (unitCost T 3) (unitCost T 4) (unitCost T 5) (unitCost T 6) (unitCost T 7) (unitCost T 8)
    (unit_pos fit 0 (by decide +kernel)) (unit_pos fit 1 (by decide +kernel)) (unit_pos fit 2 (by decide +kernel)) (unit_pos fit 3 (by decide +kernel)) (unit_pos fit 4 (by decide +kernel)) (unit_pos fit 5 (by decide +kernel)) (unit_pos fit 6 (by decide +kernel)) (unit_pos fit 7 (by decide +kernel)) (unit_pos fit 8 (by decide +kernel))
  have sum : lowerEdges T = unitCost T 0 + unitCost T 1 + unitCost T 2 + unitCost T 3 + unitCost T 4 + unitCost T 5 + unitCost T 6 + unitCost T 7 + unitCost T 8 := by
    rw [units_total fit]
    change lowerAt T [0,1,2,3,4,5,6,7,8] = _
    simp only [lowerAt,unitCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.add_assoc]
  have bound : 17*4 + 6*1 ≤ 3*(lowerEdges T + 1 - 4) := by
    rw [sum]
    simp only [lowerAt,unitCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.add_assoc] at gen h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢
    exact gen h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  clear sum gen h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  omega

theorem safe07 : Safe d07 4 := by
  intro T A fit nd hm
  have chk : Known d07 := verified_cycles cert07
  have marks := marks_ok fit chk [] (by decide +kernel) nd hm
  change A.length ≤ 0 at marks
  have h0 := target_ok fit chk [0,1,3,5,6] 0 rfl
  change 9 ≤ lowerAt T [0,1,3,5,6] at h0
  have h1 := target_ok fit chk [0,1,3,5,7,8] 1 rfl
  change 17 ≤ lowerAt T [0,1,3,5,7,8] at h1
  have h2 := target_ok fit chk [0,1,4,5,6,7] 2 rfl
  change 17 ≤ lowerAt T [0,1,4,5,6,7] at h2
  have h3 := target_ok fit chk [0,1,4,5,8] 3 rfl
  change 17 ≤ lowerAt T [0,1,4,5,8] at h3
  have h4 := target_ok fit chk [0,2,3,5,6] 4 rfl
  change 9 ≤ lowerAt T [0,2,3,5,6] at h4
  have h5 := target_ok fit chk [0,2,3,5,7,8] 5 rfl
  change 17 ≤ lowerAt T [0,2,3,5,7,8] at h5
  have h6 := target_ok fit chk [0,2,4,5,6,7] 6 rfl
  change 17 ≤ lowerAt T [0,2,4,5,6,7] at h6
  have h7 := target_ok fit chk [0,2,4,5,8] 7 rfl
  change 17 ≤ lowerAt T [0,2,4,5,8] at h7
  have h8 := target_ok fit chk [1,2] 8 rfl
  change 9 ≤ lowerAt T [1,2] at h8
  have h9 := target_ok fit chk [3,4,6,8] 9 rfl
  change 9 ≤ lowerAt T [3,4,6,8] at h9
  have h10 := target_ok fit chk [3,4,7] 10 rfl
  change 9 ≤ lowerAt T [3,4,7] at h10
  have h11 := target_ok fit chk [6,7,8] 11 rfl
  change 9 ≤ lowerAt T [6,7,8] at h11
  have gen := HobbsExact.Template.case07 (unitCost T 0) (unitCost T 1) (unitCost T 2) (unitCost T 3) (unitCost T 4) (unitCost T 5) (unitCost T 6) (unitCost T 7) (unitCost T 8)
    (unit_pos fit 0 (by decide +kernel)) (unit_pos fit 1 (by decide +kernel)) (unit_pos fit 2 (by decide +kernel)) (unit_pos fit 3 (by decide +kernel)) (unit_pos fit 4 (by decide +kernel)) (unit_pos fit 5 (by decide +kernel)) (unit_pos fit 6 (by decide +kernel)) (unit_pos fit 7 (by decide +kernel)) (unit_pos fit 8 (by decide +kernel))
  have sum : lowerEdges T = unitCost T 0 + unitCost T 1 + unitCost T 2 + unitCost T 3 + unitCost T 4 + unitCost T 5 + unitCost T 6 + unitCost T 7 + unitCost T 8 := by
    rw [units_total fit]
    change lowerAt T [0,1,2,3,4,5,6,7,8] = _
    simp only [lowerAt,unitCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.add_assoc]
  have bound : 17*4 + 6*0 ≤ 3*(lowerEdges T + 1 - 4) := by
    rw [sum]
    simp only [lowerAt,unitCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.add_assoc] at gen h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ⊢
    exact gen h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  clear sum gen h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  omega

theorem safe08 : Safe d08 4 := by
  intro T A fit nd hm
  have chk : Known d08 := verified_cycles cert08
  have marks := marks_ok fit chk [] (by decide +kernel) nd hm
  change A.length ≤ 0 at marks
  have h0 := target_ok fit chk [0,1,3,5,6] 0 rfl
  change 9 ≤ lowerAt T [0,1,3,5,6] at h0
  have h1 := target_ok fit chk [0,1,3,5,7,8] 1 rfl
  change 17 ≤ lowerAt T [0,1,3,5,7,8] at h1
  have h2 := target_ok fit chk [0,1,4,5,6,7] 2 rfl
  change 17 ≤ lowerAt T [0,1,4,5,6,7] at h2
  have h3 := target_ok fit chk [0,1,4,5,8] 3 rfl
  change 17 ≤ lowerAt T [0,1,4,5,8] at h3
  have h4 := target_ok fit chk [0,2,3,5,6] 4 rfl
  change 9 ≤ lowerAt T [0,2,3,5,6] at h4
  have h5 := target_ok fit chk [0,2,3,5,7,8] 5 rfl
  change 17 ≤ lowerAt T [0,2,3,5,7,8] at h5
  have h6 := target_ok fit chk [0,2,4,5,6,7] 6 rfl
  change 17 ≤ lowerAt T [0,2,4,5,6,7] at h6
  have h7 := target_ok fit chk [0,2,4,5,8] 7 rfl
  change 17 ≤ lowerAt T [0,2,4,5,8] at h7
  have h8 := target_ok fit chk [1,2] 8 rfl
  change 9 ≤ lowerAt T [1,2] at h8
  have h9 := target_ok fit chk [3,4,6,8] 9 rfl
  change 17 ≤ lowerAt T [3,4,6,8] at h9
  have h10 := target_ok fit chk [3,4,7] 10 rfl
  change 9 ≤ lowerAt T [3,4,7] at h10
  have h11 := target_ok fit chk [6,7,8] 11 rfl
  change 9 ≤ lowerAt T [6,7,8] at h11
  have gen := HobbsExact.Template.case08 (unitCost T 0) (unitCost T 1) (unitCost T 2) (unitCost T 3) (unitCost T 4) (unitCost T 5) (unitCost T 6) (unitCost T 7) (unitCost T 8)
    (unit_pos fit 0 (by decide +kernel)) (unit_pos fit 1 (by decide +kernel)) (unit_pos fit 2 (by decide +kernel)) (unit_pos fit 3 (by decide +kernel)) (unit_pos fit 4 (by decide +kernel)) (unit_pos fit 5 (by decide +kernel)) (unit_pos fit 6 (by decide +kernel)) (unit_pos fit 7 (by decide +kernel)) (unit_pos fit 8 (by decide +kernel))
  have sum : lowerEdges T = unitCost T 0 + unitCost T 1 + unitCost T 2 + unitCost T 3 + unitCost T 4 + unitCost T 5 + unitCost T 6 + unitCost T 7 + unitCost T 8 := by
    rw [units_total fit]
    change lowerAt T [0,1,2,3,4,5,6,7,8] = _
    simp only [lowerAt,unitCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.add_assoc]
  have bound : 17*4 + 6*0 ≤ 3*(lowerEdges T + 1 - 4) := by
    rw [sum]
    simp only [lowerAt,unitCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.add_assoc] at gen h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ⊢
    exact gen h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  clear sum gen h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  omega

theorem safe09 : Safe d09 4 := by
  intro T A fit nd hm
  have chk : Known d09 := verified_cycles cert09
  have marks := marks_ok fit chk [] (by decide +kernel) nd hm
  change A.length ≤ 0 at marks
  have h0 := target_ok fit chk [0,1,3,5] 0 rfl
  change 9 ≤ lowerAt T [0,1,3,5] at h0
  have h1 := target_ok fit chk [0,1,3,6,7,8] 1 rfl
  change 17 ≤ lowerAt T [0,1,3,6,7,8] at h1
  have h2 := target_ok fit chk [0,1,4,5,6,8] 2 rfl
  change 17 ≤ lowerAt T [0,1,4,5,6,8] at h2
  have h3 := target_ok fit chk [0,1,4,7] 3 rfl
  change 9 ≤ lowerAt T [0,1,4,7] at h3
  have h4 := target_ok fit chk [0,2,3,5,7,8] 4 rfl
  change 17 ≤ lowerAt T [0,2,3,5,7,8] at h4
  have h5 := target_ok fit chk [0,2,3,6] 5 rfl
  change 9 ≤ lowerAt T [0,2,3,6] at h5
  have h6 := target_ok fit chk [0,2,4,5,6,7] 6 rfl
  change 17 ≤ lowerAt T [0,2,4,5,6,7] at h6
  have h7 := target_ok fit chk [0,2,4,8] 7 rfl
  change 9 ≤ lowerAt T [0,2,4,8] at h7
  have h8 := target_ok fit chk [1,2,3,4,5,8] 8 rfl
  change 17 ≤ lowerAt T [1,2,3,4,5,8] at h8
  have h9 := target_ok fit chk [1,2,3,4,6,7] 9 rfl
  change 17 ≤ lowerAt T [1,2,3,4,6,7] at h9
  have h10 := target_ok fit chk [1,2,5,6] 10 rfl
  change 9 ≤ lowerAt T [1,2,5,6] at h10
  have h11 := target_ok fit chk [1,2,7,8] 11 rfl
  change 9 ≤ lowerAt T [1,2,7,8] at h11
  have h12 := target_ok fit chk [3,4,5,7] 12 rfl
  change 17 ≤ lowerAt T [3,4,5,7] at h12
  have h13 := target_ok fit chk [3,4,6,8] 13 rfl
  change 17 ≤ lowerAt T [3,4,6,8] at h13
  have h14 := target_ok fit chk [5,6,7,8] 14 rfl
  change 17 ≤ lowerAt T [5,6,7,8] at h14
  have gen := HobbsExact.Template.case09 (unitCost T 0) (unitCost T 1) (unitCost T 2) (unitCost T 3) (unitCost T 4) (unitCost T 5) (unitCost T 6) (unitCost T 7) (unitCost T 8)
    (unit_pos fit 0 (by decide +kernel)) (unit_pos fit 1 (by decide +kernel)) (unit_pos fit 2 (by decide +kernel)) (unit_pos fit 3 (by decide +kernel)) (unit_pos fit 4 (by decide +kernel)) (unit_pos fit 5 (by decide +kernel)) (unit_pos fit 6 (by decide +kernel)) (unit_pos fit 7 (by decide +kernel)) (unit_pos fit 8 (by decide +kernel))
  have sum : lowerEdges T = unitCost T 0 + unitCost T 1 + unitCost T 2 + unitCost T 3 + unitCost T 4 + unitCost T 5 + unitCost T 6 + unitCost T 7 + unitCost T 8 := by
    rw [units_total fit]
    change lowerAt T [0,1,2,3,4,5,6,7,8] = _
    simp only [lowerAt,unitCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.add_assoc]
  have bound : 17*4 + 6*0 ≤ 3*(lowerEdges T + 1 - 4) := by
    rw [sum]
    simp only [lowerAt,unitCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.add_assoc] at gen h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 ⊢
    exact gen h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  clear sum gen h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  omega

theorem safe10 : Safe d10 5 := by
  intro T A fit nd hm
  have chk : Known d10 := verified_cycles cert10
  have marks := marks_ok fit chk [] (by decide +kernel) nd hm
  change A.length ≤ 0 at marks
  have h0 := target_ok fit chk [0,1] 0 rfl
  change 9 ≤ lowerAt T [0,1] at h0
  have h1 := target_ok fit chk [0,2,3,4,6] 1 rfl
  change 9 ≤ lowerAt T [0,2,3,4,6] at h1
  have h2 := target_ok fit chk [0,2,3,4,7,8,9,10] 2 rfl
  change 17 ≤ lowerAt T [0,2,3,4,7,8,9,10] at h2
  have h3 := target_ok fit chk [0,2,3,4,7,8,9,11] 3 rfl
  change 17 ≤ lowerAt T [0,2,3,4,7,8,9,11] at h3
  have h4 := target_ok fit chk [0,2,3,5,6,7] 4 rfl
  change 17 ≤ lowerAt T [0,2,3,5,6,7] at h4
  have h5 := target_ok fit chk [0,2,3,5,8,9,10] 5 rfl
  change 17 ≤ lowerAt T [0,2,3,5,8,9,10] at h5
  have h6 := target_ok fit chk [0,2,3,5,8,9,11] 6 rfl
  change 17 ≤ lowerAt T [0,2,3,5,8,9,11] at h6
  have h7 := target_ok fit chk [1,2,3,4,6] 7 rfl
  change 9 ≤ lowerAt T [1,2,3,4,6] at h7
  have h8 := target_ok fit chk [1,2,3,4,7,8,9,10] 8 rfl
  change 17 ≤ lowerAt T [1,2,3,4,7,8,9,10] at h8
  have h9 := target_ok fit chk [1,2,3,4,7,8,9,11] 9 rfl
  change 17 ≤ lowerAt T [1,2,3,4,7,8,9,11] at h9
  have h10 := target_ok fit chk [1,2,3,5,6,7] 10 rfl
  change 17 ≤ lowerAt T [1,2,3,5,6,7] at h10
  have h11 := target_ok fit chk [1,2,3,5,8,9,10] 11 rfl
  change 17 ≤ lowerAt T [1,2,3,5,8,9,10] at h11
  have h12 := target_ok fit chk [1,2,3,5,8,9,11] 12 rfl
  change 17 ≤ lowerAt T [1,2,3,5,8,9,11] at h12
  have h13 := target_ok fit chk [4,5,6,8,9,10] 13 rfl
  change 17 ≤ lowerAt T [4,5,6,8,9,10] at h13
  have h14 := target_ok fit chk [4,5,6,8,9,11] 14 rfl
  change 17 ≤ lowerAt T [4,5,6,8,9,11] at h14
  have h15 := target_ok fit chk [4,5,7] 15 rfl
  change 9 ≤ lowerAt T [4,5,7] at h15
  have h16 := target_ok fit chk [6,7,8,9,10] 16 rfl
  change 9 ≤ lowerAt T [6,7,8,9,10] at h16
  have h17 := target_ok fit chk [6,7,8,9,11] 17 rfl
  change 9 ≤ lowerAt T [6,7,8,9,11] at h17
  have h18 := target_ok fit chk [10,11] 18 rfl
  change 9 ≤ lowerAt T [10,11] at h18
  have gen := HobbsExact.Template.case10 (unitCost T 0) (unitCost T 1) (unitCost T 2) (unitCost T 3) (unitCost T 4) (unitCost T 5) (unitCost T 6) (unitCost T 7) (unitCost T 8) (unitCost T 9) (unitCost T 10) (unitCost T 11)
    (unit_pos fit 0 (by decide +kernel)) (unit_pos fit 1 (by decide +kernel)) (unit_pos fit 2 (by decide +kernel)) (unit_pos fit 3 (by decide +kernel)) (unit_pos fit 4 (by decide +kernel)) (unit_pos fit 5 (by decide +kernel)) (unit_pos fit 6 (by decide +kernel)) (unit_pos fit 7 (by decide +kernel)) (unit_pos fit 8 (by decide +kernel)) (unit_pos fit 9 (by decide +kernel)) (unit_pos fit 10 (by decide +kernel)) (unit_pos fit 11 (by decide +kernel))
  have sum : lowerEdges T = unitCost T 0 + unitCost T 1 + unitCost T 2 + unitCost T 3 + unitCost T 4 + unitCost T 5 + unitCost T 6 + unitCost T 7 + unitCost T 8 + unitCost T 9 + unitCost T 10 + unitCost T 11 := by
    rw [units_total fit]
    change lowerAt T [0,1,2,3,4,5,6,7,8,9,10,11] = _
    simp only [lowerAt,unitCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.add_assoc]
  have bound : 17*5 + 6*0 ≤ 3*(lowerEdges T + 1 - 5) := by
    rw [sum]
    simp only [lowerAt,unitCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.add_assoc] at gen h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 ⊢
    exact gen h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  clear sum gen h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  omega

theorem safe11 : Safe d11 6 := by
  intro T A fit nd hm
  have chk : Known d11 := verified_cycles cert11
  have marks := marks_ok fit chk [] (by decide +kernel) nd hm
  change A.length ≤ 0 at marks
  have h0 := target_ok fit chk [0,1,3,5,6,8,9,10] 0 rfl
  change 17 ≤ lowerAt T [0,1,3,5,6,8,9,10] at h0
  have h1 := target_ok fit chk [0,1,3,5,6,8,11,12,13] 1 rfl
  change 17 ≤ lowerAt T [0,1,3,5,6,8,11,12,13] at h1
  have h2 := target_ok fit chk [0,1,3,5,6,8,11,12,14] 2 rfl
  change 17 ≤ lowerAt T [0,1,3,5,6,8,11,12,14] at h2
  have h3 := target_ok fit chk [0,1,3,5,7,8,9,10] 3 rfl
  change 17 ≤ lowerAt T [0,1,3,5,7,8,9,10] at h3
  have h4 := target_ok fit chk [0,1,3,5,7,8,11,12,13] 4 rfl
  change 17 ≤ lowerAt T [0,1,3,5,7,8,11,12,13] at h4
  have h5 := target_ok fit chk [0,1,3,5,7,8,11,12,14] 5 rfl
  change 17 ≤ lowerAt T [0,1,3,5,7,8,11,12,14] at h5
  have h6 := target_ok fit chk [0,1,4,5,9] 6 rfl
  change 9 ≤ lowerAt T [0,1,4,5,9] at h6
  have h7 := target_ok fit chk [0,1,4,5,10,11,12,13] 7 rfl
  change 17 ≤ lowerAt T [0,1,4,5,10,11,12,13] at h7
  have h8 := target_ok fit chk [0,1,4,5,10,11,12,14] 8 rfl
  change 17 ≤ lowerAt T [0,1,4,5,10,11,12,14] at h8
  have h9 := target_ok fit chk [0,2,3,5,6,8,9,10] 9 rfl
  change 17 ≤ lowerAt T [0,2,3,5,6,8,9,10] at h9
  have h10 := target_ok fit chk [0,2,3,5,6,8,11,12,13] 10 rfl
  change 17 ≤ lowerAt T [0,2,3,5,6,8,11,12,13] at h10
  have h11 := target_ok fit chk [0,2,3,5,6,8,11,12,14] 11 rfl
  change 17 ≤ lowerAt T [0,2,3,5,6,8,11,12,14] at h11
  have h12 := target_ok fit chk [0,2,3,5,7,8,9,10] 12 rfl
  change 17 ≤ lowerAt T [0,2,3,5,7,8,9,10] at h12
  have h13 := target_ok fit chk [0,2,3,5,7,8,11,12,13] 13 rfl
  change 17 ≤ lowerAt T [0,2,3,5,7,8,11,12,13] at h13
  have h14 := target_ok fit chk [0,2,3,5,7,8,11,12,14] 14 rfl
  change 17 ≤ lowerAt T [0,2,3,5,7,8,11,12,14] at h14
  have h15 := target_ok fit chk [0,2,4,5,9] 15 rfl
  change 9 ≤ lowerAt T [0,2,4,5,9] at h15
  have h16 := target_ok fit chk [0,2,4,5,10,11,12,13] 16 rfl
  change 17 ≤ lowerAt T [0,2,4,5,10,11,12,13] at h16
  have h17 := target_ok fit chk [0,2,4,5,10,11,12,14] 17 rfl
  change 17 ≤ lowerAt T [0,2,4,5,10,11,12,14] at h17
  have h18 := target_ok fit chk [1,2] 18 rfl
  change 9 ≤ lowerAt T [1,2] at h18
  have h19 := target_ok fit chk [3,4,6,8,9,11,12,13] 19 rfl
  change 17 ≤ lowerAt T [3,4,6,8,9,11,12,13] at h19
  have h20 := target_ok fit chk [3,4,6,8,9,11,12,14] 20 rfl
  change 17 ≤ lowerAt T [3,4,6,8,9,11,12,14] at h20
  have h21 := target_ok fit chk [3,4,6,8,10] 21 rfl
  change 9 ≤ lowerAt T [3,4,6,8,10] at h21
  have h22 := target_ok fit chk [3,4,7,8,9,11,12,13] 22 rfl
  change 17 ≤ lowerAt T [3,4,7,8,9,11,12,13] at h22
  have h23 := target_ok fit chk [3,4,7,8,9,11,12,14] 23 rfl
  change 17 ≤ lowerAt T [3,4,7,8,9,11,12,14] at h23
  have h24 := target_ok fit chk [3,4,7,8,10] 24 rfl
  change 9 ≤ lowerAt T [3,4,7,8,10] at h24
  have h25 := target_ok fit chk [6,7] 25 rfl
  change 9 ≤ lowerAt T [6,7] at h25
  have h26 := target_ok fit chk [9,10,11,12,13] 26 rfl
  change 9 ≤ lowerAt T [9,10,11,12,13] at h26
  have h27 := target_ok fit chk [9,10,11,12,14] 27 rfl
  change 9 ≤ lowerAt T [9,10,11,12,14] at h27
  have h28 := target_ok fit chk [13,14] 28 rfl
  change 9 ≤ lowerAt T [13,14] at h28
  have gen := HobbsExact.Template.case11 (unitCost T 0) (unitCost T 1) (unitCost T 2) (unitCost T 3) (unitCost T 4) (unitCost T 5) (unitCost T 6) (unitCost T 7) (unitCost T 8) (unitCost T 9) (unitCost T 10) (unitCost T 11) (unitCost T 12) (unitCost T 13) (unitCost T 14)
    (unit_pos fit 0 (by decide +kernel)) (unit_pos fit 1 (by decide +kernel)) (unit_pos fit 2 (by decide +kernel)) (unit_pos fit 3 (by decide +kernel)) (unit_pos fit 4 (by decide +kernel)) (unit_pos fit 5 (by decide +kernel)) (unit_pos fit 6 (by decide +kernel)) (unit_pos fit 7 (by decide +kernel)) (unit_pos fit 8 (by decide +kernel)) (unit_pos fit 9 (by decide +kernel)) (unit_pos fit 10 (by decide +kernel)) (unit_pos fit 11 (by decide +kernel)) (unit_pos fit 12 (by decide +kernel)) (unit_pos fit 13 (by decide +kernel)) (unit_pos fit 14 (by decide +kernel))
  have sum : lowerEdges T = unitCost T 0 + unitCost T 1 + unitCost T 2 + unitCost T 3 + unitCost T 4 + unitCost T 5 + unitCost T 6 + unitCost T 7 + unitCost T 8 + unitCost T 9 + unitCost T 10 + unitCost T 11 + unitCost T 12 + unitCost T 13 + unitCost T 14 := by
    rw [units_total fit]
    change lowerAt T [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] = _
    simp only [lowerAt,unitCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.add_assoc]
  have bound : 17*6 + 6*0 ≤ 3*(lowerEdges T + 1 - 6) := by
    rw [sum]
    simp only [lowerAt,unitCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.add_assoc] at gen h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 ⊢
    exact gen h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28
  clear sum gen h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28
  omega

theorem recognized_safe {r : Nat} {T : Table} (h : Recognized (2*r-2) T)
    (A : List Nat) (nd : A.Nodup) (hm : ∀ i ∈ A, Eligible T i) :
    17*r + 6*A.length + 3*r ≤ 3*(lowerEdges T+1) := by
  obtain ⟨D,hD,n,U,fit,⟨rel⟩⟩ := h
  have safe : Safe D r := by
    simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at hD
    rcases hD with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change 6 = _ at n
      rw [show r = 2 by omega]
      exact safe00
    · change 6 = _ at n
      rw [show r = 2 by omega]
      exact safe01
    · change 12 = _ at n
      rw [show r = 3 by omega]
      exact safe02
    · change 12 = _ at n
      rw [show r = 3 by omega]
      exact safe03
    · change 12 = _ at n
      rw [show r = 3 by omega]
      exact safe04
    · change 12 = _ at n
      rw [show r = 3 by omega]
      exact safe05
    · change 18 = _ at n
      rw [show r = 4 by omega]
      exact safe06
    · change 18 = _ at n
      rw [show r = 4 by omega]
      exact safe07
    · change 18 = _ at n
      rw [show r = 4 by omega]
      exact safe08
    · change 18 = _ at n
      rw [show r = 4 by omega]
      exact safe09
    · change 24 = _ at n
      rw [show r = 5 by omega]
      exact safe10
    · change 30 = _ at n
      rw [show r = 6 by omega]
      exact safe11

  have distinct := Renaming.nodup rel.inverse.eperm nd (fun i hi => (hm _ hi).1)
  have h := safe fit distinct (by
    intro i hi
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp hi
    exact rel.inverse.eligible (hm _ m))
  rw [List.length_map] at h
  rw [rel.lower_edges]
  exact h

#print axioms recognized_safe

end Hobbs.MiddleGraph
