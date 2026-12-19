import N18.Triple.Frames4

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

private theorem rows4_4_1_0 : testAt law f4_4 high4 f4_4.right (0,0,11892866) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows4_4_1_1 : testAt law f4_4 high4 f4_4.right (0,11892866,0) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows4_4_1_2 : testAt law f4_4 high4 f4_4.right (11892866,0,0) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

theorem rows4_4_1 : Tested law f4_4 high4 f4_4.right := by
  refine tested [(0,0,11892866), (0,11892866,0), (11892866,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows4_4_1_0,rows4_4_1_1,rows4_4_1_2⟩

private theorem rows4_5_0_0 : testAt law f4_5 low4 f4_5.left (0,0,15867767) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows4_5_0_1 : testAt law f4_5 low4 f4_5.left (0,15867767,0) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows4_5_0_2 : testAt law f4_5 low4 f4_5.left (15867767,0,0) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

theorem rows4_5_0 : Tested law f4_5 low4 f4_5.left := by
  refine tested [(0,0,15867767), (0,15867767,0), (15867767,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows4_5_0_0,rows4_5_0_1,rows4_5_0_2⟩

private theorem rows4_5_1_0 : testAt law f4_5 high4 f4_5.right (0,0,15867767) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows4_5_1_1 : testAt law f4_5 high4 f4_5.right (0,15867767,0) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows4_5_1_2 : testAt law f4_5 high4 f4_5.right (15867767,0,0) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

theorem rows4_5_1 : Tested law f4_5 high4 f4_5.right := by
  refine tested [(0,0,15867767), (0,15867767,0), (15867767,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows4_5_1_0,rows4_5_1_1,rows4_5_1_2⟩

private theorem rows4_6_0_0 : testAt law f4_6 low4 f4_6.left (0,0,21078271) = true := by
  unfold testAt
  refine splitRows 18 (by decide +kernel) ?_
  refine splitRows 18 (by decide +kernel) ?_
  decide +kernel

private theorem rows4_6_0_1 : testAt law f4_6 low4 f4_6.left (0,21078271,0) = true := by
  unfold testAt
  refine splitRows 18 (by decide +kernel) ?_
  refine splitRows 18 (by decide +kernel) ?_
  decide +kernel

private theorem rows4_6_0_2 : testAt law f4_6 low4 f4_6.left (21078271,0,0) = true := by
  unfold testAt
  refine splitRows 18 (by decide +kernel) ?_
  refine splitRows 18 (by decide +kernel) ?_
  decide +kernel

theorem rows4_6_0 : Tested law f4_6 low4 f4_6.left := by
  refine tested [(0,0,21078271), (0,21078271,0), (21078271,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows4_6_0_0,rows4_6_0_1,rows4_6_0_2⟩

private theorem rows4_6_1_0 : testAt law f4_6 high4 f4_6.right (0,0,21078271) = true := by
  unfold testAt
  refine splitRows 18 (by decide +kernel) ?_
  refine splitRows 18 (by decide +kernel) ?_
  decide +kernel

private theorem rows4_6_1_1 : testAt law f4_6 high4 f4_6.right (0,21078271,0) = true := by
  unfold testAt
  refine splitRows 18 (by decide +kernel) ?_
  refine splitRows 18 (by decide +kernel) ?_
  decide +kernel

private theorem rows4_6_1_2 : testAt law f4_6 high4 f4_6.right (21078271,0,0) = true := by
  unfold testAt
  refine splitRows 18 (by decide +kernel) ?_
  refine splitRows 18 (by decide +kernel) ?_
  decide +kernel

theorem rows4_6_1 : Tested law f4_6 high4 f4_6.right := by
  refine tested [(0,0,21078271), (0,21078271,0), (21078271,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows4_6_1_0,rows4_6_1_1,rows4_6_1_2⟩

theorem rows4_7_0 : Tested law f4_7 low4 f4_7.left := by
  refine tested [(0,0,30590754), (0,30590754,0), (30590754,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows4_7_1 : Tested law f4_7 high4 f4_7.right := by
  refine tested [(0,0,30590754), (0,30590754,0), (30590754,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows4_8_0 : Tested law f4_8 low4 f4_8.left := by
  refine tested [(0,0,50114563), (0,50114563,0), (50114563,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows4_8_1 : Tested law f4_8 high4 f4_8.right := by
  refine tested [(0,0,50114563), (0,50114563,0), (50114563,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows4_9_0 : Tested law f4_9 low4 f4_9.left := by
  refine tested [(0,0,80000000), (0,80000000,0), (80000000,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows4_9_1 : Tested law f4_9 high4 f4_9.right := by
  refine tested [(0,0,80000000), (0,80000000,0), (80000000,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel


end
end N18.Triple
