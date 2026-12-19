import N18.Triple.Frames5

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

private theorem rows5_7_1_0 : testAt law f5_7 high5 f5_7.right (0,0,17884790) = true := by
  unfold testAt
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  decide +kernel

private theorem rows5_7_1_1 : testAt law f5_7 high5 f5_7.right (0,17884790,0) = true := by
  unfold testAt
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  decide +kernel

private theorem rows5_7_1_2 : testAt law f5_7 high5 f5_7.right (17884790,0,0) = true := by
  unfold testAt
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  decide +kernel

theorem rows5_7_1 : Tested law f5_7 high5 f5_7.right := by
  refine tested [(0,0,17884790), (0,17884790,0), (17884790,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows5_7_1_0,rows5_7_1_1,rows5_7_1_2⟩

private theorem rows5_8_0_0 : testAt law f5_8 low5 f5_8.left (0,0,20210041) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows5_8_0_1 : testAt law f5_8 low5 f5_8.left (0,20210041,0) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows5_8_0_2 : testAt law f5_8 low5 f5_8.left (20210041,0,0) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

theorem rows5_8_0 : Tested law f5_8 low5 f5_8.left := by
  refine tested [(0,0,20210041), (0,20210041,0), (20210041,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows5_8_0_0,rows5_8_0_1,rows5_8_0_2⟩

private theorem rows5_8_1_0 : testAt law f5_8 high5 f5_8.right (0,0,20210041) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows5_8_1_1 : testAt law f5_8 high5 f5_8.right (0,20210041,0) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows5_8_1_2 : testAt law f5_8 high5 f5_8.right (20210041,0,0) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

theorem rows5_8_1 : Tested law f5_8 high5 f5_8.right := by
  refine tested [(0,0,20210041), (0,20210041,0), (20210041,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows5_8_1_0,rows5_8_1_1,rows5_8_1_2⟩

private theorem rows5_9_0_0 : testAt law f5_9 low5 f5_9.left (0,0,23998492) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

private theorem rows5_9_0_1 : testAt law f5_9 low5 f5_9.left (0,23998492,0) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

private theorem rows5_9_0_2 : testAt law f5_9 low5 f5_9.left (23998492,0,0) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

theorem rows5_9_0 : Tested law f5_9 low5 f5_9.left := by
  refine tested [(0,0,23998492), (0,23998492,0), (23998492,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows5_9_0_0,rows5_9_0_1,rows5_9_0_2⟩

private theorem rows5_9_1_0 : testAt law f5_9 high5 f5_9.right (0,0,23998492) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

private theorem rows5_9_1_1 : testAt law f5_9 high5 f5_9.right (0,23998492,0) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

private theorem rows5_9_1_2 : testAt law f5_9 high5 f5_9.right (23998492,0,0) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

theorem rows5_9_1 : Tested law f5_9 high5 f5_9.right := by
  refine tested [(0,0,23998492), (0,23998492,0), (23998492,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows5_9_1_0,rows5_9_1_1,rows5_9_1_2⟩

private theorem rows5_10_0_0 : testAt law f5_10 low5 f5_10.left (0,0,29826597) = true := by
  unfold testAt
  refine splitRows 19 (by decide +kernel) ?_
  decide +kernel

private theorem rows5_10_0_1 : testAt law f5_10 low5 f5_10.left (0,29826597,0) = true := by
  unfold testAt
  refine splitRows 19 (by decide +kernel) ?_
  decide +kernel

private theorem rows5_10_0_2 : testAt law f5_10 low5 f5_10.left (29826597,0,0) = true := by
  unfold testAt
  refine splitRows 19 (by decide +kernel) ?_
  decide +kernel

theorem rows5_10_0 : Tested law f5_10 low5 f5_10.left := by
  refine tested [(0,0,29826597), (0,29826597,0), (29826597,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows5_10_0_0,rows5_10_0_1,rows5_10_0_2⟩

private theorem rows5_10_1_0 : testAt law f5_10 high5 f5_10.right (0,0,29826597) = true := by
  unfold testAt
  refine splitRows 19 (by decide +kernel) ?_
  decide +kernel

private theorem rows5_10_1_1 : testAt law f5_10 high5 f5_10.right (0,29826597,0) = true := by
  unfold testAt
  refine splitRows 19 (by decide +kernel) ?_
  decide +kernel

private theorem rows5_10_1_2 : testAt law f5_10 high5 f5_10.right (29826597,0,0) = true := by
  unfold testAt
  refine splitRows 19 (by decide +kernel) ?_
  decide +kernel

theorem rows5_10_1 : Tested law f5_10 high5 f5_10.right := by
  refine tested [(0,0,29826597), (0,29826597,0), (29826597,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows5_10_1_0,rows5_10_1_1,rows5_10_1_2⟩

theorem rows5_11_0 : Tested law f5_11 low5 f5_11.left := by
  refine tested [(0,0,41060376), (0,41060376,0), (41060376,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows5_11_1 : Tested law f5_11 high5 f5_11.right := by
  refine tested [(0,0,41060376), (0,41060376,0), (41060376,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows5_12_0 : Tested law f5_12 low5 f5_12.left := by
  refine tested [(0,0,62216679), (0,62216679,0), (62216679,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows5_12_1 : Tested law f5_12 high5 f5_12.right := by
  refine tested [(0,0,62216679), (0,62216679,0), (62216679,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows5_13_0 : Tested law f5_13 low5 f5_13.left := by
  refine tested [(0,0,80000000), (0,80000000,0), (80000000,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows5_13_1 : Tested law f5_13 high5 f5_13.right := by
  refine tested [(0,0,80000000), (0,80000000,0), (80000000,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows5_14_0 : Tested law f5_14 low5 f5_14.left := by
  refine tested [(0,0,101631435), (0,101631435,0), (80000000,0,21631435), (80000000,21631435,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_14_1 : Tested law f5_14 high5 f5_14.right := by
  refine tested [(0,0,101631435), (0,101631435,0), (80000000,0,21631435), (80000000,21631435,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_15_0 : Tested law f5_15 low5 f5_15.left := by
  refine tested [(0,0,115364833), (0,115364833,0), (80000000,0,35364833), (80000000,35364833,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_15_1 : Tested law f5_15 high5 f5_15.right := by
  refine tested [(0,0,115364833), (0,115364833,0), (80000000,0,35364833), (80000000,35364833,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_16_0 : Tested law f5_16 low5 f5_16.left := by
  refine tested [(0,0,126625991), (0,126625991,0), (80000000,0,46625991), (80000000,46625991,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_16_1 : Tested law f5_16 high5 f5_16.right := by
  refine tested [(0,0,126625991), (0,126625991,0), (80000000,0,46625991), (80000000,46625991,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel


end
end N18.Triple
