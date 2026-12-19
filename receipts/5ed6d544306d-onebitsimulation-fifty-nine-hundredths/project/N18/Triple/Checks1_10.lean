import N18.Triple.Frames1

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

private theorem rows1_6_0_0 : testAt law f1_6 low1 f1_6.left (0,0,15191548) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_6_0_1 : testAt law f1_6 low1 f1_6.left (0,15191548,0) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_6_0_2 : testAt law f1_6 low1 f1_6.left (15191548,0,0) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

theorem rows1_6_0 : Tested law f1_6 low1 f1_6.left := by
  refine tested [(0,0,15191548), (0,15191548,0), (15191548,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_6_0_0,rows1_6_0_1,rows1_6_0_2⟩

private theorem rows1_6_1_0 : testAt law f1_6 high1 f1_6.right (0,0,15191548) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_6_1_1 : testAt law f1_6 high1 f1_6.right (0,15191548,0) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_6_1_2 : testAt law f1_6 high1 f1_6.right (15191548,0,0) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

theorem rows1_6_1 : Tested law f1_6 high1 f1_6.right := by
  refine tested [(0,0,15191548), (0,15191548,0), (15191548,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_6_1_0,rows1_6_1_1,rows1_6_1_2⟩

private theorem rows1_7_0_0 : testAt law f1_7 low1 f1_7.left (0,0,19221308) = true := by
  unfold testAt
  refine splitRows 14 (by decide +kernel) ?_
  refine splitRows 14 (by decide +kernel) ?_
  refine splitRows 14 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_7_0_1 : testAt law f1_7 low1 f1_7.left (0,19221308,0) = true := by
  unfold testAt
  refine splitRows 14 (by decide +kernel) ?_
  refine splitRows 14 (by decide +kernel) ?_
  refine splitRows 14 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_7_0_2 : testAt law f1_7 low1 f1_7.left (19221308,0,0) = true := by
  unfold testAt
  refine splitRows 14 (by decide +kernel) ?_
  refine splitRows 14 (by decide +kernel) ?_
  refine splitRows 14 (by decide +kernel) ?_
  decide +kernel

theorem rows1_7_0 : Tested law f1_7 low1 f1_7.left := by
  refine tested [(0,0,19221308), (0,19221308,0), (19221308,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_7_0_0,rows1_7_0_1,rows1_7_0_2⟩

private theorem rows1_7_1_0 : testAt law f1_7 high1 f1_7.right (0,0,19221308) = true := by
  unfold testAt
  refine splitRows 14 (by decide +kernel) ?_
  refine splitRows 14 (by decide +kernel) ?_
  refine splitRows 14 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_7_1_1 : testAt law f1_7 high1 f1_7.right (0,19221308,0) = true := by
  unfold testAt
  refine splitRows 14 (by decide +kernel) ?_
  refine splitRows 14 (by decide +kernel) ?_
  refine splitRows 14 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_7_1_2 : testAt law f1_7 high1 f1_7.right (19221308,0,0) = true := by
  unfold testAt
  refine splitRows 14 (by decide +kernel) ?_
  refine splitRows 14 (by decide +kernel) ?_
  refine splitRows 14 (by decide +kernel) ?_
  decide +kernel

theorem rows1_7_1 : Tested law f1_7 high1 f1_7.right := by
  refine tested [(0,0,19221308), (0,19221308,0), (19221308,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_7_1_0,rows1_7_1_1,rows1_7_1_2⟩

private theorem rows1_8_0_0 : testAt law f1_8 low1 f1_8.left (0,0,26743391) = true := by
  unfold testAt
  refine splitRows 26 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_8_0_1 : testAt law f1_8 low1 f1_8.left (0,26743391,0) = true := by
  unfold testAt
  refine splitRows 26 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_8_0_2 : testAt law f1_8 low1 f1_8.left (26743391,0,0) = true := by
  unfold testAt
  refine splitRows 26 (by decide +kernel) ?_
  decide +kernel

theorem rows1_8_0 : Tested law f1_8 low1 f1_8.left := by
  refine tested [(0,0,26743391), (0,26743391,0), (26743391,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_8_0_0,rows1_8_0_1,rows1_8_0_2⟩

private theorem rows1_8_1_0 : testAt law f1_8 high1 f1_8.right (0,0,26743391) = true := by
  unfold testAt
  refine splitRows 26 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_8_1_1 : testAt law f1_8 high1 f1_8.right (0,26743391,0) = true := by
  unfold testAt
  refine splitRows 26 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_8_1_2 : testAt law f1_8 high1 f1_8.right (26743391,0,0) = true := by
  unfold testAt
  refine splitRows 26 (by decide +kernel) ?_
  decide +kernel

theorem rows1_8_1 : Tested law f1_8 high1 f1_8.right := by
  refine tested [(0,0,26743391), (0,26743391,0), (26743391,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_8_1_0,rows1_8_1_1,rows1_8_1_2⟩

theorem rows1_9_0 : Tested law f1_9 low1 f1_9.left := by
  refine tested [(0,0,41905159), (0,41905159,0), (41905159,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows1_9_1 : Tested law f1_9 high1 f1_9.right := by
  refine tested [(0,0,41905159), (0,41905159,0), (41905159,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows1_10_0 : Tested law f1_10 low1 f1_10.left := by
  refine tested [(0,0,65648151), (0,65648151,0), (65648151,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows1_10_1 : Tested law f1_10 high1 f1_10.right := by
  refine tested [(0,0,65648151), (0,65648151,0), (65648151,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows1_11_0 : Tested law f1_11 low1 f1_11.left := by
  refine tested [(0,0,80000000), (0,80000000,0), (80000000,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows1_11_1 : Tested law f1_11 high1 f1_11.right := by
  refine tested [(0,0,80000000), (0,80000000,0), (80000000,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows1_12_0 : Tested law f1_12 low1 f1_12.left := by
  refine tested [(0,0,136818247), (0,136818247,0), (80000000,0,56818247), (80000000,56818247,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows1_12_1 : Tested law f1_12 high1 f1_12.right := by
  refine tested [(0,0,136818247), (0,136818247,0), (80000000,0,56818247), (80000000,56818247,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows1_13_0 : Tested law f1_13 low1 f1_13.left := by
  refine tested [(0,0,160000000), (0,160000000,0), (80000000,0,80000000), (80000000,80000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows1_13_1 : Tested law f1_13 high1 f1_13.right := by
  refine tested [(0,0,160000000), (0,160000000,0), (80000000,0,80000000), (80000000,80000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows1_14_0 : Tested law f1_14 low1 f1_14.left := by
  refine tested [(0,0,240000000), (0,160000000,80000000), (80000000,0,160000000), (80000000,160000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows1_14_1 : Tested law f1_14 high1 f1_14.right := by
  refine tested [(0,0,240000000), (0,160000000,80000000), (80000000,0,160000000), (80000000,160000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel


end
end N18.Triple
