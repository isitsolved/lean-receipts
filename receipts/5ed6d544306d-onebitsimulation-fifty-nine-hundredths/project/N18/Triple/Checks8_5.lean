import N18.Triple.Frames8

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

private theorem rows8_5_0_0 : testAt law f8_5 low8 f8_5.left (0,0,16141933) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows8_5_0_1 : testAt law f8_5 low8 f8_5.left (0,16141933,0) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows8_5_0_2 : testAt law f8_5 low8 f8_5.left (16141933,0,0) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

theorem rows8_5_0 : Tested law f8_5 low8 f8_5.left := by
  refine tested [(0,0,16141933), (0,16141933,0), (16141933,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows8_5_0_0,rows8_5_0_1,rows8_5_0_2⟩

private theorem rows8_5_1_0 : testAt law f8_5 high8 f8_5.right (0,0,16141933) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows8_5_1_1 : testAt law f8_5 high8 f8_5.right (0,16141933,0) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows8_5_1_2 : testAt law f8_5 high8 f8_5.right (16141933,0,0) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

theorem rows8_5_1 : Tested law f8_5 high8 f8_5.right := by
  refine tested [(0,0,16141933), (0,16141933,0), (16141933,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows8_5_1_0,rows8_5_1_1,rows8_5_1_2⟩

private theorem rows8_6_0_0 : testAt law f8_6 low8 f8_6.left (0,0,19181994) = true := by
  unfold testAt
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  decide +kernel

private theorem rows8_6_0_1 : testAt law f8_6 low8 f8_6.left (0,19181994,0) = true := by
  unfold testAt
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  decide +kernel

private theorem rows8_6_0_2 : testAt law f8_6 low8 f8_6.left (19181994,0,0) = true := by
  unfold testAt
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  decide +kernel

theorem rows8_6_0 : Tested law f8_6 low8 f8_6.left := by
  refine tested [(0,0,19181994), (0,19181994,0), (19181994,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows8_6_0_0,rows8_6_0_1,rows8_6_0_2⟩

private theorem rows8_6_1_0 : testAt law f8_6 high8 f8_6.right (0,0,19181994) = true := by
  unfold testAt
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  decide +kernel

private theorem rows8_6_1_1 : testAt law f8_6 high8 f8_6.right (0,19181994,0) = true := by
  unfold testAt
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  decide +kernel

private theorem rows8_6_1_2 : testAt law f8_6 high8 f8_6.right (19181994,0,0) = true := by
  unfold testAt
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  decide +kernel

theorem rows8_6_1 : Tested law f8_6 high8 f8_6.right := by
  refine tested [(0,0,19181994), (0,19181994,0), (19181994,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows8_6_1_0,rows8_6_1_1,rows8_6_1_2⟩

private theorem rows8_7_0_0 : testAt law f8_7 low8 f8_7.left (0,0,22454684) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

private theorem rows8_7_0_1 : testAt law f8_7 low8 f8_7.left (0,22454684,0) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

private theorem rows8_7_0_2 : testAt law f8_7 low8 f8_7.left (22454684,0,0) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

theorem rows8_7_0 : Tested law f8_7 low8 f8_7.left := by
  refine tested [(0,0,22454684), (0,22454684,0), (22454684,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows8_7_0_0,rows8_7_0_1,rows8_7_0_2⟩

private theorem rows8_7_1_0 : testAt law f8_7 high8 f8_7.right (0,0,22454684) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

private theorem rows8_7_1_1 : testAt law f8_7 high8 f8_7.right (0,22454684,0) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

private theorem rows8_7_1_2 : testAt law f8_7 high8 f8_7.right (22454684,0,0) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

theorem rows8_7_1 : Tested law f8_7 high8 f8_7.right := by
  refine tested [(0,0,22454684), (0,22454684,0), (22454684,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows8_7_1_0,rows8_7_1_1,rows8_7_1_2⟩

private theorem rows8_8_0_0 : testAt law f8_8 low8 f8_8.left (0,0,27768726) = true := by
  unfold testAt
  refine splitRows 17 (by decide +kernel) ?_
  decide +kernel

private theorem rows8_8_0_1 : testAt law f8_8 low8 f8_8.left (0,27768726,0) = true := by
  unfold testAt
  refine splitRows 17 (by decide +kernel) ?_
  decide +kernel

private theorem rows8_8_0_2 : testAt law f8_8 low8 f8_8.left (27768726,0,0) = true := by
  unfold testAt
  refine splitRows 17 (by decide +kernel) ?_
  decide +kernel

theorem rows8_8_0 : Tested law f8_8 low8 f8_8.left := by
  refine tested [(0,0,27768726), (0,27768726,0), (27768726,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows8_8_0_0,rows8_8_0_1,rows8_8_0_2⟩

private theorem rows8_8_1_0 : testAt law f8_8 high8 f8_8.right (0,0,27768726) = true := by
  unfold testAt
  refine splitRows 17 (by decide +kernel) ?_
  decide +kernel

private theorem rows8_8_1_1 : testAt law f8_8 high8 f8_8.right (0,27768726,0) = true := by
  unfold testAt
  refine splitRows 17 (by decide +kernel) ?_
  decide +kernel

private theorem rows8_8_1_2 : testAt law f8_8 high8 f8_8.right (27768726,0,0) = true := by
  unfold testAt
  refine splitRows 17 (by decide +kernel) ?_
  decide +kernel

theorem rows8_8_1 : Tested law f8_8 high8 f8_8.right := by
  refine tested [(0,0,27768726), (0,27768726,0), (27768726,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows8_8_1_0,rows8_8_1_1,rows8_8_1_2⟩

theorem rows8_9_0 : Tested law f8_9 low8 f8_9.left := by
  refine tested [(0,0,36115303), (0,36115303,0), (36115303,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel


end
end N18.Triple
