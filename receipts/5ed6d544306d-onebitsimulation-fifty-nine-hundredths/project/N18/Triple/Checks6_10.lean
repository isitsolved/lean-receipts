import N18.Triple.Frames6

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

private theorem rows6_7_0_0 : testAt law f6_7 low6 f6_7.left (0,0,17357788) = true := by
  unfold testAt
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  decide +kernel

private theorem rows6_7_0_1 : testAt law f6_7 low6 f6_7.left (0,17357788,0) = true := by
  unfold testAt
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  decide +kernel

private theorem rows6_7_0_2 : testAt law f6_7 low6 f6_7.left (17357788,0,0) = true := by
  unfold testAt
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  decide +kernel

theorem rows6_7_0 : Tested law f6_7 low6 f6_7.left := by
  refine tested [(0,0,17357788), (0,17357788,0), (17357788,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows6_7_0_0,rows6_7_0_1,rows6_7_0_2⟩

private theorem rows6_7_1_0 : testAt law f6_7 high6 f6_7.right (0,0,17357788) = true := by
  unfold testAt
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  decide +kernel

private theorem rows6_7_1_1 : testAt law f6_7 high6 f6_7.right (0,17357788,0) = true := by
  unfold testAt
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  decide +kernel

private theorem rows6_7_1_2 : testAt law f6_7 high6 f6_7.right (17357788,0,0) = true := by
  unfold testAt
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  decide +kernel

theorem rows6_7_1 : Tested law f6_7 high6 f6_7.right := by
  refine tested [(0,0,17357788), (0,17357788,0), (17357788,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows6_7_1_0,rows6_7_1_1,rows6_7_1_2⟩

private theorem rows6_8_0_0 : testAt law f6_8 low6 f6_8.left (0,0,19945968) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows6_8_0_1 : testAt law f6_8 low6 f6_8.left (0,19945968,0) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows6_8_0_2 : testAt law f6_8 low6 f6_8.left (19945968,0,0) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

theorem rows6_8_0 : Tested law f6_8 low6 f6_8.left := by
  refine tested [(0,0,19945968), (0,19945968,0), (19945968,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows6_8_0_0,rows6_8_0_1,rows6_8_0_2⟩

private theorem rows6_8_1_0 : testAt law f6_8 high6 f6_8.right (0,0,19945968) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows6_8_1_1 : testAt law f6_8 high6 f6_8.right (0,19945968,0) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows6_8_1_2 : testAt law f6_8 high6 f6_8.right (19945968,0,0) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

theorem rows6_8_1 : Tested law f6_8 high6 f6_8.right := by
  refine tested [(0,0,19945968), (0,19945968,0), (19945968,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows6_8_1_0,rows6_8_1_1,rows6_8_1_2⟩

private theorem rows6_9_0_0 : testAt law f6_9 low6 f6_9.left (0,0,23160136) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

private theorem rows6_9_0_1 : testAt law f6_9 low6 f6_9.left (0,23160136,0) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

private theorem rows6_9_0_2 : testAt law f6_9 low6 f6_9.left (23160136,0,0) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

theorem rows6_9_0 : Tested law f6_9 low6 f6_9.left := by
  refine tested [(0,0,23160136), (0,23160136,0), (23160136,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows6_9_0_0,rows6_9_0_1,rows6_9_0_2⟩

private theorem rows6_9_1_0 : testAt law f6_9 high6 f6_9.right (0,0,23160136) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

private theorem rows6_9_1_1 : testAt law f6_9 high6 f6_9.right (0,23160136,0) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

private theorem rows6_9_1_2 : testAt law f6_9 high6 f6_9.right (23160136,0,0) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

theorem rows6_9_1 : Tested law f6_9 high6 f6_9.right := by
  refine tested [(0,0,23160136), (0,23160136,0), (23160136,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows6_9_1_0,rows6_9_1_1,rows6_9_1_2⟩

private theorem rows6_10_0_0 : testAt law f6_10 low6 f6_10.left (0,0,28406942) = true := by
  unfold testAt
  refine splitRows 17 (by decide +kernel) ?_
  decide +kernel

private theorem rows6_10_0_1 : testAt law f6_10 low6 f6_10.left (0,28406942,0) = true := by
  unfold testAt
  refine splitRows 17 (by decide +kernel) ?_
  decide +kernel

private theorem rows6_10_0_2 : testAt law f6_10 low6 f6_10.left (28406942,0,0) = true := by
  unfold testAt
  refine splitRows 17 (by decide +kernel) ?_
  decide +kernel

theorem rows6_10_0 : Tested law f6_10 low6 f6_10.left := by
  refine tested [(0,0,28406942), (0,28406942,0), (28406942,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows6_10_0_0,rows6_10_0_1,rows6_10_0_2⟩

private theorem rows6_10_1_0 : testAt law f6_10 high6 f6_10.right (0,0,28406942) = true := by
  unfold testAt
  refine splitRows 17 (by decide +kernel) ?_
  decide +kernel

private theorem rows6_10_1_1 : testAt law f6_10 high6 f6_10.right (0,28406942,0) = true := by
  unfold testAt
  refine splitRows 17 (by decide +kernel) ?_
  decide +kernel

private theorem rows6_10_1_2 : testAt law f6_10 high6 f6_10.right (28406942,0,0) = true := by
  unfold testAt
  refine splitRows 17 (by decide +kernel) ?_
  decide +kernel

theorem rows6_10_1 : Tested law f6_10 high6 f6_10.right := by
  refine tested [(0,0,28406942), (0,28406942,0), (28406942,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows6_10_1_0,rows6_10_1_1,rows6_10_1_2⟩


end
end N18.Triple
