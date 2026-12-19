import N18.Triple.Frames7

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

private theorem rows7_6_1_0 : testAt law f7_6 high7 f7_6.right (0,0,15734400) = true := by
  unfold testAt
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  decide +kernel

private theorem rows7_6_1_1 : testAt law f7_6 high7 f7_6.right (0,15734400,0) = true := by
  unfold testAt
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  decide +kernel

private theorem rows7_6_1_2 : testAt law f7_6 high7 f7_6.right (15734400,0,0) = true := by
  unfold testAt
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  decide +kernel

theorem rows7_6_1 : Tested law f7_6 high7 f7_6.right := by
  refine tested [(0,0,15734400), (0,15734400,0), (15734400,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows7_6_1_0,rows7_6_1_1,rows7_6_1_2⟩

private theorem rows7_7_0_0 : testAt law f7_7 low7 f7_7.left (0,0,18222841) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows7_7_0_1 : testAt law f7_7 low7 f7_7.left (0,18222841,0) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows7_7_0_2 : testAt law f7_7 low7 f7_7.left (18222841,0,0) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

theorem rows7_7_0 : Tested law f7_7 low7 f7_7.left := by
  refine tested [(0,0,18222841), (0,18222841,0), (18222841,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows7_7_0_0,rows7_7_0_1,rows7_7_0_2⟩

private theorem rows7_7_1_0 : testAt law f7_7 high7 f7_7.right (0,0,18222841) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows7_7_1_1 : testAt law f7_7 high7 f7_7.right (0,18222841,0) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows7_7_1_2 : testAt law f7_7 high7 f7_7.right (18222841,0,0) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

theorem rows7_7_1 : Tested law f7_7 high7 f7_7.right := by
  refine tested [(0,0,18222841), (0,18222841,0), (18222841,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows7_7_1_0,rows7_7_1_1,rows7_7_1_2⟩

private theorem rows7_8_0_0 : testAt law f7_8 low7 f7_8.left (0,0,21244792) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  refine splitRows 10 (by decide +kernel) ?_
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows7_8_0_1 : testAt law f7_8 low7 f7_8.left (0,21244792,0) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  refine splitRows 10 (by decide +kernel) ?_
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows7_8_0_2 : testAt law f7_8 low7 f7_8.left (21244792,0,0) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  refine splitRows 10 (by decide +kernel) ?_
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

theorem rows7_8_0 : Tested law f7_8 low7 f7_8.left := by
  refine tested [(0,0,21244792), (0,21244792,0), (21244792,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows7_8_0_0,rows7_8_0_1,rows7_8_0_2⟩

private theorem rows7_8_1_0 : testAt law f7_8 high7 f7_8.right (0,0,21244792) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  refine splitRows 10 (by decide +kernel) ?_
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows7_8_1_1 : testAt law f7_8 high7 f7_8.right (0,21244792,0) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  refine splitRows 10 (by decide +kernel) ?_
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows7_8_1_2 : testAt law f7_8 high7 f7_8.right (21244792,0,0) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  refine splitRows 10 (by decide +kernel) ?_
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

theorem rows7_8_1 : Tested law f7_8 high7 f7_8.right := by
  refine tested [(0,0,21244792), (0,21244792,0), (21244792,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows7_8_1_0,rows7_8_1_1,rows7_8_1_2⟩

private theorem rows7_9_0_0 : testAt law f7_9 low7 f7_9.left (0,0,25651682) = true := by
  unfold testAt
  refine splitRows 15 (by decide +kernel) ?_
  decide +kernel

private theorem rows7_9_0_1 : testAt law f7_9 low7 f7_9.left (0,25651682,0) = true := by
  unfold testAt
  refine splitRows 15 (by decide +kernel) ?_
  decide +kernel

private theorem rows7_9_0_2 : testAt law f7_9 low7 f7_9.left (25651682,0,0) = true := by
  unfold testAt
  refine splitRows 15 (by decide +kernel) ?_
  decide +kernel

theorem rows7_9_0 : Tested law f7_9 low7 f7_9.left := by
  refine tested [(0,0,25651682), (0,25651682,0), (25651682,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows7_9_0_0,rows7_9_0_1,rows7_9_0_2⟩

private theorem rows7_9_1_0 : testAt law f7_9 high7 f7_9.right (0,0,25651682) = true := by
  unfold testAt
  refine splitRows 15 (by decide +kernel) ?_
  decide +kernel

private theorem rows7_9_1_1 : testAt law f7_9 high7 f7_9.right (0,25651682,0) = true := by
  unfold testAt
  refine splitRows 15 (by decide +kernel) ?_
  decide +kernel

private theorem rows7_9_1_2 : testAt law f7_9 high7 f7_9.right (25651682,0,0) = true := by
  unfold testAt
  refine splitRows 15 (by decide +kernel) ?_
  decide +kernel

theorem rows7_9_1 : Tested law f7_9 high7 f7_9.right := by
  refine tested [(0,0,25651682), (0,25651682,0), (25651682,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows7_9_1_0,rows7_9_1_1,rows7_9_1_2⟩

private theorem rows7_10_0_0 : testAt law f7_10 low7 f7_10.left (0,0,31696999) = true := by
  unfold testAt
  refine splitRows 21 (by decide +kernel) ?_
  decide +kernel

private theorem rows7_10_0_1 : testAt law f7_10 low7 f7_10.left (0,31696999,0) = true := by
  unfold testAt
  refine splitRows 21 (by decide +kernel) ?_
  decide +kernel

private theorem rows7_10_0_2 : testAt law f7_10 low7 f7_10.left (31696999,0,0) = true := by
  unfold testAt
  refine splitRows 21 (by decide +kernel) ?_
  decide +kernel

theorem rows7_10_0 : Tested law f7_10 low7 f7_10.left := by
  refine tested [(0,0,31696999), (0,31696999,0), (31696999,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows7_10_0_0,rows7_10_0_1,rows7_10_0_2⟩


end
end N18.Triple
