import N18.Triple.Frames6

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

private theorem rows6_5_1_0 : testAt law f6_5 high6 f6_5.right (0,0,12203246) = true := by
  unfold testAt
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  decide +kernel

private theorem rows6_5_1_1 : testAt law f6_5 high6 f6_5.right (0,12203246,0) = true := by
  unfold testAt
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  decide +kernel

private theorem rows6_5_1_2 : testAt law f6_5 high6 f6_5.right (12203246,0,0) = true := by
  unfold testAt
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  decide +kernel

theorem rows6_5_1 : Tested law f6_5 high6 f6_5.right := by
  refine tested [(0,0,12203246), (0,12203246,0), (12203246,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows6_5_1_0,rows6_5_1_1,rows6_5_1_2⟩

private theorem rows6_6_0_0 : testAt law f6_6 low6 f6_6.left (0,0,15128501) = true := by
  unfold testAt
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  decide +kernel

private theorem rows6_6_0_1 : testAt law f6_6 low6 f6_6.left (0,15128501,0) = true := by
  unfold testAt
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  decide +kernel

private theorem rows6_6_0_2 : testAt law f6_6 low6 f6_6.left (15128501,0,0) = true := by
  unfold testAt
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  decide +kernel

theorem rows6_6_0 : Tested law f6_6 low6 f6_6.left := by
  refine tested [(0,0,15128501), (0,15128501,0), (15128501,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows6_6_0_0,rows6_6_0_1,rows6_6_0_2⟩

private theorem rows6_6_1_0 : testAt law f6_6 high6 f6_6.right (0,0,15128501) = true := by
  unfold testAt
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  decide +kernel

private theorem rows6_6_1_1 : testAt law f6_6 high6 f6_6.right (0,15128501,0) = true := by
  unfold testAt
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  decide +kernel

private theorem rows6_6_1_2 : testAt law f6_6 high6 f6_6.right (15128501,0,0) = true := by
  unfold testAt
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  decide +kernel

theorem rows6_6_1 : Tested law f6_6 high6 f6_6.right := by
  refine tested [(0,0,15128501), (0,15128501,0), (15128501,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows6_6_1_0,rows6_6_1_1,rows6_6_1_2⟩


end
end N18.Triple
