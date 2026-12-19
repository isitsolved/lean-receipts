import N18.Triple.Frames7

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

private theorem rows7_5_0_0 : testAt law f7_5 low7 f7_5.left (0,0,12719012) = true := by
  unfold testAt
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  decide +kernel

private theorem rows7_5_0_1 : testAt law f7_5 low7 f7_5.left (0,12719012,0) = true := by
  unfold testAt
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  decide +kernel

private theorem rows7_5_0_2 : testAt law f7_5 low7 f7_5.left (12719012,0,0) = true := by
  unfold testAt
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  decide +kernel

theorem rows7_5_0 : Tested law f7_5 low7 f7_5.left := by
  refine tested [(0,0,12719012), (0,12719012,0), (12719012,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows7_5_0_0,rows7_5_0_1,rows7_5_0_2⟩

private theorem rows7_5_1_0 : testAt law f7_5 high7 f7_5.right (0,0,12719012) = true := by
  unfold testAt
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  decide +kernel

private theorem rows7_5_1_1 : testAt law f7_5 high7 f7_5.right (0,12719012,0) = true := by
  unfold testAt
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  decide +kernel

private theorem rows7_5_1_2 : testAt law f7_5 high7 f7_5.right (12719012,0,0) = true := by
  unfold testAt
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  decide +kernel

theorem rows7_5_1 : Tested law f7_5 high7 f7_5.right := by
  refine tested [(0,0,12719012), (0,12719012,0), (12719012,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows7_5_1_0,rows7_5_1_1,rows7_5_1_2⟩

private theorem rows7_6_0_0 : testAt law f7_6 low7 f7_6.left (0,0,15734400) = true := by
  unfold testAt
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  decide +kernel

private theorem rows7_6_0_1 : testAt law f7_6 low7 f7_6.left (0,15734400,0) = true := by
  unfold testAt
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  decide +kernel

private theorem rows7_6_0_2 : testAt law f7_6 low7 f7_6.left (15734400,0,0) = true := by
  unfold testAt
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  decide +kernel

theorem rows7_6_0 : Tested law f7_6 low7 f7_6.left := by
  refine tested [(0,0,15734400), (0,15734400,0), (15734400,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows7_6_0_0,rows7_6_0_1,rows7_6_0_2⟩


end
end N18.Triple
