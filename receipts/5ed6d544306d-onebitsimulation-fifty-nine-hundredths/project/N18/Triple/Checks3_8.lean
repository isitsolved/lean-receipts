import N18.Triple.Frames3

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

private theorem rows3_4_1_0 : testAt law f3_4 high3 f3_4.right (0,0,10876245) = true := by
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
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  decide +kernel

private theorem rows3_4_1_1 : testAt law f3_4 high3 f3_4.right (0,10876245,0) = true := by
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
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  decide +kernel

private theorem rows3_4_1_2 : testAt law f3_4 high3 f3_4.right (10876245,0,0) = true := by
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
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  decide +kernel

theorem rows3_4_1 : Tested law f3_4 high3 f3_4.right := by
  refine tested [(0,0,10876245), (0,10876245,0), (10876245,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows3_4_1_0,rows3_4_1_1,rows3_4_1_2⟩

private theorem rows3_5_0_0 : testAt law f3_5 low3 f3_5.left (0,0,14235728) = true := by
  unfold testAt
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  decide +kernel

private theorem rows3_5_0_1 : testAt law f3_5 low3 f3_5.left (0,14235728,0) = true := by
  unfold testAt
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  decide +kernel

private theorem rows3_5_0_2 : testAt law f3_5 low3 f3_5.left (14235728,0,0) = true := by
  unfold testAt
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  decide +kernel

theorem rows3_5_0 : Tested law f3_5 low3 f3_5.left := by
  refine tested [(0,0,14235728), (0,14235728,0), (14235728,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows3_5_0_0,rows3_5_0_1,rows3_5_0_2⟩


end
end N18.Triple
