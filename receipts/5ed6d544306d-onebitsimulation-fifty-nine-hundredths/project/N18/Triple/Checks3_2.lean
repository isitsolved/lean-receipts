import N18.Triple.Frames3

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

private theorem rows3_1_1_0 : testAt law f3_1 high3 f3_1.right (0,0,4000000) = true := by
  unfold testAt
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  decide +kernel

private theorem rows3_1_1_1 : testAt law f3_1 high3 f3_1.right (0,4000000,0) = true := by
  unfold testAt
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  decide +kernel

private theorem rows3_1_1_2 : testAt law f3_1 high3 f3_1.right (4000000,0,0) = true := by
  unfold testAt
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  decide +kernel

theorem rows3_1_1 : Tested law f3_1 high3 f3_1.right := by
  refine tested [(0,0,4000000), (0,4000000,0), (4000000,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows3_1_1_0,rows3_1_1_1,rows3_1_1_2⟩


end
end N18.Triple
