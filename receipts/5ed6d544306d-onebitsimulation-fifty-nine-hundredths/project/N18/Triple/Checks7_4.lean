import N18.Triple.Frames7

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

private theorem rows7_2_1_0 : testAt law f7_2 high7 f7_2.right (0,0,6360776) = true := by
  unfold testAt
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  decide +kernel

private theorem rows7_2_1_1 : testAt law f7_2 high7 f7_2.right (0,6360776,0) = true := by
  unfold testAt
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  decide +kernel

private theorem rows7_2_1_2 : testAt law f7_2 high7 f7_2.right (6360776,0,0) = true := by
  unfold testAt
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  decide +kernel

theorem rows7_2_1 : Tested law f7_2 high7 f7_2.right := by
  refine tested [(0,0,6360776), (0,6360776,0), (6360776,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows7_2_1_0,rows7_2_1_1,rows7_2_1_2⟩


end
end N18.Triple
