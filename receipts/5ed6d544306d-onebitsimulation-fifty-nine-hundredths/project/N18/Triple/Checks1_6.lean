import N18.Triple.Frames1

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

private theorem rows1_3_1_0 : testAt law f1_3 high1 f1_3.right (0,0,8336952) = true := by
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
  decide +kernel

private theorem rows1_3_1_1 : testAt law f1_3 high1 f1_3.right (0,8336952,0) = true := by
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
  decide +kernel

private theorem rows1_3_1_2 : testAt law f1_3 high1 f1_3.right (8336952,0,0) = true := by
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
  decide +kernel

theorem rows1_3_1 : Tested law f1_3 high1 f1_3.right := by
  refine tested [(0,0,8336952), (0,8336952,0), (8336952,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_3_1_0,rows1_3_1_1,rows1_3_1_2⟩


end
end N18.Triple
