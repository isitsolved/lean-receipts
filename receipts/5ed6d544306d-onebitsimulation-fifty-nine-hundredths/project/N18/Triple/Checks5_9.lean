import N18.Triple.Frames5

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

private theorem rows5_5_0_0 : testAt law f5_5 low5 f5_5.left (0,0,11871199) = true := by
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
  decide +kernel

private theorem rows5_5_0_1 : testAt law f5_5 low5 f5_5.left (0,11871199,0) = true := by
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
  decide +kernel

private theorem rows5_5_0_2 : testAt law f5_5 low5 f5_5.left (11871199,0,0) = true := by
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
  decide +kernel

theorem rows5_5_0 : Tested law f5_5 low5 f5_5.left := by
  refine tested [(0,0,11871199), (0,11871199,0), (11871199,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows5_5_0_0,rows5_5_0_1,rows5_5_0_2⟩

private theorem rows5_5_1_0 : testAt law f5_5 high5 f5_5.right (0,0,11871199) = true := by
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
  decide +kernel

private theorem rows5_5_1_1 : testAt law f5_5 high5 f5_5.right (0,11871199,0) = true := by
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
  decide +kernel

private theorem rows5_5_1_2 : testAt law f5_5 high5 f5_5.right (11871199,0,0) = true := by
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
  decide +kernel

theorem rows5_5_1 : Tested law f5_5 high5 f5_5.right := by
  refine tested [(0,0,11871199), (0,11871199,0), (11871199,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows5_5_1_0,rows5_5_1_1,rows5_5_1_2⟩


end
end N18.Triple
