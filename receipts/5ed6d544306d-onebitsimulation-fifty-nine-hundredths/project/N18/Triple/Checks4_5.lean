import N18.Triple.Frames4

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

private theorem rows4_3_0_0 : testAt law f4_3 low4 f4_3.left (0,0,9523395) = true := by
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
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  decide +kernel

private theorem rows4_3_0_1 : testAt law f4_3 low4 f4_3.left (0,9523395,0) = true := by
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
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  decide +kernel

private theorem rows4_3_0_2 : testAt law f4_3 low4 f4_3.left (9523395,0,0) = true := by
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
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  decide +kernel

theorem rows4_3_0 : Tested law f4_3 low4 f4_3.left := by
  refine tested [(0,0,9523395), (0,9523395,0), (9523395,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows4_3_0_0,rows4_3_0_1,rows4_3_0_2⟩


end
end N18.Triple
