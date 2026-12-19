import N18.Triple.Frames2

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

private theorem rows2_4_0_0 : testAt law f2_4 low2 f2_4.left (0,0,10573310) = true := by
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
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  decide +kernel

private theorem rows2_4_0_1 : testAt law f2_4 low2 f2_4.left (0,10573310,0) = true := by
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
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  decide +kernel

private theorem rows2_4_0_2 : testAt law f2_4 low2 f2_4.left (10573310,0,0) = true := by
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
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  refine splitRows 5 (by decide +kernel) ?_
  decide +kernel

theorem rows2_4_0 : Tested law f2_4 low2 f2_4.left := by
  refine tested [(0,0,10573310), (0,10573310,0), (10573310,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows2_4_0_0,rows2_4_0_1,rows2_4_0_2⟩


end
end N18.Triple
