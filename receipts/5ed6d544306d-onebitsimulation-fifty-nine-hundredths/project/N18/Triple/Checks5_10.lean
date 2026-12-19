import N18.Triple.Frames5

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

private theorem rows5_6_0_0 : testAt law f5_6 low5 f5_6.left (0,0,15782266) = true := by
  unfold testAt
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  decide +kernel

private theorem rows5_6_0_1 : testAt law f5_6 low5 f5_6.left (0,15782266,0) = true := by
  unfold testAt
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  decide +kernel

private theorem rows5_6_0_2 : testAt law f5_6 low5 f5_6.left (15782266,0,0) = true := by
  unfold testAt
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  decide +kernel

theorem rows5_6_0 : Tested law f5_6 low5 f5_6.left := by
  refine tested [(0,0,15782266), (0,15782266,0), (15782266,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows5_6_0_0,rows5_6_0_1,rows5_6_0_2⟩

private theorem rows5_6_1_0 : testAt law f5_6 high5 f5_6.right (0,0,15782266) = true := by
  unfold testAt
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  decide +kernel

private theorem rows5_6_1_1 : testAt law f5_6 high5 f5_6.right (0,15782266,0) = true := by
  unfold testAt
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  decide +kernel

private theorem rows5_6_1_2 : testAt law f5_6 high5 f5_6.right (15782266,0,0) = true := by
  unfold testAt
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  decide +kernel

theorem rows5_6_1 : Tested law f5_6 high5 f5_6.right := by
  refine tested [(0,0,15782266), (0,15782266,0), (15782266,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows5_6_1_0,rows5_6_1_1,rows5_6_1_2⟩

private theorem rows5_7_0_0 : testAt law f5_7 low5 f5_7.left (0,0,17884790) = true := by
  unfold testAt
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  decide +kernel

private theorem rows5_7_0_1 : testAt law f5_7 low5 f5_7.left (0,17884790,0) = true := by
  unfold testAt
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  decide +kernel

private theorem rows5_7_0_2 : testAt law f5_7 low5 f5_7.left (17884790,0,0) = true := by
  unfold testAt
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  refine splitRows 7 (by decide +kernel) ?_
  decide +kernel

theorem rows5_7_0 : Tested law f5_7 low5 f5_7.left := by
  refine tested [(0,0,17884790), (0,17884790,0), (17884790,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows5_7_0_0,rows5_7_0_1,rows5_7_0_2⟩


end
end N18.Triple
