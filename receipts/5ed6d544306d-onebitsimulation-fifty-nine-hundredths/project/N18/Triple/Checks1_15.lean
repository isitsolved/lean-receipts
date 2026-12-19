import N18.Triple.Frames1

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

private theorem rows1_62_0_0 : testAt law f1_62 low1 f1_62.left (72089499,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_62_0_1 : testAt law f1_62 low1 f1_62.left (80000000,152089499,760000000) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_62_0_2 : testAt law f1_62 low1 f1_62.left (80000000,160000000,752089499) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

theorem rows1_62_0 : Tested law f1_62 low1 f1_62.left := by
  refine tested [(72089499,160000000,760000000), (80000000,152089499,760000000), (80000000,160000000,752089499)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_62_0_0,rows1_62_0_1,rows1_62_0_2⟩

private theorem rows1_62_1_0 : testAt law f1_62 high1 f1_62.right (72089499,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_62_1_1 : testAt law f1_62 high1 f1_62.right (80000000,152089499,760000000) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_62_1_2 : testAt law f1_62 high1 f1_62.right (80000000,160000000,752089499) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

theorem rows1_62_1 : Tested law f1_62 high1 f1_62.right := by
  refine tested [(72089499,160000000,760000000), (80000000,152089499,760000000), (80000000,160000000,752089499)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_62_1_0,rows1_62_1_1,rows1_62_1_2⟩

private theorem rows1_63_0_0 : testAt law f1_63 low1 f1_63.left (75255280,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 6 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_63_0_1 : testAt law f1_63 low1 f1_63.left (80000000,155255280,760000000) = true := by
  unfold testAt
  refine splitRows 6 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_63_0_2 : testAt law f1_63 low1 f1_63.left (80000000,160000000,755255280) = true := by
  unfold testAt
  refine splitRows 6 (by decide +kernel) ?_
  decide +kernel

theorem rows1_63_0 : Tested law f1_63 low1 f1_63.left := by
  refine tested [(75255280,160000000,760000000), (80000000,155255280,760000000), (80000000,160000000,755255280)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_63_0_0,rows1_63_0_1,rows1_63_0_2⟩

private theorem rows1_63_1_0 : testAt law f1_63 high1 f1_63.right (75255280,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 6 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_63_1_1 : testAt law f1_63 high1 f1_63.right (80000000,155255280,760000000) = true := by
  unfold testAt
  refine splitRows 6 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_63_1_2 : testAt law f1_63 high1 f1_63.right (80000000,160000000,755255280) = true := by
  unfold testAt
  refine splitRows 6 (by decide +kernel) ?_
  decide +kernel

theorem rows1_63_1 : Tested law f1_63 high1 f1_63.right := by
  refine tested [(75255280,160000000,760000000), (80000000,155255280,760000000), (80000000,160000000,755255280)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_63_1_0,rows1_63_1_1,rows1_63_1_2⟩

private theorem rows1_64_0_0 : testAt law f1_64 low1 f1_64.left (77124462,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_64_0_1 : testAt law f1_64 low1 f1_64.left (80000000,157124462,760000000) = true := by
  unfold testAt
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_64_0_2 : testAt law f1_64 low1 f1_64.left (80000000,160000000,757124462) = true := by
  unfold testAt
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  decide +kernel

theorem rows1_64_0 : Tested law f1_64 low1 f1_64.left := by
  refine tested [(77124462,160000000,760000000), (80000000,157124462,760000000), (80000000,160000000,757124462)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_64_0_0,rows1_64_0_1,rows1_64_0_2⟩

private theorem rows1_64_1_0 : testAt law f1_64 high1 f1_64.right (77124462,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_64_1_1 : testAt law f1_64 high1 f1_64.right (80000000,157124462,760000000) = true := by
  unfold testAt
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_64_1_2 : testAt law f1_64 high1 f1_64.right (80000000,160000000,757124462) = true := by
  unfold testAt
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  decide +kernel

theorem rows1_64_1 : Tested law f1_64 high1 f1_64.right := by
  refine tested [(77124462,160000000,760000000), (80000000,157124462,760000000), (80000000,160000000,757124462)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_64_1_0,rows1_64_1_1,rows1_64_1_2⟩

private theorem rows1_65_0_0 : testAt law f1_65 low1 f1_65.left (78000000,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 2 (by decide +kernel) ?_
  refine splitRows 2 (by decide +kernel) ?_
  refine splitRows 2 (by decide +kernel) ?_
  refine splitRows 2 (by decide +kernel) ?_
  refine splitRows 2 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_65_0_1 : testAt law f1_65 low1 f1_65.left (80000000,158000000,760000000) = true := by
  unfold testAt
  refine splitRows 2 (by decide +kernel) ?_
  refine splitRows 2 (by decide +kernel) ?_
  refine splitRows 2 (by decide +kernel) ?_
  refine splitRows 2 (by decide +kernel) ?_
  refine splitRows 2 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_65_0_2 : testAt law f1_65 low1 f1_65.left (80000000,160000000,758000000) = true := by
  unfold testAt
  refine splitRows 2 (by decide +kernel) ?_
  refine splitRows 2 (by decide +kernel) ?_
  refine splitRows 2 (by decide +kernel) ?_
  refine splitRows 2 (by decide +kernel) ?_
  refine splitRows 2 (by decide +kernel) ?_
  decide +kernel

theorem rows1_65_0 : Tested law f1_65 low1 f1_65.left := by
  refine tested [(78000000,160000000,760000000), (80000000,158000000,760000000), (80000000,160000000,758000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_65_0_0,rows1_65_0_1,rows1_65_0_2⟩

private theorem rows1_65_1_0 : testAt law f1_65 high1 f1_65.right (78000000,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 2 (by decide +kernel) ?_
  refine splitRows 2 (by decide +kernel) ?_
  refine splitRows 2 (by decide +kernel) ?_
  refine splitRows 2 (by decide +kernel) ?_
  refine splitRows 2 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_65_1_1 : testAt law f1_65 high1 f1_65.right (80000000,158000000,760000000) = true := by
  unfold testAt
  refine splitRows 2 (by decide +kernel) ?_
  refine splitRows 2 (by decide +kernel) ?_
  refine splitRows 2 (by decide +kernel) ?_
  refine splitRows 2 (by decide +kernel) ?_
  refine splitRows 2 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_65_1_2 : testAt law f1_65 high1 f1_65.right (80000000,160000000,758000000) = true := by
  unfold testAt
  refine splitRows 2 (by decide +kernel) ?_
  refine splitRows 2 (by decide +kernel) ?_
  refine splitRows 2 (by decide +kernel) ?_
  refine splitRows 2 (by decide +kernel) ?_
  refine splitRows 2 (by decide +kernel) ?_
  decide +kernel

theorem rows1_65_1 : Tested law f1_65 high1 f1_65.right := by
  refine tested [(78000000,160000000,760000000), (80000000,158000000,760000000), (80000000,160000000,758000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_65_1_0,rows1_65_1_1,rows1_65_1_2⟩


end
end N18.Triple
