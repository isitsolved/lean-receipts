import N18.Triple.Frames1

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

private theorem rows1_42_1_0 : testAt law f1_42 high1 f1_42.right (0,148754841,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_42_1_1 : testAt law f1_42 high1 f1_42.right (0,160000000,748754841) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_42_1_2 : testAt law f1_42 high1 f1_42.right (80000000,68754841,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_42_1_3 : testAt law f1_42 high1 f1_42.right (80000000,160000000,668754841) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

theorem rows1_42_1 : Tested law f1_42 high1 f1_42.right := by
  refine tested [(0,148754841,760000000), (0,160000000,748754841), (80000000,68754841,760000000), (80000000,160000000,668754841)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_42_1_0,rows1_42_1_1,rows1_42_1_2,rows1_42_1_3⟩

private theorem rows1_43_0_0 : testAt law f1_43 low1 f1_43.left (0,152470080,760000000) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_43_0_1 : testAt law f1_43 low1 f1_43.left (0,160000000,752470080) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_43_0_2 : testAt law f1_43 low1 f1_43.left (80000000,72470080,760000000) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_43_0_3 : testAt law f1_43 low1 f1_43.left (80000000,160000000,672470080) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

theorem rows1_43_0 : Tested law f1_43 low1 f1_43.left := by
  refine tested [(0,152470080,760000000), (0,160000000,752470080), (80000000,72470080,760000000), (80000000,160000000,672470080)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_43_0_0,rows1_43_0_1,rows1_43_0_2,rows1_43_0_3⟩

private theorem rows1_43_1_0 : testAt law f1_43 high1 f1_43.right (0,152470080,760000000) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_43_1_1 : testAt law f1_43 high1 f1_43.right (0,160000000,752470080) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_43_1_2 : testAt law f1_43 high1 f1_43.right (80000000,72470080,760000000) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_43_1_3 : testAt law f1_43 high1 f1_43.right (80000000,160000000,672470080) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

theorem rows1_43_1 : Tested law f1_43 high1 f1_43.right := by
  refine tested [(0,152470080,760000000), (0,160000000,752470080), (80000000,72470080,760000000), (80000000,160000000,672470080)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_43_1_0,rows1_43_1_1,rows1_43_1_2,rows1_43_1_3⟩

private theorem rows1_44_0_0 : testAt law f1_44 low1 f1_44.left (0,155728172,760000000) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_44_0_1 : testAt law f1_44 low1 f1_44.left (0,160000000,755728172) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_44_0_2 : testAt law f1_44 low1 f1_44.left (80000000,75728172,760000000) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_44_0_3 : testAt law f1_44 low1 f1_44.left (80000000,160000000,675728172) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

theorem rows1_44_0 : Tested law f1_44 low1 f1_44.left := by
  refine tested [(0,155728172,760000000), (0,160000000,755728172), (80000000,75728172,760000000), (80000000,160000000,675728172)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_44_0_0,rows1_44_0_1,rows1_44_0_2,rows1_44_0_3⟩

private theorem rows1_44_1_0 : testAt law f1_44 high1 f1_44.right (0,155728172,760000000) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_44_1_1 : testAt law f1_44 high1 f1_44.right (0,160000000,755728172) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_44_1_2 : testAt law f1_44 high1 f1_44.right (80000000,75728172,760000000) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_44_1_3 : testAt law f1_44 high1 f1_44.right (80000000,160000000,675728172) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

theorem rows1_44_1 : Tested law f1_44 high1 f1_44.right := by
  refine tested [(0,155728172,760000000), (0,160000000,755728172), (80000000,75728172,760000000), (80000000,160000000,675728172)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_44_1_0,rows1_44_1_1,rows1_44_1_2,rows1_44_1_3⟩

private theorem rows1_45_0_0 : testAt law f1_45 low1 f1_45.left (0,158665629,760000000) = true := by
  unfold testAt
  refine splitRows 7 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_45_0_1 : testAt law f1_45 low1 f1_45.left (0,160000000,758665629) = true := by
  unfold testAt
  refine splitRows 7 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_45_0_2 : testAt law f1_45 low1 f1_45.left (80000000,78665629,760000000) = true := by
  unfold testAt
  refine splitRows 7 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_45_0_3 : testAt law f1_45 low1 f1_45.left (80000000,160000000,678665629) = true := by
  unfold testAt
  refine splitRows 7 (by decide +kernel) ?_
  decide +kernel

theorem rows1_45_0 : Tested law f1_45 low1 f1_45.left := by
  refine tested [(0,158665629,760000000), (0,160000000,758665629), (80000000,78665629,760000000), (80000000,160000000,678665629)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_45_0_0,rows1_45_0_1,rows1_45_0_2,rows1_45_0_3⟩

private theorem rows1_45_1_0 : testAt law f1_45 high1 f1_45.right (0,158665629,760000000) = true := by
  unfold testAt
  refine splitRows 7 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_45_1_1 : testAt law f1_45 high1 f1_45.right (0,160000000,758665629) = true := by
  unfold testAt
  refine splitRows 7 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_45_1_2 : testAt law f1_45 high1 f1_45.right (80000000,78665629,760000000) = true := by
  unfold testAt
  refine splitRows 7 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_45_1_3 : testAt law f1_45 high1 f1_45.right (80000000,160000000,678665629) = true := by
  unfold testAt
  refine splitRows 7 (by decide +kernel) ?_
  decide +kernel

theorem rows1_45_1 : Tested law f1_45 high1 f1_45.right := by
  refine tested [(0,158665629,760000000), (0,160000000,758665629), (80000000,78665629,760000000), (80000000,160000000,678665629)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_45_1_0,rows1_45_1_1,rows1_45_1_2,rows1_45_1_3⟩

private theorem rows1_46_0_0 : testAt law f1_46 low1 f1_46.left (0,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_46_0_1 : testAt law f1_46 low1 f1_46.left (80000000,80000000,760000000) = true := by
  unfold testAt
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_46_0_2 : testAt law f1_46 low1 f1_46.left (80000000,160000000,680000000) = true := by
  unfold testAt
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  decide +kernel

theorem rows1_46_0 : Tested law f1_46 low1 f1_46.left := by
  refine tested [(0,160000000,760000000), (80000000,80000000,760000000), (80000000,160000000,680000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_46_0_0,rows1_46_0_1,rows1_46_0_2⟩

private theorem rows1_46_1_0 : testAt law f1_46 high1 f1_46.right (0,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_46_1_1 : testAt law f1_46 high1 f1_46.right (80000000,80000000,760000000) = true := by
  unfold testAt
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_46_1_2 : testAt law f1_46 high1 f1_46.right (80000000,160000000,680000000) = true := by
  unfold testAt
  refine splitRows 6 (by decide +kernel) ?_
  refine splitRows 6 (by decide +kernel) ?_
  decide +kernel

theorem rows1_46_1 : Tested law f1_46 high1 f1_46.right := by
  refine tested [(0,160000000,760000000), (80000000,80000000,760000000), (80000000,160000000,680000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_46_1_0,rows1_46_1_1,rows1_46_1_2⟩

private theorem rows1_47_0_0 : testAt law f1_47 low1 f1_47.left (4853207,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_47_0_1 : testAt law f1_47 low1 f1_47.left (80000000,84853207,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_47_0_2 : testAt law f1_47 low1 f1_47.left (80000000,160000000,684853207) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

theorem rows1_47_0 : Tested law f1_47 low1 f1_47.left := by
  refine tested [(4853207,160000000,760000000), (80000000,84853207,760000000), (80000000,160000000,684853207)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_47_0_0,rows1_47_0_1,rows1_47_0_2⟩

private theorem rows1_47_1_0 : testAt law f1_47 high1 f1_47.right (4853207,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_47_1_1 : testAt law f1_47 high1 f1_47.right (80000000,84853207,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_47_1_2 : testAt law f1_47 high1 f1_47.right (80000000,160000000,684853207) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

theorem rows1_47_1 : Tested law f1_47 high1 f1_47.right := by
  refine tested [(4853207,160000000,760000000), (80000000,84853207,760000000), (80000000,160000000,684853207)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_47_1_0,rows1_47_1_1,rows1_47_1_2⟩

private theorem rows1_48_0_0 : testAt law f1_48 low1 f1_48.left (9496612,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_48_0_1 : testAt law f1_48 low1 f1_48.left (80000000,89496612,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_48_0_2 : testAt law f1_48 low1 f1_48.left (80000000,160000000,689496612) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

theorem rows1_48_0 : Tested law f1_48 low1 f1_48.left := by
  refine tested [(9496612,160000000,760000000), (80000000,89496612,760000000), (80000000,160000000,689496612)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_48_0_0,rows1_48_0_1,rows1_48_0_2⟩

private theorem rows1_48_1_0 : testAt law f1_48 high1 f1_48.right (9496612,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_48_1_1 : testAt law f1_48 high1 f1_48.right (80000000,89496612,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_48_1_2 : testAt law f1_48 high1 f1_48.right (80000000,160000000,689496612) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

theorem rows1_48_1 : Tested law f1_48 high1 f1_48.right := by
  refine tested [(9496612,160000000,760000000), (80000000,89496612,760000000), (80000000,160000000,689496612)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_48_1_0,rows1_48_1_1,rows1_48_1_2⟩

private theorem rows1_49_0_0 : testAt law f1_49 low1 f1_49.left (14357794,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_49_0_1 : testAt law f1_49 low1 f1_49.left (80000000,94357794,760000000) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_49_0_2 : testAt law f1_49 low1 f1_49.left (80000000,160000000,694357794) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

theorem rows1_49_0 : Tested law f1_49 low1 f1_49.left := by
  refine tested [(14357794,160000000,760000000), (80000000,94357794,760000000), (80000000,160000000,694357794)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_49_0_0,rows1_49_0_1,rows1_49_0_2⟩


end
end N18.Triple
