import N18.Triple.Frames1

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

private theorem rows1_34_0_0 : testAt law f1_34 low1 f1_34.left (0,109511192,760000000) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_34_0_1 : testAt law f1_34 low1 f1_34.left (0,160000000,709511192) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_34_0_2 : testAt law f1_34 low1 f1_34.left (80000000,29511192,760000000) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_34_0_3 : testAt law f1_34 low1 f1_34.left (80000000,160000000,629511192) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

theorem rows1_34_0 : Tested law f1_34 low1 f1_34.left := by
  refine tested [(0,109511192,760000000), (0,160000000,709511192), (80000000,29511192,760000000), (80000000,160000000,629511192)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_34_0_0,rows1_34_0_1,rows1_34_0_2,rows1_34_0_3⟩

private theorem rows1_34_1_0 : testAt law f1_34 high1 f1_34.right (0,109511192,760000000) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_34_1_1 : testAt law f1_34 high1 f1_34.right (0,160000000,709511192) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_34_1_2 : testAt law f1_34 high1 f1_34.right (80000000,29511192,760000000) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_34_1_3 : testAt law f1_34 high1 f1_34.right (80000000,160000000,629511192) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

theorem rows1_34_1 : Tested law f1_34 high1 f1_34.right := by
  refine tested [(0,109511192,760000000), (0,160000000,709511192), (80000000,29511192,760000000), (80000000,160000000,629511192)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_34_1_0,rows1_34_1_1,rows1_34_1_2,rows1_34_1_3⟩

private theorem rows1_35_0_0 : testAt law f1_35 low1 f1_35.left (0,115783535,760000000) = true := by
  unfold testAt
  refine splitRows 13 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_35_0_1 : testAt law f1_35 low1 f1_35.left (0,160000000,715783535) = true := by
  unfold testAt
  refine splitRows 13 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_35_0_2 : testAt law f1_35 low1 f1_35.left (80000000,35783535,760000000) = true := by
  unfold testAt
  refine splitRows 13 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_35_0_3 : testAt law f1_35 low1 f1_35.left (80000000,160000000,635783535) = true := by
  unfold testAt
  refine splitRows 13 (by decide +kernel) ?_
  decide +kernel

theorem rows1_35_0 : Tested law f1_35 low1 f1_35.left := by
  refine tested [(0,115783535,760000000), (0,160000000,715783535), (80000000,35783535,760000000), (80000000,160000000,635783535)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_35_0_0,rows1_35_0_1,rows1_35_0_2,rows1_35_0_3⟩

private theorem rows1_35_1_0 : testAt law f1_35 high1 f1_35.right (0,115783535,760000000) = true := by
  unfold testAt
  refine splitRows 13 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_35_1_1 : testAt law f1_35 high1 f1_35.right (0,160000000,715783535) = true := by
  unfold testAt
  refine splitRows 13 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_35_1_2 : testAt law f1_35 high1 f1_35.right (80000000,35783535,760000000) = true := by
  unfold testAt
  refine splitRows 13 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_35_1_3 : testAt law f1_35 high1 f1_35.right (80000000,160000000,635783535) = true := by
  unfold testAt
  refine splitRows 13 (by decide +kernel) ?_
  decide +kernel

theorem rows1_35_1 : Tested law f1_35 high1 f1_35.right := by
  refine tested [(0,115783535,760000000), (0,160000000,715783535), (80000000,35783535,760000000), (80000000,160000000,635783535)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_35_1_0,rows1_35_1_1,rows1_35_1_2,rows1_35_1_3⟩

private theorem rows1_36_0_0 : testAt law f1_36 low1 f1_36.left (0,121108858,760000000) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_36_0_1 : testAt law f1_36 low1 f1_36.left (0,160000000,721108858) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_36_0_2 : testAt law f1_36 low1 f1_36.left (80000000,41108858,760000000) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_36_0_3 : testAt law f1_36 low1 f1_36.left (80000000,160000000,641108858) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

theorem rows1_36_0 : Tested law f1_36 low1 f1_36.left := by
  refine tested [(0,121108858,760000000), (0,160000000,721108858), (80000000,41108858,760000000), (80000000,160000000,641108858)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_36_0_0,rows1_36_0_1,rows1_36_0_2,rows1_36_0_3⟩

private theorem rows1_36_1_0 : testAt law f1_36 high1 f1_36.right (0,121108858,760000000) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_36_1_1 : testAt law f1_36 high1 f1_36.right (0,160000000,721108858) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_36_1_2 : testAt law f1_36 high1 f1_36.right (80000000,41108858,760000000) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_36_1_3 : testAt law f1_36 high1 f1_36.right (80000000,160000000,641108858) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

theorem rows1_36_1 : Tested law f1_36 high1 f1_36.right := by
  refine tested [(0,121108858,760000000), (0,160000000,721108858), (80000000,41108858,760000000), (80000000,160000000,641108858)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_36_1_0,rows1_36_1_1,rows1_36_1_2,rows1_36_1_3⟩

private theorem rows1_37_0_0 : testAt law f1_37 low1 f1_37.left (0,125782833,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_37_0_1 : testAt law f1_37 low1 f1_37.left (0,160000000,725782833) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_37_0_2 : testAt law f1_37 low1 f1_37.left (80000000,45782833,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_37_0_3 : testAt law f1_37 low1 f1_37.left (80000000,160000000,645782833) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

theorem rows1_37_0 : Tested law f1_37 low1 f1_37.left := by
  refine tested [(0,125782833,760000000), (0,160000000,725782833), (80000000,45782833,760000000), (80000000,160000000,645782833)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_37_0_0,rows1_37_0_1,rows1_37_0_2,rows1_37_0_3⟩

private theorem rows1_37_1_0 : testAt law f1_37 high1 f1_37.right (0,125782833,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_37_1_1 : testAt law f1_37 high1 f1_37.right (0,160000000,725782833) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_37_1_2 : testAt law f1_37 high1 f1_37.right (80000000,45782833,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_37_1_3 : testAt law f1_37 high1 f1_37.right (80000000,160000000,645782833) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

theorem rows1_37_1 : Tested law f1_37 high1 f1_37.right := by
  refine tested [(0,125782833,760000000), (0,160000000,725782833), (80000000,45782833,760000000), (80000000,160000000,645782833)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_37_1_0,rows1_37_1_1,rows1_37_1_2,rows1_37_1_3⟩

private theorem rows1_38_0_0 : testAt law f1_38 low1 f1_38.left (0,130264430,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_38_0_1 : testAt law f1_38 low1 f1_38.left (0,160000000,730264430) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_38_0_2 : testAt law f1_38 low1 f1_38.left (80000000,50264430,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_38_0_3 : testAt law f1_38 low1 f1_38.left (80000000,160000000,650264430) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

theorem rows1_38_0 : Tested law f1_38 low1 f1_38.left := by
  refine tested [(0,130264430,760000000), (0,160000000,730264430), (80000000,50264430,760000000), (80000000,160000000,650264430)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_38_0_0,rows1_38_0_1,rows1_38_0_2,rows1_38_0_3⟩

private theorem rows1_38_1_0 : testAt law f1_38 high1 f1_38.right (0,130264430,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_38_1_1 : testAt law f1_38 high1 f1_38.right (0,160000000,730264430) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_38_1_2 : testAt law f1_38 high1 f1_38.right (80000000,50264430,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_38_1_3 : testAt law f1_38 high1 f1_38.right (80000000,160000000,650264430) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

theorem rows1_38_1 : Tested law f1_38 high1 f1_38.right := by
  refine tested [(0,130264430,760000000), (0,160000000,730264430), (80000000,50264430,760000000), (80000000,160000000,650264430)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_38_1_0,rows1_38_1_1,rows1_38_1_2,rows1_38_1_3⟩

private theorem rows1_39_0_0 : testAt law f1_39 low1 f1_39.left (0,134839355,760000000) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_39_0_1 : testAt law f1_39 low1 f1_39.left (0,160000000,734839355) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_39_0_2 : testAt law f1_39 low1 f1_39.left (80000000,54839355,760000000) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_39_0_3 : testAt law f1_39 low1 f1_39.left (80000000,160000000,654839355) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

theorem rows1_39_0 : Tested law f1_39 low1 f1_39.left := by
  refine tested [(0,134839355,760000000), (0,160000000,734839355), (80000000,54839355,760000000), (80000000,160000000,654839355)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_39_0_0,rows1_39_0_1,rows1_39_0_2,rows1_39_0_3⟩

private theorem rows1_39_1_0 : testAt law f1_39 high1 f1_39.right (0,134839355,760000000) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_39_1_1 : testAt law f1_39 high1 f1_39.right (0,160000000,734839355) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_39_1_2 : testAt law f1_39 high1 f1_39.right (80000000,54839355,760000000) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_39_1_3 : testAt law f1_39 high1 f1_39.right (80000000,160000000,654839355) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

theorem rows1_39_1 : Tested law f1_39 high1 f1_39.right := by
  refine tested [(0,134839355,760000000), (0,160000000,734839355), (80000000,54839355,760000000), (80000000,160000000,654839355)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_39_1_0,rows1_39_1_1,rows1_39_1_2,rows1_39_1_3⟩

private theorem rows1_40_0_0 : testAt law f1_40 low1 f1_40.left (0,139713651,760000000) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_40_0_1 : testAt law f1_40 low1 f1_40.left (0,160000000,739713651) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_40_0_2 : testAt law f1_40 low1 f1_40.left (80000000,59713651,760000000) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_40_0_3 : testAt law f1_40 low1 f1_40.left (80000000,160000000,659713651) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

theorem rows1_40_0 : Tested law f1_40 low1 f1_40.left := by
  refine tested [(0,139713651,760000000), (0,160000000,739713651), (80000000,59713651,760000000), (80000000,160000000,659713651)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_40_0_0,rows1_40_0_1,rows1_40_0_2,rows1_40_0_3⟩

private theorem rows1_40_1_0 : testAt law f1_40 high1 f1_40.right (0,139713651,760000000) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_40_1_1 : testAt law f1_40 high1 f1_40.right (0,160000000,739713651) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_40_1_2 : testAt law f1_40 high1 f1_40.right (80000000,59713651,760000000) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_40_1_3 : testAt law f1_40 high1 f1_40.right (80000000,160000000,659713651) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

theorem rows1_40_1 : Tested law f1_40 high1 f1_40.right := by
  refine tested [(0,139713651,760000000), (0,160000000,739713651), (80000000,59713651,760000000), (80000000,160000000,659713651)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_40_1_0,rows1_40_1_1,rows1_40_1_2,rows1_40_1_3⟩

private theorem rows1_41_0_0 : testAt law f1_41 low1 f1_41.left (0,144429870,760000000) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_41_0_1 : testAt law f1_41 low1 f1_41.left (0,160000000,744429870) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_41_0_2 : testAt law f1_41 low1 f1_41.left (80000000,64429870,760000000) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_41_0_3 : testAt law f1_41 low1 f1_41.left (80000000,160000000,664429870) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

theorem rows1_41_0 : Tested law f1_41 low1 f1_41.left := by
  refine tested [(0,144429870,760000000), (0,160000000,744429870), (80000000,64429870,760000000), (80000000,160000000,664429870)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_41_0_0,rows1_41_0_1,rows1_41_0_2,rows1_41_0_3⟩

private theorem rows1_41_1_0 : testAt law f1_41 high1 f1_41.right (0,144429870,760000000) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_41_1_1 : testAt law f1_41 high1 f1_41.right (0,160000000,744429870) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_41_1_2 : testAt law f1_41 high1 f1_41.right (80000000,64429870,760000000) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_41_1_3 : testAt law f1_41 high1 f1_41.right (80000000,160000000,664429870) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

theorem rows1_41_1 : Tested law f1_41 high1 f1_41.right := by
  refine tested [(0,144429870,760000000), (0,160000000,744429870), (80000000,64429870,760000000), (80000000,160000000,664429870)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_41_1_0,rows1_41_1_1,rows1_41_1_2,rows1_41_1_3⟩

private theorem rows1_42_0_0 : testAt law f1_42 low1 f1_42.left (0,148754841,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_42_0_1 : testAt law f1_42 low1 f1_42.left (0,160000000,748754841) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_42_0_2 : testAt law f1_42 low1 f1_42.left (80000000,68754841,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_42_0_3 : testAt law f1_42 low1 f1_42.left (80000000,160000000,668754841) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

theorem rows1_42_0 : Tested law f1_42 low1 f1_42.left := by
  refine tested [(0,148754841,760000000), (0,160000000,748754841), (80000000,68754841,760000000), (80000000,160000000,668754841)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_42_0_0,rows1_42_0_1,rows1_42_0_2,rows1_42_0_3⟩


end
end N18.Triple
