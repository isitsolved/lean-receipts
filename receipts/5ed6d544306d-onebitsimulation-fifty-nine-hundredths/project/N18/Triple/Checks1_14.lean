import N18.Triple.Frames1

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

private theorem rows1_49_1_0 : testAt law f1_49 high1 f1_49.right (14357794,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_49_1_1 : testAt law f1_49 high1 f1_49.right (80000000,94357794,760000000) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_49_1_2 : testAt law f1_49 high1 f1_49.right (80000000,160000000,694357794) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

theorem rows1_49_1 : Tested law f1_49 high1 f1_49.right := by
  refine tested [(14357794,160000000,760000000), (80000000,94357794,760000000), (80000000,160000000,694357794)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_49_1_0,rows1_49_1_1,rows1_49_1_2⟩

private theorem rows1_50_0_0 : testAt law f1_50 low1 f1_50.left (19406445,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_50_0_1 : testAt law f1_50 low1 f1_50.left (80000000,99406445,760000000) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_50_0_2 : testAt law f1_50 low1 f1_50.left (80000000,160000000,699406445) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

theorem rows1_50_0 : Tested law f1_50 low1 f1_50.left := by
  refine tested [(19406445,160000000,760000000), (80000000,99406445,760000000), (80000000,160000000,699406445)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_50_0_0,rows1_50_0_1,rows1_50_0_2⟩

private theorem rows1_50_1_0 : testAt law f1_50 high1 f1_50.right (19406445,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_50_1_1 : testAt law f1_50 high1 f1_50.right (80000000,99406445,760000000) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_50_1_2 : testAt law f1_50 high1 f1_50.right (80000000,160000000,699406445) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

theorem rows1_50_1 : Tested law f1_50 high1 f1_50.right := by
  refine tested [(19406445,160000000,760000000), (80000000,99406445,760000000), (80000000,160000000,699406445)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_50_1_0,rows1_50_1_1,rows1_50_1_2⟩

private theorem rows1_51_0_0 : testAt law f1_51 low1 f1_51.left (24456766,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_51_0_1 : testAt law f1_51 low1 f1_51.left (80000000,104456766,760000000) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_51_0_2 : testAt law f1_51 low1 f1_51.left (80000000,160000000,704456766) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

theorem rows1_51_0 : Tested law f1_51 low1 f1_51.left := by
  refine tested [(24456766,160000000,760000000), (80000000,104456766,760000000), (80000000,160000000,704456766)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_51_0_0,rows1_51_0_1,rows1_51_0_2⟩

private theorem rows1_51_1_0 : testAt law f1_51 high1 f1_51.right (24456766,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_51_1_1 : testAt law f1_51 high1 f1_51.right (80000000,104456766,760000000) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_51_1_2 : testAt law f1_51 high1 f1_51.right (80000000,160000000,704456766) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

theorem rows1_51_1 : Tested law f1_51 high1 f1_51.right := by
  refine tested [(24456766,160000000,760000000), (80000000,104456766,760000000), (80000000,160000000,704456766)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_51_1_0,rows1_51_1_1,rows1_51_1_2⟩

private theorem rows1_52_0_0 : testAt law f1_52 low1 f1_52.left (29215496,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_52_0_1 : testAt law f1_52 low1 f1_52.left (80000000,109215496,760000000) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_52_0_2 : testAt law f1_52 low1 f1_52.left (80000000,160000000,709215496) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

theorem rows1_52_0 : Tested law f1_52 low1 f1_52.left := by
  refine tested [(29215496,160000000,760000000), (80000000,109215496,760000000), (80000000,160000000,709215496)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_52_0_0,rows1_52_0_1,rows1_52_0_2⟩

private theorem rows1_52_1_0 : testAt law f1_52 high1 f1_52.right (29215496,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_52_1_1 : testAt law f1_52 high1 f1_52.right (80000000,109215496,760000000) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_52_1_2 : testAt law f1_52 high1 f1_52.right (80000000,160000000,709215496) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

theorem rows1_52_1 : Tested law f1_52 high1 f1_52.right := by
  refine tested [(29215496,160000000,760000000), (80000000,109215496,760000000), (80000000,160000000,709215496)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_52_1_0,rows1_52_1_1,rows1_52_1_2⟩

private theorem rows1_53_0_0 : testAt law f1_53 low1 f1_53.left (33905311,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_53_0_1 : testAt law f1_53 low1 f1_53.left (80000000,113905311,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_53_0_2 : testAt law f1_53 low1 f1_53.left (80000000,160000000,713905311) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

theorem rows1_53_0 : Tested law f1_53 low1 f1_53.left := by
  refine tested [(33905311,160000000,760000000), (80000000,113905311,760000000), (80000000,160000000,713905311)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_53_0_0,rows1_53_0_1,rows1_53_0_2⟩

private theorem rows1_53_1_0 : testAt law f1_53 high1 f1_53.right (33905311,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_53_1_1 : testAt law f1_53 high1 f1_53.right (80000000,113905311,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_53_1_2 : testAt law f1_53 high1 f1_53.right (80000000,160000000,713905311) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

theorem rows1_53_1 : Tested law f1_53 high1 f1_53.right := by
  refine tested [(33905311,160000000,760000000), (80000000,113905311,760000000), (80000000,160000000,713905311)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_53_1_0,rows1_53_1_1,rows1_53_1_2⟩

private theorem rows1_54_0_0 : testAt law f1_54 low1 f1_54.left (38614909,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_54_0_1 : testAt law f1_54 low1 f1_54.left (80000000,118614909,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_54_0_2 : testAt law f1_54 low1 f1_54.left (80000000,160000000,718614909) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

theorem rows1_54_0 : Tested law f1_54 low1 f1_54.left := by
  refine tested [(38614909,160000000,760000000), (80000000,118614909,760000000), (80000000,160000000,718614909)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_54_0_0,rows1_54_0_1,rows1_54_0_2⟩

private theorem rows1_54_1_0 : testAt law f1_54 high1 f1_54.right (38614909,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_54_1_1 : testAt law f1_54 high1 f1_54.right (80000000,118614909,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_54_1_2 : testAt law f1_54 high1 f1_54.right (80000000,160000000,718614909) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

theorem rows1_54_1 : Tested law f1_54 high1 f1_54.right := by
  refine tested [(38614909,160000000,760000000), (80000000,118614909,760000000), (80000000,160000000,718614909)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_54_1_0,rows1_54_1_1,rows1_54_1_2⟩

private theorem rows1_55_0_0 : testAt law f1_55 low1 f1_55.left (43451515,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_55_0_1 : testAt law f1_55 low1 f1_55.left (80000000,123451515,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_55_0_2 : testAt law f1_55 low1 f1_55.left (80000000,160000000,723451515) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

theorem rows1_55_0 : Tested law f1_55 low1 f1_55.left := by
  refine tested [(43451515,160000000,760000000), (80000000,123451515,760000000), (80000000,160000000,723451515)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_55_0_0,rows1_55_0_1,rows1_55_0_2⟩

private theorem rows1_55_1_0 : testAt law f1_55 high1 f1_55.right (43451515,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_55_1_1 : testAt law f1_55 high1 f1_55.right (80000000,123451515,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_55_1_2 : testAt law f1_55 high1 f1_55.right (80000000,160000000,723451515) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

theorem rows1_55_1 : Tested law f1_55 high1 f1_55.right := by
  refine tested [(43451515,160000000,760000000), (80000000,123451515,760000000), (80000000,160000000,723451515)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_55_1_0,rows1_55_1_1,rows1_55_1_2⟩

theorem rows1_56_0 : Tested law f1_56 low1 f1_56.left := by
  refine tested [(48390896,160000000,760000000), (80000000,128390896,760000000), (80000000,160000000,728390896)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows1_56_1 : Tested law f1_56 high1 f1_56.right := by
  refine tested [(48390896,160000000,760000000), (80000000,128390896,760000000), (80000000,160000000,728390896)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows1_57_0 : Tested law f1_57 low1 f1_57.left := by
  refine tested [(53144816,160000000,760000000), (80000000,133144816,760000000), (80000000,160000000,733144816)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows1_57_1 : Tested law f1_57 high1 f1_57.right := by
  refine tested [(53144816,160000000,760000000), (80000000,133144816,760000000), (80000000,160000000,733144816)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows1_58_0 : Tested law f1_58 low1 f1_58.left := by
  refine tested [(57670811,160000000,760000000), (80000000,137670811,760000000), (80000000,160000000,737670811)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows1_58_1 : Tested law f1_58 high1 f1_58.right := by
  refine tested [(57670811,160000000,760000000), (80000000,137670811,760000000), (80000000,160000000,737670811)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

private theorem rows1_59_0_0 : testAt law f1_59 low1 f1_59.left (61881122,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_59_0_1 : testAt law f1_59 low1 f1_59.left (80000000,141881122,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_59_0_2 : testAt law f1_59 low1 f1_59.left (80000000,160000000,741881122) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

theorem rows1_59_0 : Tested law f1_59 low1 f1_59.left := by
  refine tested [(61881122,160000000,760000000), (80000000,141881122,760000000), (80000000,160000000,741881122)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_59_0_0,rows1_59_0_1,rows1_59_0_2⟩

private theorem rows1_59_1_0 : testAt law f1_59 high1 f1_59.right (61881122,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_59_1_1 : testAt law f1_59 high1 f1_59.right (80000000,141881122,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_59_1_2 : testAt law f1_59 high1 f1_59.right (80000000,160000000,741881122) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

theorem rows1_59_1 : Tested law f1_59 high1 f1_59.right := by
  refine tested [(61881122,160000000,760000000), (80000000,141881122,760000000), (80000000,160000000,741881122)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_59_1_0,rows1_59_1_1,rows1_59_1_2⟩

private theorem rows1_60_0_0 : testAt law f1_60 low1 f1_60.left (65667008,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_60_0_1 : testAt law f1_60 low1 f1_60.left (80000000,145667008,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_60_0_2 : testAt law f1_60 low1 f1_60.left (80000000,160000000,745667008) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

theorem rows1_60_0 : Tested law f1_60 low1 f1_60.left := by
  refine tested [(65667008,160000000,760000000), (80000000,145667008,760000000), (80000000,160000000,745667008)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_60_0_0,rows1_60_0_1,rows1_60_0_2⟩

private theorem rows1_60_1_0 : testAt law f1_60 high1 f1_60.right (65667008,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_60_1_1 : testAt law f1_60 high1 f1_60.right (80000000,145667008,760000000) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_60_1_2 : testAt law f1_60 high1 f1_60.right (80000000,160000000,745667008) = true := by
  unfold testAt
  refine splitRows 10 (by decide +kernel) ?_
  decide +kernel

theorem rows1_60_1 : Tested law f1_60 high1 f1_60.right := by
  refine tested [(65667008,160000000,760000000), (80000000,145667008,760000000), (80000000,160000000,745667008)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_60_1_0,rows1_60_1_1,rows1_60_1_2⟩

private theorem rows1_61_0_0 : testAt law f1_61 low1 f1_61.left (69037714,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 9 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_61_0_1 : testAt law f1_61 low1 f1_61.left (80000000,149037714,760000000) = true := by
  unfold testAt
  refine splitRows 9 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_61_0_2 : testAt law f1_61 low1 f1_61.left (80000000,160000000,749037714) = true := by
  unfold testAt
  refine splitRows 9 (by decide +kernel) ?_
  decide +kernel

theorem rows1_61_0 : Tested law f1_61 low1 f1_61.left := by
  refine tested [(69037714,160000000,760000000), (80000000,149037714,760000000), (80000000,160000000,749037714)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_61_0_0,rows1_61_0_1,rows1_61_0_2⟩

private theorem rows1_61_1_0 : testAt law f1_61 high1 f1_61.right (69037714,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 9 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_61_1_1 : testAt law f1_61 high1 f1_61.right (80000000,149037714,760000000) = true := by
  unfold testAt
  refine splitRows 9 (by decide +kernel) ?_
  decide +kernel

private theorem rows1_61_1_2 : testAt law f1_61 high1 f1_61.right (80000000,160000000,749037714) = true := by
  unfold testAt
  refine splitRows 9 (by decide +kernel) ?_
  decide +kernel

theorem rows1_61_1 : Tested law f1_61 high1 f1_61.right := by
  refine tested [(69037714,160000000,760000000), (80000000,149037714,760000000), (80000000,160000000,749037714)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows1_61_1_0,rows1_61_1_1,rows1_61_1_2⟩


end
end N18.Triple
