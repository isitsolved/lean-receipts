import N18.Triple.Frames2

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

private theorem rows2_5_1_0 : testAt law f2_5 high2 f2_5.right (0,0,13646163) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows2_5_1_1 : testAt law f2_5 high2 f2_5.right (0,13646163,0) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows2_5_1_2 : testAt law f2_5 high2 f2_5.right (13646163,0,0) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

theorem rows2_5_1 : Tested law f2_5 high2 f2_5.right := by
  refine tested [(0,0,13646163), (0,13646163,0), (13646163,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows2_5_1_0,rows2_5_1_1,rows2_5_1_2⟩

private theorem rows2_6_0_0 : testAt law f2_6 low2 f2_6.left (0,0,16772735) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows2_6_0_1 : testAt law f2_6 low2 f2_6.left (0,16772735,0) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows2_6_0_2 : testAt law f2_6 low2 f2_6.left (16772735,0,0) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

theorem rows2_6_0 : Tested law f2_6 low2 f2_6.left := by
  refine tested [(0,0,16772735), (0,16772735,0), (16772735,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows2_6_0_0,rows2_6_0_1,rows2_6_0_2⟩

private theorem rows2_6_1_0 : testAt law f2_6 high2 f2_6.right (0,0,16772735) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows2_6_1_1 : testAt law f2_6 high2 f2_6.right (0,16772735,0) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

private theorem rows2_6_1_2 : testAt law f2_6 high2 f2_6.right (16772735,0,0) = true := by
  unfold testAt
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  refine splitRows 11 (by decide +kernel) ?_
  decide +kernel

theorem rows2_6_1 : Tested law f2_6 high2 f2_6.right := by
  refine tested [(0,0,16772735), (0,16772735,0), (16772735,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows2_6_1_0,rows2_6_1_1,rows2_6_1_2⟩

private theorem rows2_7_0_0 : testAt law f2_7 low2 f2_7.left (0,0,22208156) = true := by
  unfold testAt
  refine splitRows 19 (by decide +kernel) ?_
  refine splitRows 19 (by decide +kernel) ?_
  decide +kernel

private theorem rows2_7_0_1 : testAt law f2_7 low2 f2_7.left (0,22208156,0) = true := by
  unfold testAt
  refine splitRows 19 (by decide +kernel) ?_
  refine splitRows 19 (by decide +kernel) ?_
  decide +kernel

private theorem rows2_7_0_2 : testAt law f2_7 low2 f2_7.left (22208156,0,0) = true := by
  unfold testAt
  refine splitRows 19 (by decide +kernel) ?_
  refine splitRows 19 (by decide +kernel) ?_
  decide +kernel

theorem rows2_7_0 : Tested law f2_7 low2 f2_7.left := by
  refine tested [(0,0,22208156), (0,22208156,0), (22208156,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows2_7_0_0,rows2_7_0_1,rows2_7_0_2⟩

private theorem rows2_7_1_0 : testAt law f2_7 high2 f2_7.right (0,0,22208156) = true := by
  unfold testAt
  refine splitRows 19 (by decide +kernel) ?_
  refine splitRows 19 (by decide +kernel) ?_
  decide +kernel

private theorem rows2_7_1_1 : testAt law f2_7 high2 f2_7.right (0,22208156,0) = true := by
  unfold testAt
  refine splitRows 19 (by decide +kernel) ?_
  refine splitRows 19 (by decide +kernel) ?_
  decide +kernel

private theorem rows2_7_1_2 : testAt law f2_7 high2 f2_7.right (22208156,0,0) = true := by
  unfold testAt
  refine splitRows 19 (by decide +kernel) ?_
  refine splitRows 19 (by decide +kernel) ?_
  decide +kernel

theorem rows2_7_1 : Tested law f2_7 high2 f2_7.right := by
  refine tested [(0,0,22208156), (0,22208156,0), (22208156,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows2_7_1_0,rows2_7_1_1,rows2_7_1_2⟩

theorem rows2_8_0 : Tested law f2_8 low2 f2_8.left := by
  refine tested [(0,0,32684814), (0,32684814,0), (32684814,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows2_8_1 : Tested law f2_8 high2 f2_8.right := by
  refine tested [(0,0,32684814), (0,32684814,0), (32684814,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows2_9_0 : Tested law f2_9 low2 f2_9.left := by
  refine tested [(0,0,53414607), (0,53414607,0), (53414607,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows2_9_1 : Tested law f2_9 high2 f2_9.right := by
  refine tested [(0,0,53414607), (0,53414607,0), (53414607,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows2_10_0 : Tested law f2_10 low2 f2_10.left := by
  refine tested [(0,0,80000000), (0,80000000,0), (80000000,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows2_10_1 : Tested law f2_10 high2 f2_10.right := by
  refine tested [(0,0,80000000), (0,80000000,0), (80000000,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows2_11_0 : Tested law f2_11 low2 f2_11.left := by
  refine tested [(0,0,137525042), (0,137525042,0), (80000000,0,57525042), (80000000,57525042,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows2_11_1 : Tested law f2_11 high2 f2_11.right := by
  refine tested [(0,0,137525042), (0,137525042,0), (80000000,0,57525042), (80000000,57525042,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows2_12_0 : Tested law f2_12 low2 f2_12.left := by
  refine tested [(0,0,160000000), (0,160000000,0), (80000000,0,80000000), (80000000,80000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows2_12_1 : Tested law f2_12 high2 f2_12.right := by
  refine tested [(0,0,160000000), (0,160000000,0), (80000000,0,80000000), (80000000,80000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows2_13_0 : Tested law f2_13 low2 f2_13.left := by
  refine tested [(0,0,240000000), (0,160000000,80000000), (80000000,0,160000000), (80000000,160000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows2_13_1 : Tested law f2_13 high2 f2_13.right := by
  refine tested [(0,0,240000000), (0,160000000,80000000), (80000000,0,160000000), (80000000,160000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows2_14_0 : Tested law f2_14 low2 f2_14.left := by
  refine tested [(0,0,317825380), (0,160000000,157825380), (80000000,0,237825380), (80000000,160000000,77825380)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows2_14_1 : Tested law f2_14 high2 f2_14.right := by
  refine tested [(0,0,317825380), (0,160000000,157825380), (80000000,0,237825380), (80000000,160000000,77825380)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows2_15_0 : Tested law f2_15 low2 f2_15.left := by
  refine tested [(0,0,392409539), (0,160000000,232409539), (80000000,0,312409539), (80000000,160000000,152409539)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows2_15_1 : Tested law f2_15 high2 f2_15.right := by
  refine tested [(0,0,392409539), (0,160000000,232409539), (80000000,0,312409539), (80000000,160000000,152409539)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows2_16_0 : Tested law f2_16 low2 f2_16.left := by
  refine tested [(0,0,458839197), (0,160000000,298839197), (80000000,0,378839197), (80000000,160000000,218839197)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows2_16_1 : Tested law f2_16 high2 f2_16.right := by
  refine tested [(0,0,458839197), (0,160000000,298839197), (80000000,0,378839197), (80000000,160000000,218839197)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows2_17_0 : Tested law f2_17 low2 f2_17.left := by
  refine tested [(0,0,521227734), (0,160000000,361227734), (80000000,0,441227734), (80000000,160000000,281227734)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows2_17_1 : Tested law f2_17 high2 f2_17.right := by
  refine tested [(0,0,521227734), (0,160000000,361227734), (80000000,0,441227734), (80000000,160000000,281227734)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows2_18_0 : Tested law f2_18 low2 f2_18.left := by
  refine tested [(0,0,574179674), (0,160000000,414179674), (80000000,0,494179674), (80000000,160000000,334179674)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows2_18_1 : Tested law f2_18 high2 f2_18.right := by
  refine tested [(0,0,574179674), (0,160000000,414179674), (80000000,0,494179674), (80000000,160000000,334179674)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows2_19_0 : Tested law f2_19 low2 f2_19.left := by
  refine tested [(0,0,625000518), (0,160000000,465000518), (80000000,0,545000518), (80000000,160000000,385000518)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel


end
end N18.Triple
