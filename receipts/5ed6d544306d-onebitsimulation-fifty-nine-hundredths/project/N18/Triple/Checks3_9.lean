import N18.Triple.Frames3

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

private theorem rows3_5_1_0 : testAt law f3_5 high3 f3_5.right (0,0,14235728) = true := by
  unfold testAt
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  decide +kernel

private theorem rows3_5_1_1 : testAt law f3_5 high3 f3_5.right (0,14235728,0) = true := by
  unfold testAt
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  decide +kernel

private theorem rows3_5_1_2 : testAt law f3_5 high3 f3_5.right (14235728,0,0) = true := by
  unfold testAt
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  refine splitRows 9 (by decide +kernel) ?_
  decide +kernel

theorem rows3_5_1 : Tested law f3_5 high3 f3_5.right := by
  refine tested [(0,0,14235728), (0,14235728,0), (14235728,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows3_5_1_0,rows3_5_1_1,rows3_5_1_2⟩

private theorem rows3_6_0_0 : testAt law f3_6 low3 f3_6.left (0,0,17724405) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  refine splitRows 12 (by decide +kernel) ?_
  refine splitRows 12 (by decide +kernel) ?_
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

private theorem rows3_6_0_1 : testAt law f3_6 low3 f3_6.left (0,17724405,0) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  refine splitRows 12 (by decide +kernel) ?_
  refine splitRows 12 (by decide +kernel) ?_
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

private theorem rows3_6_0_2 : testAt law f3_6 low3 f3_6.left (17724405,0,0) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  refine splitRows 12 (by decide +kernel) ?_
  refine splitRows 12 (by decide +kernel) ?_
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

theorem rows3_6_0 : Tested law f3_6 low3 f3_6.left := by
  refine tested [(0,0,17724405), (0,17724405,0), (17724405,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows3_6_0_0,rows3_6_0_1,rows3_6_0_2⟩

private theorem rows3_6_1_0 : testAt law f3_6 high3 f3_6.right (0,0,17724405) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  refine splitRows 12 (by decide +kernel) ?_
  refine splitRows 12 (by decide +kernel) ?_
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

private theorem rows3_6_1_1 : testAt law f3_6 high3 f3_6.right (0,17724405,0) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  refine splitRows 12 (by decide +kernel) ?_
  refine splitRows 12 (by decide +kernel) ?_
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

private theorem rows3_6_1_2 : testAt law f3_6 high3 f3_6.right (17724405,0,0) = true := by
  unfold testAt
  refine splitRows 12 (by decide +kernel) ?_
  refine splitRows 12 (by decide +kernel) ?_
  refine splitRows 12 (by decide +kernel) ?_
  refine splitRows 12 (by decide +kernel) ?_
  decide +kernel

theorem rows3_6_1 : Tested law f3_6 high3 f3_6.right := by
  refine tested [(0,0,17724405), (0,17724405,0), (17724405,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows3_6_1_0,rows3_6_1_1,rows3_6_1_2⟩

private theorem rows3_7_0_0 : testAt law f3_7 low3 f3_7.left (0,0,24066880) = true := by
  unfold testAt
  refine splitRows 22 (by decide +kernel) ?_
  decide +kernel

private theorem rows3_7_0_1 : testAt law f3_7 low3 f3_7.left (0,24066880,0) = true := by
  unfold testAt
  refine splitRows 22 (by decide +kernel) ?_
  decide +kernel

private theorem rows3_7_0_2 : testAt law f3_7 low3 f3_7.left (24066880,0,0) = true := by
  unfold testAt
  refine splitRows 22 (by decide +kernel) ?_
  decide +kernel

theorem rows3_7_0 : Tested law f3_7 low3 f3_7.left := by
  refine tested [(0,0,24066880), (0,24066880,0), (24066880,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows3_7_0_0,rows3_7_0_1,rows3_7_0_2⟩

private theorem rows3_7_1_0 : testAt law f3_7 high3 f3_7.right (0,0,24066880) = true := by
  unfold testAt
  refine splitRows 22 (by decide +kernel) ?_
  decide +kernel

private theorem rows3_7_1_1 : testAt law f3_7 high3 f3_7.right (0,24066880,0) = true := by
  unfold testAt
  refine splitRows 22 (by decide +kernel) ?_
  decide +kernel

private theorem rows3_7_1_2 : testAt law f3_7 high3 f3_7.right (24066880,0,0) = true := by
  unfold testAt
  refine splitRows 22 (by decide +kernel) ?_
  decide +kernel

theorem rows3_7_1 : Tested law f3_7 high3 f3_7.right := by
  refine tested [(0,0,24066880), (0,24066880,0), (24066880,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows3_7_1_0,rows3_7_1_1,rows3_7_1_2⟩

theorem rows3_8_0 : Tested law f3_8 low3 f3_8.left := by
  refine tested [(0,0,36408911), (0,36408911,0), (36408911,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows3_8_1 : Tested law f3_8 high3 f3_8.right := by
  refine tested [(0,0,36408911), (0,36408911,0), (36408911,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows3_9_0 : Tested law f3_9 low3 f3_9.left := by
  refine tested [(0,0,59103129), (0,59103129,0), (59103129,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows3_9_1 : Tested law f3_9 high3 f3_9.right := by
  refine tested [(0,0,59103129), (0,59103129,0), (59103129,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows3_10_0 : Tested law f3_10 low3 f3_10.left := by
  refine tested [(0,0,80000000), (0,80000000,0), (80000000,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows3_10_1 : Tested law f3_10 high3 f3_10.right := by
  refine tested [(0,0,80000000), (0,80000000,0), (80000000,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows3_11_0 : Tested law f3_11 low3 f3_11.left := by
  refine tested [(0,0,138316808), (0,138316808,0), (80000000,0,58316808), (80000000,58316808,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows3_11_1 : Tested law f3_11 high3 f3_11.right := by
  refine tested [(0,0,138316808), (0,138316808,0), (80000000,0,58316808), (80000000,58316808,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows3_12_0 : Tested law f3_12 low3 f3_12.left := by
  refine tested [(0,0,160000000), (0,160000000,0), (80000000,0,80000000), (80000000,80000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows3_12_1 : Tested law f3_12 high3 f3_12.right := by
  refine tested [(0,0,160000000), (0,160000000,0), (80000000,0,80000000), (80000000,80000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows3_13_0 : Tested law f3_13 low3 f3_13.left := by
  refine tested [(0,0,240000000), (0,160000000,80000000), (80000000,0,160000000), (80000000,160000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows3_13_1 : Tested law f3_13 high3 f3_13.right := by
  refine tested [(0,0,240000000), (0,160000000,80000000), (80000000,0,160000000), (80000000,160000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows3_14_0 : Tested law f3_14 low3 f3_14.left := by
  refine tested [(0,0,320780806), (0,160000000,160780806), (80000000,0,240780806), (80000000,160000000,80780806)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows3_14_1 : Tested law f3_14 high3 f3_14.right := by
  refine tested [(0,0,320780806), (0,160000000,160780806), (80000000,0,240780806), (80000000,160000000,80780806)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows3_15_0 : Tested law f3_15 low3 f3_15.left := by
  refine tested [(0,0,398873306), (0,160000000,238873306), (80000000,0,318873306), (80000000,160000000,158873306)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows3_15_1 : Tested law f3_15 high3 f3_15.right := by
  refine tested [(0,0,398873306), (0,160000000,238873306), (80000000,0,318873306), (80000000,160000000,158873306)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows3_16_0 : Tested law f3_16 low3 f3_16.left := by
  refine tested [(0,0,469213586), (0,160000000,309213586), (80000000,0,389213586), (80000000,160000000,229213586)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows3_16_1 : Tested law f3_16 high3 f3_16.right := by
  refine tested [(0,0,469213586), (0,160000000,309213586), (80000000,0,389213586), (80000000,160000000,229213586)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows3_17_0 : Tested law f3_17 low3 f3_17.left := by
  refine tested [(0,0,534873660), (0,160000000,374873660), (80000000,0,454873660), (80000000,160000000,294873660)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows3_17_1 : Tested law f3_17 high3 f3_17.right := by
  refine tested [(0,0,534873660), (0,160000000,374873660), (80000000,0,454873660), (80000000,160000000,294873660)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows3_18_0 : Tested law f3_18 low3 f3_18.left := by
  refine tested [(0,0,590930645), (0,160000000,430930645), (80000000,0,510930645), (80000000,160000000,350930645)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows3_18_1 : Tested law f3_18 high3 f3_18.right := by
  refine tested [(0,0,590930645), (0,160000000,430930645), (80000000,0,510930645), (80000000,160000000,350930645)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows3_19_0 : Tested law f3_19 low3 f3_19.left := by
  refine tested [(0,0,646707689), (0,160000000,486707689), (80000000,0,566707689), (80000000,160000000,406707689)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows3_19_1 : Tested law f3_19 high3 f3_19.right := by
  refine tested [(0,0,646707689), (0,160000000,486707689), (80000000,0,566707689), (80000000,160000000,406707689)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows3_20_0 : Tested law f3_20 low3 f3_20.left := by
  refine tested [(0,0,707018424), (0,160000000,547018424), (80000000,0,627018424), (80000000,160000000,467018424)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows3_20_1 : Tested law f3_20 high3 f3_20.right := by
  refine tested [(0,0,707018424), (0,160000000,547018424), (80000000,0,627018424), (80000000,160000000,467018424)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows3_21_0 : Tested law f3_21 low3 f3_21.left := by
  refine tested [(0,0,760000000), (0,160000000,600000000), (80000000,0,680000000), (80000000,160000000,520000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows3_21_1 : Tested law f3_21 high3 f3_21.right := by
  refine tested [(0,0,760000000), (0,160000000,600000000), (80000000,0,680000000), (80000000,160000000,520000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows3_22_0 : Tested law f3_22 low3 f3_22.left := by
  refine tested [(0,38934810,760000000), (0,160000000,638934810), (38934810,0,760000000), (80000000,0,718934810), (80000000,160000000,558934810)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows3_22_1 : Tested law f3_22 high3 f3_22.right := by
  refine tested [(0,38934810,760000000), (0,160000000,638934810), (38934810,0,760000000), (80000000,0,718934810), (80000000,160000000,558934810)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows3_23_0 : Tested law f3_23 low3 f3_23.left := by
  refine tested [(0,69646119,760000000), (0,160000000,669646119), (69646119,0,760000000), (80000000,0,749646119), (80000000,160000000,589646119)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows3_23_1 : Tested law f3_23 high3 f3_23.right := by
  refine tested [(0,69646119,760000000), (0,160000000,669646119), (69646119,0,760000000), (80000000,0,749646119), (80000000,160000000,589646119)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows3_24_0 : Tested law f3_24 low3 f3_24.left := by
  refine tested [(0,80000000,760000000), (0,160000000,680000000), (80000000,0,760000000), (80000000,160000000,600000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows3_24_1 : Tested law f3_24 high3 f3_24.right := by
  refine tested [(0,80000000,760000000), (0,160000000,680000000), (80000000,0,760000000), (80000000,160000000,600000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows3_25_0 : Tested law f3_25 low3 f3_25.left := by
  refine tested [(0,103260371,760000000), (0,160000000,703260371), (80000000,23260371,760000000), (80000000,160000000,623260371)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows3_25_1 : Tested law f3_25 high3 f3_25.right := by
  refine tested [(0,103260371,760000000), (0,160000000,703260371), (80000000,23260371,760000000), (80000000,160000000,623260371)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows3_26_0 : Tested law f3_26 low3 f3_26.left := by
  refine tested [(0,124229021,760000000), (0,160000000,724229021), (80000000,44229021,760000000), (80000000,160000000,644229021)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel


end
end N18.Triple
