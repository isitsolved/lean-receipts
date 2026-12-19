import N18.Triple.Frames7

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

private theorem rows7_10_1_0 : testAt law f7_10 high7 f7_10.right (0,0,31696999) = true := by
  unfold testAt
  refine splitRows 21 (by decide +kernel) ?_
  decide +kernel

private theorem rows7_10_1_1 : testAt law f7_10 high7 f7_10.right (0,31696999,0) = true := by
  unfold testAt
  refine splitRows 21 (by decide +kernel) ?_
  decide +kernel

private theorem rows7_10_1_2 : testAt law f7_10 high7 f7_10.right (31696999,0,0) = true := by
  unfold testAt
  refine splitRows 21 (by decide +kernel) ?_
  decide +kernel

theorem rows7_10_1 : Tested law f7_10 high7 f7_10.right := by
  refine tested [(0,0,31696999), (0,31696999,0), (31696999,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows7_10_1_0,rows7_10_1_1,rows7_10_1_2⟩

theorem rows7_11_0 : Tested law f7_11 low7 f7_11.left := by
  refine tested [(0,0,46263931), (0,46263931,0), (46263931,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows7_11_1 : Tested law f7_11 high7 f7_11.right := by
  refine tested [(0,0,46263931), (0,46263931,0), (46263931,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows7_12_0 : Tested law f7_12 low7 f7_12.left := by
  refine tested [(0,0,71086175), (0,71086175,0), (71086175,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows7_12_1 : Tested law f7_12 high7 f7_12.right := by
  refine tested [(0,0,71086175), (0,71086175,0), (71086175,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows7_13_0 : Tested law f7_13 low7 f7_13.left := by
  refine tested [(0,0,80000000), (0,80000000,0), (80000000,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows7_13_1 : Tested law f7_13 high7 f7_13.right := by
  refine tested [(0,0,80000000), (0,80000000,0), (80000000,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows7_14_0 : Tested law f7_14 low7 f7_14.left := by
  refine tested [(0,0,103710278), (0,103710278,0), (80000000,0,23710278), (80000000,23710278,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_14_1 : Tested law f7_14 high7 f7_14.right := by
  refine tested [(0,0,103710278), (0,103710278,0), (80000000,0,23710278), (80000000,23710278,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_15_0 : Tested law f7_15 low7 f7_15.left := by
  refine tested [(0,0,119603043), (0,119603043,0), (80000000,0,39603043), (80000000,39603043,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_15_1 : Tested law f7_15 high7 f7_15.right := by
  refine tested [(0,0,119603043), (0,119603043,0), (80000000,0,39603043), (80000000,39603043,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_16_0 : Tested law f7_16 low7 f7_16.left := by
  refine tested [(0,0,133409375), (0,133409375,0), (80000000,0,53409375), (80000000,53409375,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_16_1 : Tested law f7_16 high7 f7_16.right := by
  refine tested [(0,0,133409375), (0,133409375,0), (80000000,0,53409375), (80000000,53409375,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_17_0 : Tested law f7_17 low7 f7_17.left := by
  refine tested [(0,0,146149660), (0,146149660,0), (80000000,0,66149660), (80000000,66149660,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_17_1 : Tested law f7_17 high7 f7_17.right := by
  refine tested [(0,0,146149660), (0,146149660,0), (80000000,0,66149660), (80000000,66149660,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_18_0 : Tested law f7_18 low7 f7_18.left := by
  refine tested [(0,0,160000000), (0,160000000,0), (80000000,0,80000000), (80000000,80000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_18_1 : Tested law f7_18 high7 f7_18.right := by
  refine tested [(0,0,160000000), (0,160000000,0), (80000000,0,80000000), (80000000,80000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_19_0 : Tested law f7_19 low7 f7_19.left := by
  refine tested [(0,0,176346442), (0,160000000,16346442), (16346442,160000000,0), (80000000,0,96346442), (80000000,96346442,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_19_1 : Tested law f7_19 high7 f7_19.right := by
  refine tested [(0,0,176346442), (0,160000000,16346442), (16346442,160000000,0), (80000000,0,96346442), (80000000,96346442,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_20_0 : Tested law f7_20 low7 f7_20.left := by
  refine tested [(0,0,197304712), (0,160000000,37304712), (37304712,160000000,0), (80000000,0,117304712), (80000000,117304712,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_20_1 : Tested law f7_20 high7 f7_20.right := by
  refine tested [(0,0,197304712), (0,160000000,37304712), (37304712,160000000,0), (80000000,0,117304712), (80000000,117304712,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_21_0 : Tested law f7_21 low7 f7_21.left := by
  refine tested [(0,0,221631109), (0,160000000,61631109), (61631109,160000000,0), (80000000,0,141631109), (80000000,141631109,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_21_1 : Tested law f7_21 high7 f7_21.right := by
  refine tested [(0,0,221631109), (0,160000000,61631109), (61631109,160000000,0), (80000000,0,141631109), (80000000,141631109,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_22_0 : Tested law f7_22 low7 f7_22.left := by
  refine tested [(0,0,240000000), (0,160000000,80000000), (80000000,0,160000000), (80000000,160000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_22_1 : Tested law f7_22 high7 f7_22.right := by
  refine tested [(0,0,240000000), (0,160000000,80000000), (80000000,0,160000000), (80000000,160000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_23_0 : Tested law f7_23 low7 f7_23.left := by
  refine tested [(0,0,273949258), (0,160000000,113949258), (80000000,0,193949258), (80000000,160000000,33949258)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_23_1 : Tested law f7_23 high7 f7_23.right := by
  refine tested [(0,0,273949258), (0,160000000,113949258), (80000000,0,193949258), (80000000,160000000,33949258)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_24_0 : Tested law f7_24 low7 f7_24.left := by
  refine tested [(0,0,313501825), (0,160000000,153501825), (80000000,0,233501825), (80000000,160000000,73501825)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_24_1 : Tested law f7_24 high7 f7_24.right := by
  refine tested [(0,0,313501825), (0,160000000,153501825), (80000000,0,233501825), (80000000,160000000,73501825)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_25_0 : Tested law f7_25 low7 f7_25.left := by
  refine tested [(0,0,364809590), (0,160000000,204809590), (80000000,0,284809590), (80000000,160000000,124809590)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_25_1 : Tested law f7_25 high7 f7_25.right := by
  refine tested [(0,0,364809590), (0,160000000,204809590), (80000000,0,284809590), (80000000,160000000,124809590)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_26_0 : Tested law f7_26 low7 f7_26.left := by
  refine tested [(0,0,403881917), (0,160000000,243881917), (80000000,0,323881917), (80000000,160000000,163881917)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_26_1 : Tested law f7_26 high7 f7_26.right := by
  refine tested [(0,0,403881917), (0,160000000,243881917), (80000000,0,323881917), (80000000,160000000,163881917)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_27_0 : Tested law f7_27 low7 f7_27.left := by
  refine tested [(0,0,444619698), (0,160000000,284619698), (80000000,0,364619698), (80000000,160000000,204619698)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_27_1 : Tested law f7_27 high7 f7_27.right := by
  refine tested [(0,0,444619698), (0,160000000,284619698), (80000000,0,364619698), (80000000,160000000,204619698)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_28_0 : Tested law f7_28 low7 f7_28.left := by
  refine tested [(0,0,491190455), (0,160000000,331190455), (80000000,0,411190455), (80000000,160000000,251190455)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_28_1 : Tested law f7_28 high7 f7_28.right := by
  refine tested [(0,0,491190455), (0,160000000,331190455), (80000000,0,411190455), (80000000,160000000,251190455)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_29_0 : Tested law f7_29 low7 f7_29.left := by
  refine tested [(0,0,545119530), (0,160000000,385119530), (80000000,0,465119530), (80000000,160000000,305119530)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_29_1 : Tested law f7_29 high7 f7_29.right := by
  refine tested [(0,0,545119530), (0,160000000,385119530), (80000000,0,465119530), (80000000,160000000,305119530)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_30_0 : Tested law f7_30 low7 f7_30.left := by
  refine tested [(0,0,615017431), (0,160000000,455017431), (80000000,0,535017431), (80000000,160000000,375017431)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_30_1 : Tested law f7_30 high7 f7_30.right := by
  refine tested [(0,0,615017431), (0,160000000,455017431), (80000000,0,535017431), (80000000,160000000,375017431)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_31_0 : Tested law f7_31 low7 f7_31.left := by
  refine tested [(0,0,693696836), (0,160000000,533696836), (80000000,0,613696836), (80000000,160000000,453696836)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_31_1 : Tested law f7_31 high7 f7_31.right := by
  refine tested [(0,0,693696836), (0,160000000,533696836), (80000000,0,613696836), (80000000,160000000,453696836)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_32_0 : Tested law f7_32 low7 f7_32.left := by
  refine tested [(0,0,760000000), (0,160000000,600000000), (80000000,0,680000000), (80000000,160000000,520000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_32_1 : Tested law f7_32 high7 f7_32.right := by
  refine tested [(0,0,760000000), (0,160000000,600000000), (80000000,0,680000000), (80000000,160000000,520000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_33_0 : Tested law f7_33 low7 f7_33.left := by
  refine tested [(0,69422791,760000000), (0,160000000,669422791), (69422791,0,760000000), (80000000,0,749422791), (80000000,160000000,589422791)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_33_1 : Tested law f7_33 high7 f7_33.right := by
  refine tested [(0,69422791,760000000), (0,160000000,669422791), (69422791,0,760000000), (80000000,0,749422791), (80000000,160000000,589422791)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_34_0 : Tested law f7_34 low7 f7_34.left := by
  refine tested [(0,80000000,760000000), (0,160000000,680000000), (80000000,0,760000000), (80000000,160000000,600000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_34_1 : Tested law f7_34 high7 f7_34.right := by
  refine tested [(0,80000000,760000000), (0,160000000,680000000), (80000000,0,760000000), (80000000,160000000,600000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_35_0 : Tested law f7_35 low7 f7_35.left := by
  refine tested [(0,135049659,760000000), (0,160000000,735049659), (80000000,55049659,760000000), (80000000,160000000,655049659)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_35_1 : Tested law f7_35 high7 f7_35.right := by
  refine tested [(0,135049659,760000000), (0,160000000,735049659), (80000000,55049659,760000000), (80000000,160000000,655049659)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows7_36_0 : Tested law f7_36 low7 f7_36.left := by
  refine tested [(0,160000000,760000000), (80000000,80000000,760000000), (80000000,160000000,680000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows7_36_1 : Tested law f7_36 high7 f7_36.right := by
  refine tested [(0,160000000,760000000), (80000000,80000000,760000000), (80000000,160000000,680000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows7_37_0 : Tested law f7_37 low7 f7_37.left := by
  refine tested [(30269162,160000000,760000000), (80000000,110269162,760000000), (80000000,160000000,710269162)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows7_37_1 : Tested law f7_37 high7 f7_37.right := by
  refine tested [(30269162,160000000,760000000), (80000000,110269162,760000000), (80000000,160000000,710269162)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows7_38_0 : Tested law f7_38 low7 f7_38.left := by
  refine tested [(52796484,160000000,760000000), (80000000,132796484,760000000), (80000000,160000000,732796484)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows7_38_1 : Tested law f7_38 high7 f7_38.right := by
  refine tested [(52796484,160000000,760000000), (80000000,132796484,760000000), (80000000,160000000,732796484)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows7_39_0 : Tested law f7_39 low7 f7_39.left := by
  refine tested [(67212780,160000000,760000000), (80000000,147212780,760000000), (80000000,160000000,747212780)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows7_39_1 : Tested law f7_39 high7 f7_39.right := by
  refine tested [(67212780,160000000,760000000), (80000000,147212780,760000000), (80000000,160000000,747212780)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows7_40_0 : Tested law f7_40 low7 f7_40.left := by
  refine tested [(78000000,160000000,760000000), (80000000,158000000,760000000), (80000000,160000000,758000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows7_40_1 : Tested law f7_40 high7 f7_40.right := by
  refine tested [(78000000,160000000,760000000), (80000000,158000000,760000000), (80000000,160000000,758000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel


end
end N18.Triple
