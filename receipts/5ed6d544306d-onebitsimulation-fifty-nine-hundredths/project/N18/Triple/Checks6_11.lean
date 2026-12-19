import N18.Triple.Frames6

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

theorem rows6_11_0 : Tested law f6_11 low6 f6_11.left := by
  refine tested [(0,0,36291547), (0,36291547,0), (36291547,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows6_11_1 : Tested law f6_11 high6 f6_11.right := by
  refine tested [(0,0,36291547), (0,36291547,0), (36291547,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows6_12_0 : Tested law f6_12 low6 f6_12.left := by
  refine tested [(0,0,54262546), (0,54262546,0), (54262546,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows6_12_1 : Tested law f6_12 high6 f6_12.right := by
  refine tested [(0,0,54262546), (0,54262546,0), (54262546,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows6_13_0 : Tested law f6_13 low6 f6_13.left := by
  refine tested [(0,0,80000000), (0,80000000,0), (80000000,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows6_13_1 : Tested law f6_13 high6 f6_13.right := by
  refine tested [(0,0,80000000), (0,80000000,0), (80000000,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows6_14_0 : Tested law f6_14 low6 f6_14.left := by
  refine tested [(0,0,102557727), (0,102557727,0), (80000000,0,22557727), (80000000,22557727,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_14_1 : Tested law f6_14 high6 f6_14.right := by
  refine tested [(0,0,102557727), (0,102557727,0), (80000000,0,22557727), (80000000,22557727,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_15_0 : Tested law f6_15 low6 f6_15.left := by
  refine tested [(0,0,117267471), (0,117267471,0), (80000000,0,37267471), (80000000,37267471,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_15_1 : Tested law f6_15 high6 f6_15.right := by
  refine tested [(0,0,117267471), (0,117267471,0), (80000000,0,37267471), (80000000,37267471,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_16_0 : Tested law f6_16 low6 f6_16.left := by
  refine tested [(0,0,129653475), (0,129653475,0), (80000000,0,49653475), (80000000,49653475,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_16_1 : Tested law f6_16 high6 f6_16.right := by
  refine tested [(0,0,129653475), (0,129653475,0), (80000000,0,49653475), (80000000,49653475,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_17_0 : Tested law f6_17 low6 f6_17.left := by
  refine tested [(0,0,140665997), (0,140665997,0), (80000000,0,60665997), (80000000,60665997,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_17_1 : Tested law f6_17 high6 f6_17.right := by
  refine tested [(0,0,140665997), (0,140665997,0), (80000000,0,60665997), (80000000,60665997,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_18_0 : Tested law f6_18 low6 f6_18.left := by
  refine tested [(0,0,151096840), (0,151096840,0), (80000000,0,71096840), (80000000,71096840,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_18_1 : Tested law f6_18 high6 f6_18.right := by
  refine tested [(0,0,151096840), (0,151096840,0), (80000000,0,71096840), (80000000,71096840,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_19_0 : Tested law f6_19 low6 f6_19.left := by
  refine tested [(0,0,160000000), (0,160000000,0), (80000000,0,80000000), (80000000,80000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_19_1 : Tested law f6_19 high6 f6_19.right := by
  refine tested [(0,0,160000000), (0,160000000,0), (80000000,0,80000000), (80000000,80000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_20_0 : Tested law f6_20 low6 f6_20.left := by
  refine tested [(0,0,173413801), (0,160000000,13413801), (13413801,160000000,0), (80000000,0,93413801), (80000000,93413801,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_20_1 : Tested law f6_20 high6 f6_20.right := by
  refine tested [(0,0,173413801), (0,160000000,13413801), (13413801,160000000,0), (80000000,0,93413801), (80000000,93413801,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_21_0 : Tested law f6_21 low6 f6_21.left := by
  refine tested [(0,0,191378941), (0,160000000,31378941), (31378941,160000000,0), (80000000,0,111378941), (80000000,111378941,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_21_1 : Tested law f6_21 high6 f6_21.right := by
  refine tested [(0,0,191378941), (0,160000000,31378941), (31378941,160000000,0), (80000000,0,111378941), (80000000,111378941,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_22_0 : Tested law f6_22 low6 f6_22.left := by
  refine tested [(0,0,213094848), (0,160000000,53094848), (53094848,160000000,0), (80000000,0,133094848), (80000000,133094848,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_22_1 : Tested law f6_22 high6 f6_22.right := by
  refine tested [(0,0,213094848), (0,160000000,53094848), (53094848,160000000,0), (80000000,0,133094848), (80000000,133094848,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_23_0 : Tested law f6_23 low6 f6_23.left := by
  refine tested [(0,0,235960189), (0,160000000,75960189), (75960189,160000000,0), (80000000,0,155960189), (80000000,155960189,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_23_1 : Tested law f6_23 high6 f6_23.right := by
  refine tested [(0,0,235960189), (0,160000000,75960189), (75960189,160000000,0), (80000000,0,155960189), (80000000,155960189,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_24_0 : Tested law f6_24 low6 f6_24.left := by
  refine tested [(0,0,240000000), (0,160000000,80000000), (80000000,0,160000000), (80000000,160000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_24_1 : Tested law f6_24 high6 f6_24.right := by
  refine tested [(0,0,240000000), (0,160000000,80000000), (80000000,0,160000000), (80000000,160000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_25_0 : Tested law f6_25 low6 f6_25.left := by
  refine tested [(0,0,276716792), (0,160000000,116716792), (80000000,0,196716792), (80000000,160000000,36716792)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_25_1 : Tested law f6_25 high6 f6_25.right := by
  refine tested [(0,0,276716792), (0,160000000,116716792), (80000000,0,196716792), (80000000,160000000,36716792)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_26_0 : Tested law f6_26 low6 f6_26.left := by
  refine tested [(0,0,314699304), (0,160000000,154699304), (80000000,0,234699304), (80000000,160000000,74699304)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_26_1 : Tested law f6_26 high6 f6_26.right := by
  refine tested [(0,0,314699304), (0,160000000,154699304), (80000000,0,234699304), (80000000,160000000,74699304)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_27_0 : Tested law f6_27 low6 f6_27.left := by
  refine tested [(0,0,363759649), (0,160000000,203759649), (80000000,0,283759649), (80000000,160000000,123759649)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_27_1 : Tested law f6_27 high6 f6_27.right := by
  refine tested [(0,0,363759649), (0,160000000,203759649), (80000000,0,283759649), (80000000,160000000,123759649)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_28_0 : Tested law f6_28 low6 f6_28.left := by
  refine tested [(0,0,401215754), (0,160000000,241215754), (80000000,0,321215754), (80000000,160000000,161215754)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_28_1 : Tested law f6_28 high6 f6_28.right := by
  refine tested [(0,0,401215754), (0,160000000,241215754), (80000000,0,321215754), (80000000,160000000,161215754)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_29_0 : Tested law f6_29 low6 f6_29.left := by
  refine tested [(0,0,439750209), (0,160000000,279750209), (80000000,0,359750209), (80000000,160000000,199750209)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_29_1 : Tested law f6_29 high6 f6_29.right := by
  refine tested [(0,0,439750209), (0,160000000,279750209), (80000000,0,359750209), (80000000,160000000,199750209)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_30_0 : Tested law f6_30 low6 f6_30.left := by
  refine tested [(0,0,483800561), (0,160000000,323800561), (80000000,0,403800561), (80000000,160000000,243800561)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_30_1 : Tested law f6_30 high6 f6_30.right := by
  refine tested [(0,0,483800561), (0,160000000,323800561), (80000000,0,403800561), (80000000,160000000,243800561)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_31_0 : Tested law f6_31 low6 f6_31.left := by
  refine tested [(0,0,535001978), (0,160000000,375001978), (80000000,0,455001978), (80000000,160000000,295001978)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_31_1 : Tested law f6_31 high6 f6_31.right := by
  refine tested [(0,0,535001978), (0,160000000,375001978), (80000000,0,455001978), (80000000,160000000,295001978)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_32_0 : Tested law f6_32 low6 f6_32.left := by
  refine tested [(0,0,601784113), (0,160000000,441784113), (80000000,0,521784113), (80000000,160000000,361784113)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_32_1 : Tested law f6_32 high6 f6_32.right := by
  refine tested [(0,0,601784113), (0,160000000,441784113), (80000000,0,521784113), (80000000,160000000,361784113)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_33_0 : Tested law f6_33 low6 f6_33.left := by
  refine tested [(0,0,677674993), (0,160000000,517674993), (80000000,0,597674993), (80000000,160000000,437674993)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_33_1 : Tested law f6_33 high6 f6_33.right := by
  refine tested [(0,0,677674993), (0,160000000,517674993), (80000000,0,597674993), (80000000,160000000,437674993)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_34_0 : Tested law f6_34 low6 f6_34.left := by
  refine tested [(0,0,760000000), (0,160000000,600000000), (80000000,0,680000000), (80000000,160000000,520000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_34_1 : Tested law f6_34 high6 f6_34.right := by
  refine tested [(0,0,760000000), (0,160000000,600000000), (80000000,0,680000000), (80000000,160000000,520000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_35_0 : Tested law f6_35 low6 f6_35.left := by
  refine tested [(0,68802927,760000000), (0,160000000,668802927), (68802927,0,760000000), (80000000,0,748802927), (80000000,160000000,588802927)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_35_1 : Tested law f6_35 high6 f6_35.right := by
  refine tested [(0,68802927,760000000), (0,160000000,668802927), (68802927,0,760000000), (80000000,0,748802927), (80000000,160000000,588802927)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_36_0 : Tested law f6_36 low6 f6_36.left := by
  refine tested [(0,80000000,760000000), (0,160000000,680000000), (80000000,0,760000000), (80000000,160000000,600000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_36_1 : Tested law f6_36 high6 f6_36.right := by
  refine tested [(0,80000000,760000000), (0,160000000,680000000), (80000000,0,760000000), (80000000,160000000,600000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_37_0 : Tested law f6_37 low6 f6_37.left := by
  refine tested [(0,134458956,760000000), (0,160000000,734458956), (80000000,54458956,760000000), (80000000,160000000,654458956)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_37_1 : Tested law f6_37 high6 f6_37.right := by
  refine tested [(0,134458956,760000000), (0,160000000,734458956), (80000000,54458956,760000000), (80000000,160000000,654458956)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows6_38_0 : Tested law f6_38 low6 f6_38.left := by
  refine tested [(0,160000000,760000000), (80000000,80000000,760000000), (80000000,160000000,680000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows6_38_1 : Tested law f6_38 high6 f6_38.right := by
  refine tested [(0,160000000,760000000), (80000000,80000000,760000000), (80000000,160000000,680000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows6_39_0 : Tested law f6_39 low6 f6_39.left := by
  refine tested [(30150784,160000000,760000000), (80000000,110150784,760000000), (80000000,160000000,710150784)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows6_39_1 : Tested law f6_39 high6 f6_39.right := by
  refine tested [(30150784,160000000,760000000), (80000000,110150784,760000000), (80000000,160000000,710150784)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows6_40_0 : Tested law f6_40 low6 f6_40.left := by
  refine tested [(52526007,160000000,760000000), (80000000,132526007,760000000), (80000000,160000000,732526007)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows6_40_1 : Tested law f6_40 high6 f6_40.right := by
  refine tested [(52526007,160000000,760000000), (80000000,132526007,760000000), (80000000,160000000,732526007)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows6_41_0 : Tested law f6_41 low6 f6_41.left := by
  refine tested [(66987687,160000000,760000000), (80000000,146987687,760000000), (80000000,160000000,746987687)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows6_41_1 : Tested law f6_41 high6 f6_41.right := by
  refine tested [(66987687,160000000,760000000), (80000000,146987687,760000000), (80000000,160000000,746987687)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows6_42_0 : Tested law f6_42 low6 f6_42.left := by
  refine tested [(76480543,160000000,760000000), (80000000,156480543,760000000), (80000000,160000000,756480543)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows6_42_1 : Tested law f6_42 high6 f6_42.right := by
  refine tested [(76480543,160000000,760000000), (80000000,156480543,760000000), (80000000,160000000,756480543)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows6_43_0 : Tested law f6_43 low6 f6_43.left := by
  refine tested [(78000000,160000000,760000000), (80000000,158000000,760000000), (80000000,160000000,758000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows6_43_1 : Tested law f6_43 high6 f6_43.right := by
  refine tested [(78000000,160000000,760000000), (80000000,158000000,760000000), (80000000,160000000,758000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel


end
end N18.Triple
