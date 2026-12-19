import N18.Triple.Frames10

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

theorem rows10_1_0 : Tested law f10_1 low10 f10_1.left := by
  refine tested [(0,0,4000000), (0,4000000,0), (4000000,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows10_1_1 : Tested law f10_1 high10 f10_1.right := by
  refine tested [(0,0,4000000), (0,4000000,0), (4000000,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows10_2_0 : Tested law f10_2 low10 f10_2.left := by
  refine tested [(0,0,17596305), (0,17596305,0), (17596305,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows10_2_1 : Tested law f10_2 high10 f10_2.right := by
  refine tested [(0,0,17596305), (0,17596305,0), (17596305,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows10_3_0 : Tested law f10_3 low10 f10_3.left := by
  refine tested [(0,0,38391703), (0,38391703,0), (38391703,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows10_3_1 : Tested law f10_3 high10 f10_3.right := by
  refine tested [(0,0,38391703), (0,38391703,0), (38391703,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows10_4_0 : Tested law f10_4 low10 f10_4.left := by
  refine tested [(0,0,59684886), (0,59684886,0), (59684886,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows10_4_1 : Tested law f10_4 high10 f10_4.right := by
  refine tested [(0,0,59684886), (0,59684886,0), (59684886,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows10_5_0 : Tested law f10_5 low10 f10_5.left := by
  refine tested [(0,0,80000000), (0,80000000,0), (80000000,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows10_5_1 : Tested law f10_5 high10 f10_5.right := by
  refine tested [(0,0,80000000), (0,80000000,0), (80000000,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows10_6_0 : Tested law f10_6 low10 f10_6.left := by
  refine tested [(0,0,95918296), (0,95918296,0), (80000000,0,15918296), (80000000,15918296,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_6_1 : Tested law f10_6 high10 f10_6.right := by
  refine tested [(0,0,95918296), (0,95918296,0), (80000000,0,15918296), (80000000,15918296,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_7_0 : Tested law f10_7 low10 f10_7.left := by
  refine tested [(0,0,111689151), (0,111689151,0), (80000000,0,31689151), (80000000,31689151,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_7_1 : Tested law f10_7 high10 f10_7.right := by
  refine tested [(0,0,111689151), (0,111689151,0), (80000000,0,31689151), (80000000,31689151,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_8_0 : Tested law f10_8 low10 f10_8.left := by
  refine tested [(0,0,128495336), (0,128495336,0), (80000000,0,48495336), (80000000,48495336,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_8_1 : Tested law f10_8 high10 f10_8.right := by
  refine tested [(0,0,128495336), (0,128495336,0), (80000000,0,48495336), (80000000,48495336,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_9_0 : Tested law f10_9 low10 f10_9.left := by
  refine tested [(0,0,146924090), (0,146924090,0), (80000000,0,66924090), (80000000,66924090,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_9_1 : Tested law f10_9 high10 f10_9.right := by
  refine tested [(0,0,146924090), (0,146924090,0), (80000000,0,66924090), (80000000,66924090,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_10_0 : Tested law f10_10 low10 f10_10.left := by
  refine tested [(0,0,160000000), (0,160000000,0), (80000000,0,80000000), (80000000,80000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_10_1 : Tested law f10_10 high10 f10_10.right := by
  refine tested [(0,0,160000000), (0,160000000,0), (80000000,0,80000000), (80000000,80000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_11_0 : Tested law f10_11 low10 f10_11.left := by
  refine tested [(0,0,183206164), (0,160000000,23206164), (23206164,160000000,0), (80000000,0,103206164), (80000000,103206164,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_11_1 : Tested law f10_11 high10 f10_11.right := by
  refine tested [(0,0,183206164), (0,160000000,23206164), (23206164,160000000,0), (80000000,0,103206164), (80000000,103206164,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_12_0 : Tested law f10_12 low10 f10_12.left := by
  refine tested [(0,0,207617491), (0,160000000,47617491), (47617491,160000000,0), (80000000,0,127617491), (80000000,127617491,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_12_1 : Tested law f10_12 high10 f10_12.right := by
  refine tested [(0,0,207617491), (0,160000000,47617491), (47617491,160000000,0), (80000000,0,127617491), (80000000,127617491,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_13_0 : Tested law f10_13 low10 f10_13.left := by
  refine tested [(0,0,229888657), (0,160000000,69888657), (69888657,160000000,0), (80000000,0,149888657), (80000000,149888657,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_13_1 : Tested law f10_13 high10 f10_13.right := by
  refine tested [(0,0,229888657), (0,160000000,69888657), (69888657,160000000,0), (80000000,0,149888657), (80000000,149888657,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_14_0 : Tested law f10_14 low10 f10_14.left := by
  refine tested [(0,0,240000000), (0,160000000,80000000), (80000000,0,160000000), (80000000,160000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_14_1 : Tested law f10_14 high10 f10_14.right := by
  refine tested [(0,0,240000000), (0,160000000,80000000), (80000000,0,160000000), (80000000,160000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_15_0 : Tested law f10_15 low10 f10_15.left := by
  refine tested [(0,0,263845237), (0,160000000,103845237), (80000000,0,183845237), (80000000,160000000,23845237)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_15_1 : Tested law f10_15 high10 f10_15.right := by
  refine tested [(0,0,263845237), (0,160000000,103845237), (80000000,0,183845237), (80000000,160000000,23845237)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_16_0 : Tested law f10_16 low10 f10_16.left := by
  refine tested [(0,0,282326250), (0,160000000,122326250), (80000000,0,202326250), (80000000,160000000,42326250)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_16_1 : Tested law f10_16 high10 f10_16.right := by
  refine tested [(0,0,282326250), (0,160000000,122326250), (80000000,0,202326250), (80000000,160000000,42326250)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_17_0 : Tested law f10_17 low10 f10_17.left := by
  refine tested [(0,0,299643926), (0,160000000,139643926), (80000000,0,219643926), (80000000,160000000,59643926)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_17_1 : Tested law f10_17 high10 f10_17.right := by
  refine tested [(0,0,299643926), (0,160000000,139643926), (80000000,0,219643926), (80000000,160000000,59643926)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_18_0 : Tested law f10_18 low10 f10_18.left := by
  refine tested [(0,0,316793078), (0,160000000,156793078), (80000000,0,236793078), (80000000,160000000,76793078)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_18_1 : Tested law f10_18 high10 f10_18.right := by
  refine tested [(0,0,316793078), (0,160000000,156793078), (80000000,0,236793078), (80000000,160000000,76793078)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_19_0 : Tested law f10_19 low10 f10_19.left := by
  refine tested [(0,0,334635923), (0,160000000,174635923), (80000000,0,254635923), (80000000,160000000,94635923)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_19_1 : Tested law f10_19 high10 f10_19.right := by
  refine tested [(0,0,334635923), (0,160000000,174635923), (80000000,0,254635923), (80000000,160000000,94635923)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_20_0 : Tested law f10_20 low10 f10_20.left := by
  refine tested [(0,0,353773371), (0,160000000,193773371), (80000000,0,273773371), (80000000,160000000,113773371)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_20_1 : Tested law f10_20 high10 f10_20.right := by
  refine tested [(0,0,353773371), (0,160000000,193773371), (80000000,0,273773371), (80000000,160000000,113773371)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_21_0 : Tested law f10_21 low10 f10_21.left := by
  refine tested [(0,0,374585120), (0,160000000,214585120), (80000000,0,294585120), (80000000,160000000,134585120)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_21_1 : Tested law f10_21 high10 f10_21.right := by
  refine tested [(0,0,374585120), (0,160000000,214585120), (80000000,0,294585120), (80000000,160000000,134585120)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_22_0 : Tested law f10_22 low10 f10_22.left := by
  refine tested [(0,0,398253244), (0,160000000,238253244), (80000000,0,318253244), (80000000,160000000,158253244)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_22_1 : Tested law f10_22 high10 f10_22.right := by
  refine tested [(0,0,398253244), (0,160000000,238253244), (80000000,0,318253244), (80000000,160000000,158253244)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_23_0 : Tested law f10_23 low10 f10_23.left := by
  refine tested [(0,0,429079711), (0,160000000,269079711), (80000000,0,349079711), (80000000,160000000,189079711)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_23_1 : Tested law f10_23 high10 f10_23.right := by
  refine tested [(0,0,429079711), (0,160000000,269079711), (80000000,0,349079711), (80000000,160000000,189079711)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_24_0 : Tested law f10_24 low10 f10_24.left := by
  refine tested [(0,0,465321813), (0,160000000,305321813), (80000000,0,385321813), (80000000,160000000,225321813)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_24_1 : Tested law f10_24 high10 f10_24.right := by
  refine tested [(0,0,465321813), (0,160000000,305321813), (80000000,0,385321813), (80000000,160000000,225321813)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_25_0 : Tested law f10_25 low10 f10_25.left := by
  refine tested [(0,0,510609362), (0,160000000,350609362), (80000000,0,430609362), (80000000,160000000,270609362)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_25_1 : Tested law f10_25 high10 f10_25.right := by
  refine tested [(0,0,510609362), (0,160000000,350609362), (80000000,0,430609362), (80000000,160000000,270609362)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_26_0 : Tested law f10_26 low10 f10_26.left := by
  refine tested [(0,0,568591037), (0,160000000,408591037), (80000000,0,488591037), (80000000,160000000,328591037)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_26_1 : Tested law f10_26 high10 f10_26.right := by
  refine tested [(0,0,568591037), (0,160000000,408591037), (80000000,0,488591037), (80000000,160000000,328591037)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_27_0 : Tested law f10_27 low10 f10_27.left := by
  refine tested [(0,0,640983573), (0,160000000,480983573), (80000000,0,560983573), (80000000,160000000,400983573)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_27_1 : Tested law f10_27 high10 f10_27.right := by
  refine tested [(0,0,640983573), (0,160000000,480983573), (80000000,0,560983573), (80000000,160000000,400983573)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_28_0 : Tested law f10_28 low10 f10_28.left := by
  refine tested [(0,0,727060622), (0,160000000,567060622), (80000000,0,647060622), (80000000,160000000,487060622)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_28_1 : Tested law f10_28 high10 f10_28.right := by
  refine tested [(0,0,727060622), (0,160000000,567060622), (80000000,0,647060622), (80000000,160000000,487060622)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_29_0 : Tested law f10_29 low10 f10_29.left := by
  refine tested [(0,0,760000000), (0,160000000,600000000), (80000000,0,680000000), (80000000,160000000,520000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_29_1 : Tested law f10_29 high10 f10_29.right := by
  refine tested [(0,0,760000000), (0,160000000,600000000), (80000000,0,680000000), (80000000,160000000,520000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_30_0 : Tested law f10_30 low10 f10_30.left := by
  refine tested [(0,62491004,760000000), (0,160000000,662491004), (62491004,0,760000000), (80000000,0,742491004), (80000000,160000000,582491004)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_30_1 : Tested law f10_30 high10 f10_30.right := by
  refine tested [(0,62491004,760000000), (0,160000000,662491004), (62491004,0,760000000), (80000000,0,742491004), (80000000,160000000,582491004)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_31_0 : Tested law f10_31 low10 f10_31.left := by
  refine tested [(0,80000000,760000000), (0,160000000,680000000), (80000000,0,760000000), (80000000,160000000,600000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_31_1 : Tested law f10_31 high10 f10_31.right := by
  refine tested [(0,80000000,760000000), (0,160000000,680000000), (80000000,0,760000000), (80000000,160000000,600000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_32_0 : Tested law f10_32 low10 f10_32.left := by
  refine tested [(0,126555128,760000000), (0,160000000,726555128), (80000000,46555128,760000000), (80000000,160000000,646555128)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_32_1 : Tested law f10_32 high10 f10_32.right := by
  refine tested [(0,126555128,760000000), (0,160000000,726555128), (80000000,46555128,760000000), (80000000,160000000,646555128)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows10_33_0 : Tested law f10_33 low10 f10_33.left := by
  refine tested [(0,160000000,760000000), (80000000,80000000,760000000), (80000000,160000000,680000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows10_33_1 : Tested law f10_33 high10 f10_33.right := by
  refine tested [(0,160000000,760000000), (80000000,80000000,760000000), (80000000,160000000,680000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows10_34_0 : Tested law f10_34 low10 f10_34.left := by
  refine tested [(18699450,160000000,760000000), (80000000,98699450,760000000), (80000000,160000000,698699450)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows10_34_1 : Tested law f10_34 high10 f10_34.right := by
  refine tested [(18699450,160000000,760000000), (80000000,98699450,760000000), (80000000,160000000,698699450)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows10_35_0 : Tested law f10_35 low10 f10_35.left := by
  refine tested [(35356932,160000000,760000000), (80000000,115356932,760000000), (80000000,160000000,715356932)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows10_35_1 : Tested law f10_35 high10 f10_35.right := by
  refine tested [(35356932,160000000,760000000), (80000000,115356932,760000000), (80000000,160000000,715356932)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows10_36_0 : Tested law f10_36 low10 f10_36.left := by
  refine tested [(54471408,160000000,760000000), (80000000,134471408,760000000), (80000000,160000000,734471408)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows10_36_1 : Tested law f10_36 high10 f10_36.right := by
  refine tested [(54471408,160000000,760000000), (80000000,134471408,760000000), (80000000,160000000,734471408)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows10_37_0 : Tested law f10_37 low10 f10_37.left := by
  refine tested [(64406882,160000000,760000000), (80000000,144406882,760000000), (80000000,160000000,744406882)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows10_37_1 : Tested law f10_37 high10 f10_37.right := by
  refine tested [(64406882,160000000,760000000), (80000000,144406882,760000000), (80000000,160000000,744406882)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows10_38_0 : Tested law f10_38 low10 f10_38.left := by
  refine tested [(73759811,160000000,760000000), (80000000,153759811,760000000), (80000000,160000000,753759811)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows10_38_1 : Tested law f10_38 high10 f10_38.right := by
  refine tested [(73759811,160000000,760000000), (80000000,153759811,760000000), (80000000,160000000,753759811)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows10_39_0 : Tested law f10_39 low10 f10_39.left := by
  refine tested [(78000000,160000000,760000000), (80000000,158000000,760000000), (80000000,160000000,758000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows10_39_1 : Tested law f10_39 high10 f10_39.right := by
  refine tested [(78000000,160000000,760000000), (80000000,158000000,760000000), (80000000,160000000,758000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel


end
end N18.Triple
