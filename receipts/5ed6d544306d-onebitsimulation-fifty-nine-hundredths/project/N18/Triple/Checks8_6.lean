import N18.Triple.Frames8

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

theorem rows8_9_1 : Tested law f8_9 high8 f8_9.right := by
  refine tested [(0,0,36115303), (0,36115303,0), (36115303,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows8_10_0 : Tested law f8_10 low8 f8_10.left := by
  refine tested [(0,0,54431005), (0,54431005,0), (54431005,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows8_10_1 : Tested law f8_10 high8 f8_10.right := by
  refine tested [(0,0,54431005), (0,54431005,0), (54431005,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows8_11_0 : Tested law f8_11 low8 f8_11.left := by
  refine tested [(0,0,80000000), (0,80000000,0), (80000000,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows8_11_1 : Tested law f8_11 high8 f8_11.right := by
  refine tested [(0,0,80000000), (0,80000000,0), (80000000,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows8_12_0 : Tested law f8_12 low8 f8_12.left := by
  refine tested [(0,0,102919681), (0,102919681,0), (80000000,0,22919681), (80000000,22919681,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_12_1 : Tested law f8_12 high8 f8_12.right := by
  refine tested [(0,0,102919681), (0,102919681,0), (80000000,0,22919681), (80000000,22919681,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_13_0 : Tested law f8_13 low8 f8_13.left := by
  refine tested [(0,0,120586923), (0,120586923,0), (80000000,0,40586923), (80000000,40586923,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_13_1 : Tested law f8_13 high8 f8_13.right := by
  refine tested [(0,0,120586923), (0,120586923,0), (80000000,0,40586923), (80000000,40586923,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_14_0 : Tested law f8_14 low8 f8_14.left := by
  refine tested [(0,0,136195472), (0,136195472,0), (80000000,0,56195472), (80000000,56195472,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_14_1 : Tested law f8_14 high8 f8_14.right := by
  refine tested [(0,0,136195472), (0,136195472,0), (80000000,0,56195472), (80000000,56195472,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_15_0 : Tested law f8_15 low8 f8_15.left := by
  refine tested [(0,0,151059264), (0,151059264,0), (80000000,0,71059264), (80000000,71059264,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_15_1 : Tested law f8_15 high8 f8_15.right := by
  refine tested [(0,0,151059264), (0,151059264,0), (80000000,0,71059264), (80000000,71059264,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_16_0 : Tested law f8_16 low8 f8_16.left := by
  refine tested [(0,0,160000000), (0,160000000,0), (80000000,0,80000000), (80000000,80000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_16_1 : Tested law f8_16 high8 f8_16.right := by
  refine tested [(0,0,160000000), (0,160000000,0), (80000000,0,80000000), (80000000,80000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_17_0 : Tested law f8_17 low8 f8_17.left := by
  refine tested [(0,0,179280141), (0,160000000,19280141), (19280141,160000000,0), (80000000,0,99280141), (80000000,99280141,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_17_1 : Tested law f8_17 high8 f8_17.right := by
  refine tested [(0,0,179280141), (0,160000000,19280141), (19280141,160000000,0), (80000000,0,99280141), (80000000,99280141,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_18_0 : Tested law f8_18 low8 f8_18.left := by
  refine tested [(0,0,202530391), (0,160000000,42530391), (42530391,160000000,0), (80000000,0,122530391), (80000000,122530391,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_18_1 : Tested law f8_18 high8 f8_18.right := by
  refine tested [(0,0,202530391), (0,160000000,42530391), (42530391,160000000,0), (80000000,0,122530391), (80000000,122530391,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_19_0 : Tested law f8_19 low8 f8_19.left := by
  refine tested [(0,0,228528545), (0,160000000,68528545), (68528545,160000000,0), (80000000,0,148528545), (80000000,148528545,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_19_1 : Tested law f8_19 high8 f8_19.right := by
  refine tested [(0,0,228528545), (0,160000000,68528545), (68528545,160000000,0), (80000000,0,148528545), (80000000,148528545,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_20_0 : Tested law f8_20 low8 f8_20.left := by
  refine tested [(0,0,240000000), (0,160000000,80000000), (80000000,0,160000000), (80000000,160000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_20_1 : Tested law f8_20 high8 f8_20.right := by
  refine tested [(0,0,240000000), (0,160000000,80000000), (80000000,0,160000000), (80000000,160000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_21_0 : Tested law f8_21 low8 f8_21.left := by
  refine tested [(0,0,276010638), (0,160000000,116010638), (80000000,0,196010638), (80000000,160000000,36010638)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_21_1 : Tested law f8_21 high8 f8_21.right := by
  refine tested [(0,0,276010638), (0,160000000,116010638), (80000000,0,196010638), (80000000,160000000,36010638)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_22_0 : Tested law f8_22 low8 f8_22.left := by
  refine tested [(0,0,318365728), (0,160000000,158365728), (80000000,0,238365728), (80000000,160000000,78365728)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_22_1 : Tested law f8_22 high8 f8_22.right := by
  refine tested [(0,0,318365728), (0,160000000,158365728), (80000000,0,238365728), (80000000,160000000,78365728)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_23_0 : Tested law f8_23 low8 f8_23.left := by
  refine tested [(0,0,366119361), (0,160000000,206119361), (80000000,0,286119361), (80000000,160000000,126119361)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_23_1 : Tested law f8_23 high8 f8_23.right := by
  refine tested [(0,0,366119361), (0,160000000,206119361), (80000000,0,286119361), (80000000,160000000,126119361)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_24_0 : Tested law f8_24 low8 f8_24.left := by
  refine tested [(0,0,407218000), (0,160000000,247218000), (80000000,0,327218000), (80000000,160000000,167218000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_24_1 : Tested law f8_24 high8 f8_24.right := by
  refine tested [(0,0,407218000), (0,160000000,247218000), (80000000,0,327218000), (80000000,160000000,167218000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_25_0 : Tested law f8_25 low8 f8_25.left := by
  refine tested [(0,0,450549984), (0,160000000,290549984), (80000000,0,370549984), (80000000,160000000,210549984)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_25_1 : Tested law f8_25 high8 f8_25.right := by
  refine tested [(0,0,450549984), (0,160000000,290549984), (80000000,0,370549984), (80000000,160000000,210549984)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_26_0 : Tested law f8_26 low8 f8_26.left := by
  refine tested [(0,0,500038268), (0,160000000,340038268), (80000000,0,420038268), (80000000,160000000,260038268)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_26_1 : Tested law f8_26 high8 f8_26.right := by
  refine tested [(0,0,500038268), (0,160000000,340038268), (80000000,0,420038268), (80000000,160000000,260038268)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_27_0 : Tested law f8_27 low8 f8_27.left := by
  refine tested [(0,0,557216350), (0,160000000,397216350), (80000000,0,477216350), (80000000,160000000,317216350)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_27_1 : Tested law f8_27 high8 f8_27.right := by
  refine tested [(0,0,557216350), (0,160000000,397216350), (80000000,0,477216350), (80000000,160000000,317216350)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_28_0 : Tested law f8_28 low8 f8_28.left := by
  refine tested [(0,0,630621496), (0,160000000,470621496), (80000000,0,550621496), (80000000,160000000,390621496)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_28_1 : Tested law f8_28 high8 f8_28.right := by
  refine tested [(0,0,630621496), (0,160000000,470621496), (80000000,0,550621496), (80000000,160000000,390621496)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_29_0 : Tested law f8_29 low8 f8_29.left := by
  refine tested [(0,0,712299194), (0,160000000,552299194), (80000000,0,632299194), (80000000,160000000,472299194)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_29_1 : Tested law f8_29 high8 f8_29.right := by
  refine tested [(0,0,712299194), (0,160000000,552299194), (80000000,0,632299194), (80000000,160000000,472299194)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_30_0 : Tested law f8_30 low8 f8_30.left := by
  refine tested [(0,0,760000000), (0,160000000,600000000), (80000000,0,680000000), (80000000,160000000,520000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_30_1 : Tested law f8_30 high8 f8_30.right := by
  refine tested [(0,0,760000000), (0,160000000,600000000), (80000000,0,680000000), (80000000,160000000,520000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_31_0 : Tested law f8_31 low8 f8_31.left := by
  refine tested [(0,70191717,760000000), (0,160000000,670191717), (70191717,0,760000000), (80000000,0,750191717), (80000000,160000000,590191717)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_31_1 : Tested law f8_31 high8 f8_31.right := by
  refine tested [(0,70191717,760000000), (0,160000000,670191717), (70191717,0,760000000), (80000000,0,750191717), (80000000,160000000,590191717)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_32_0 : Tested law f8_32 low8 f8_32.left := by
  refine tested [(0,80000000,760000000), (0,160000000,680000000), (80000000,0,760000000), (80000000,160000000,600000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_32_1 : Tested law f8_32 high8 f8_32.right := by
  refine tested [(0,80000000,760000000), (0,160000000,680000000), (80000000,0,760000000), (80000000,160000000,600000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_33_0 : Tested law f8_33 low8 f8_33.left := by
  refine tested [(0,135804861,760000000), (0,160000000,735804861), (80000000,55804861,760000000), (80000000,160000000,655804861)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_33_1 : Tested law f8_33 high8 f8_33.right := by
  refine tested [(0,135804861,760000000), (0,160000000,735804861), (80000000,55804861,760000000), (80000000,160000000,655804861)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows8_34_0 : Tested law f8_34 low8 f8_34.left := by
  refine tested [(0,160000000,760000000), (80000000,80000000,760000000), (80000000,160000000,680000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows8_34_1 : Tested law f8_34 high8 f8_34.right := by
  refine tested [(0,160000000,760000000), (80000000,80000000,760000000), (80000000,160000000,680000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows8_35_0 : Tested law f8_35 low8 f8_35.left := by
  refine tested [(30433997,160000000,760000000), (80000000,110433997,760000000), (80000000,160000000,710433997)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows8_35_1 : Tested law f8_35 high8 f8_35.right := by
  refine tested [(30433997,160000000,760000000), (80000000,110433997,760000000), (80000000,160000000,710433997)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows8_36_0 : Tested law f8_36 low8 f8_36.left := by
  refine tested [(53125811,160000000,760000000), (80000000,133125811,760000000), (80000000,160000000,733125811)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows8_36_1 : Tested law f8_36 high8 f8_36.right := by
  refine tested [(53125811,160000000,760000000), (80000000,133125811,760000000), (80000000,160000000,733125811)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows8_37_0 : Tested law f8_37 low8 f8_37.left := by
  refine tested [(67485691,160000000,760000000), (80000000,147485691,760000000), (80000000,160000000,747485691)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows8_37_1 : Tested law f8_37 high8 f8_37.right := by
  refine tested [(67485691,160000000,760000000), (80000000,147485691,760000000), (80000000,160000000,747485691)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows8_38_0 : Tested law f8_38 low8 f8_38.left := by
  refine tested [(78000000,160000000,760000000), (80000000,158000000,760000000), (80000000,160000000,758000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows8_38_1 : Tested law f8_38 high8 f8_38.right := by
  refine tested [(78000000,160000000,760000000), (80000000,158000000,760000000), (80000000,160000000,758000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel


end
end N18.Triple
