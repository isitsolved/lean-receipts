import N18.Triple.Frames11

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

theorem rows11_1_0 : Tested law f11_1 low11 f11_1.left := by
  refine tested [(0,0,4000000), (0,4000000,0), (4000000,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows11_1_1 : Tested law f11_1 high11 f11_1.right := by
  refine tested [(0,0,4000000), (0,4000000,0), (4000000,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows11_2_0 : Tested law f11_2 low11 f11_2.left := by
  refine tested [(0,0,20058590), (0,20058590,0), (20058590,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows11_2_1 : Tested law f11_2 high11 f11_2.right := by
  refine tested [(0,0,20058590), (0,20058590,0), (20058590,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows11_3_0 : Tested law f11_3 low11 f11_3.left := by
  refine tested [(0,0,38528430), (0,38528430,0), (38528430,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows11_3_1 : Tested law f11_3 high11 f11_3.right := by
  refine tested [(0,0,38528430), (0,38528430,0), (38528430,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows11_4_0 : Tested law f11_4 low11 f11_4.left := by
  refine tested [(0,0,58504719), (0,58504719,0), (58504719,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows11_4_1 : Tested law f11_4 high11 f11_4.right := by
  refine tested [(0,0,58504719), (0,58504719,0), (58504719,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows11_5_0 : Tested law f11_5 low11 f11_5.left := by
  refine tested [(0,0,80000000), (0,80000000,0), (80000000,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows11_5_1 : Tested law f11_5 high11 f11_5.right := by
  refine tested [(0,0,80000000), (0,80000000,0), (80000000,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows11_6_0 : Tested law f11_6 low11 f11_6.left := by
  refine tested [(0,0,103491168), (0,103491168,0), (80000000,0,23491168), (80000000,23491168,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_6_1 : Tested law f11_6 high11 f11_6.right := by
  refine tested [(0,0,103491168), (0,103491168,0), (80000000,0,23491168), (80000000,23491168,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_7_0 : Tested law f11_7 low11 f11_7.left := by
  refine tested [(0,0,118903433), (0,118903433,0), (80000000,0,38903433), (80000000,38903433,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_7_1 : Tested law f11_7 high11 f11_7.right := by
  refine tested [(0,0,118903433), (0,118903433,0), (80000000,0,38903433), (80000000,38903433,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_8_0 : Tested law f11_8 low11 f11_8.left := by
  refine tested [(0,0,130573932), (0,130573932,0), (80000000,0,50573932), (80000000,50573932,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_8_1 : Tested law f11_8 high11 f11_8.right := by
  refine tested [(0,0,130573932), (0,130573932,0), (80000000,0,50573932), (80000000,50573932,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_9_0 : Tested law f11_9 low11 f11_9.left := by
  refine tested [(0,0,150364052), (0,150364052,0), (80000000,0,70364052), (80000000,70364052,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_9_1 : Tested law f11_9 high11 f11_9.right := by
  refine tested [(0,0,150364052), (0,150364052,0), (80000000,0,70364052), (80000000,70364052,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_10_0 : Tested law f11_10 low11 f11_10.left := by
  refine tested [(0,0,160000000), (0,160000000,0), (80000000,0,80000000), (80000000,80000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_10_1 : Tested law f11_10 high11 f11_10.right := by
  refine tested [(0,0,160000000), (0,160000000,0), (80000000,0,80000000), (80000000,80000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_11_0 : Tested law f11_11 low11 f11_11.left := by
  refine tested [(0,0,178309682), (0,160000000,18309682), (18309682,160000000,0), (80000000,0,98309682), (80000000,98309682,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_11_1 : Tested law f11_11 high11 f11_11.right := by
  refine tested [(0,0,178309682), (0,160000000,18309682), (18309682,160000000,0), (80000000,0,98309682), (80000000,98309682,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_12_0 : Tested law f11_12 low11 f11_12.left := by
  refine tested [(0,0,196194834), (0,160000000,36194834), (36194834,160000000,0), (80000000,0,116194834), (80000000,116194834,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_12_1 : Tested law f11_12 high11 f11_12.right := by
  refine tested [(0,0,196194834), (0,160000000,36194834), (36194834,160000000,0), (80000000,0,116194834), (80000000,116194834,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_13_0 : Tested law f11_13 low11 f11_13.left := by
  refine tested [(0,0,215135567), (0,160000000,55135567), (55135567,160000000,0), (80000000,0,135135567), (80000000,135135567,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_13_1 : Tested law f11_13 high11 f11_13.right := by
  refine tested [(0,0,215135567), (0,160000000,55135567), (55135567,160000000,0), (80000000,0,135135567), (80000000,135135567,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_14_0 : Tested law f11_14 low11 f11_14.left := by
  refine tested [(0,0,231867613), (0,160000000,71867613), (71867613,160000000,0), (80000000,0,151867613), (80000000,151867613,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_14_1 : Tested law f11_14 high11 f11_14.right := by
  refine tested [(0,0,231867613), (0,160000000,71867613), (71867613,160000000,0), (80000000,0,151867613), (80000000,151867613,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_15_0 : Tested law f11_15 low11 f11_15.left := by
  refine tested [(0,0,240000000), (0,160000000,80000000), (80000000,0,160000000), (80000000,160000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_15_1 : Tested law f11_15 high11 f11_15.right := by
  refine tested [(0,0,240000000), (0,160000000,80000000), (80000000,0,160000000), (80000000,160000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_16_0 : Tested law f11_16 low11 f11_16.left := by
  refine tested [(0,0,255364634), (0,160000000,95364634), (80000000,0,175364634), (80000000,160000000,15364634)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_16_1 : Tested law f11_16 high11 f11_16.right := by
  refine tested [(0,0,255364634), (0,160000000,95364634), (80000000,0,175364634), (80000000,160000000,15364634)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_17_0 : Tested law f11_17 low11 f11_17.left := by
  refine tested [(0,0,268179095), (0,160000000,108179095), (80000000,0,188179095), (80000000,160000000,28179095)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_17_1 : Tested law f11_17 high11 f11_17.right := by
  refine tested [(0,0,268179095), (0,160000000,108179095), (80000000,0,188179095), (80000000,160000000,28179095)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_18_0 : Tested law f11_18 low11 f11_18.left := by
  refine tested [(0,0,278632519), (0,160000000,118632519), (80000000,0,198632519), (80000000,160000000,38632519)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_18_1 : Tested law f11_18 high11 f11_18.right := by
  refine tested [(0,0,278632519), (0,160000000,118632519), (80000000,0,198632519), (80000000,160000000,38632519)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_19_0 : Tested law f11_19 low11 f11_19.left := by
  refine tested [(0,0,287495865), (0,160000000,127495865), (80000000,0,207495865), (80000000,160000000,47495865)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_19_1 : Tested law f11_19 high11 f11_19.right := by
  refine tested [(0,0,287495865), (0,160000000,127495865), (80000000,0,207495865), (80000000,160000000,47495865)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_20_0 : Tested law f11_20 low11 f11_20.left := by
  refine tested [(0,0,296214027), (0,160000000,136214027), (80000000,0,216214027), (80000000,160000000,56214027)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_20_1 : Tested law f11_20 high11 f11_20.right := by
  refine tested [(0,0,296214027), (0,160000000,136214027), (80000000,0,216214027), (80000000,160000000,56214027)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_21_0 : Tested law f11_21 low11 f11_21.left := by
  refine tested [(0,0,305217879), (0,160000000,145217879), (80000000,0,225217879), (80000000,160000000,65217879)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_21_1 : Tested law f11_21 high11 f11_21.right := by
  refine tested [(0,0,305217879), (0,160000000,145217879), (80000000,0,225217879), (80000000,160000000,65217879)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_22_0 : Tested law f11_22 low11 f11_22.left := by
  refine tested [(0,0,314486093), (0,160000000,154486093), (80000000,0,234486093), (80000000,160000000,74486093)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_22_1 : Tested law f11_22 high11 f11_22.right := by
  refine tested [(0,0,314486093), (0,160000000,154486093), (80000000,0,234486093), (80000000,160000000,74486093)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_23_0 : Tested law f11_23 low11 f11_23.left := by
  refine tested [(0,0,323561986), (0,160000000,163561986), (80000000,0,243561986), (80000000,160000000,83561986)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_23_1 : Tested law f11_23 high11 f11_23.right := by
  refine tested [(0,0,323561986), (0,160000000,163561986), (80000000,0,243561986), (80000000,160000000,83561986)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_24_0 : Tested law f11_24 low11 f11_24.left := by
  refine tested [(0,0,332329698), (0,160000000,172329698), (80000000,0,252329698), (80000000,160000000,92329698)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_24_1 : Tested law f11_24 high11 f11_24.right := by
  refine tested [(0,0,332329698), (0,160000000,172329698), (80000000,0,252329698), (80000000,160000000,92329698)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_25_0 : Tested law f11_25 low11 f11_25.left := by
  refine tested [(0,0,340872820), (0,160000000,180872820), (80000000,0,260872820), (80000000,160000000,100872820)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_25_1 : Tested law f11_25 high11 f11_25.right := by
  refine tested [(0,0,340872820), (0,160000000,180872820), (80000000,0,260872820), (80000000,160000000,100872820)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_26_0 : Tested law f11_26 low11 f11_26.left := by
  refine tested [(0,0,349338785), (0,160000000,189338785), (80000000,0,269338785), (80000000,160000000,109338785)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_26_1 : Tested law f11_26 high11 f11_26.right := by
  refine tested [(0,0,349338785), (0,160000000,189338785), (80000000,0,269338785), (80000000,160000000,109338785)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_27_0 : Tested law f11_27 low11 f11_27.left := by
  refine tested [(0,0,358617279), (0,160000000,198617279), (80000000,0,278617279), (80000000,160000000,118617279)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_27_1 : Tested law f11_27 high11 f11_27.right := by
  refine tested [(0,0,358617279), (0,160000000,198617279), (80000000,0,278617279), (80000000,160000000,118617279)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_28_0 : Tested law f11_28 low11 f11_28.left := by
  refine tested [(0,0,369989742), (0,160000000,209989742), (80000000,0,289989742), (80000000,160000000,129989742)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_28_1 : Tested law f11_28 high11 f11_28.right := by
  refine tested [(0,0,369989742), (0,160000000,209989742), (80000000,0,289989742), (80000000,160000000,129989742)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_29_0 : Tested law f11_29 low11 f11_29.left := by
  refine tested [(0,0,386205885), (0,160000000,226205885), (80000000,0,306205885), (80000000,160000000,146205885)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_29_1 : Tested law f11_29 high11 f11_29.right := by
  refine tested [(0,0,386205885), (0,160000000,226205885), (80000000,0,306205885), (80000000,160000000,146205885)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_30_0 : Tested law f11_30 low11 f11_30.left := by
  refine tested [(0,0,407501157), (0,160000000,247501157), (80000000,0,327501157), (80000000,160000000,167501157)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_30_1 : Tested law f11_30 high11 f11_30.right := by
  refine tested [(0,0,407501157), (0,160000000,247501157), (80000000,0,327501157), (80000000,160000000,167501157)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_31_0 : Tested law f11_31 low11 f11_31.left := by
  refine tested [(0,0,429874492), (0,160000000,269874492), (80000000,0,349874492), (80000000,160000000,189874492)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_31_1 : Tested law f11_31 high11 f11_31.right := by
  refine tested [(0,0,429874492), (0,160000000,269874492), (80000000,0,349874492), (80000000,160000000,189874492)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_32_0 : Tested law f11_32 low11 f11_32.left := by
  refine tested [(0,0,459376311), (0,160000000,299376311), (80000000,0,379376311), (80000000,160000000,219376311)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_32_1 : Tested law f11_32 high11 f11_32.right := by
  refine tested [(0,0,459376311), (0,160000000,299376311), (80000000,0,379376311), (80000000,160000000,219376311)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_33_0 : Tested law f11_33 low11 f11_33.left := by
  refine tested [(0,0,495050359), (0,160000000,335050359), (80000000,0,415050359), (80000000,160000000,255050359)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_33_1 : Tested law f11_33 high11 f11_33.right := by
  refine tested [(0,0,495050359), (0,160000000,335050359), (80000000,0,415050359), (80000000,160000000,255050359)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_34_0 : Tested law f11_34 low11 f11_34.left := by
  refine tested [(0,0,540661123), (0,160000000,380661123), (80000000,0,460661123), (80000000,160000000,300661123)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_34_1 : Tested law f11_34 high11 f11_34.right := by
  refine tested [(0,0,540661123), (0,160000000,380661123), (80000000,0,460661123), (80000000,160000000,300661123)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_35_0 : Tested law f11_35 low11 f11_35.left := by
  refine tested [(0,0,599129984), (0,160000000,439129984), (80000000,0,519129984), (80000000,160000000,359129984)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_35_1 : Tested law f11_35 high11 f11_35.right := by
  refine tested [(0,0,599129984), (0,160000000,439129984), (80000000,0,519129984), (80000000,160000000,359129984)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_36_0 : Tested law f11_36 low11 f11_36.left := by
  refine tested [(0,0,676106248), (0,160000000,516106248), (80000000,0,596106248), (80000000,160000000,436106248)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_36_1 : Tested law f11_36 high11 f11_36.right := by
  refine tested [(0,0,676106248), (0,160000000,516106248), (80000000,0,596106248), (80000000,160000000,436106248)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_37_0 : Tested law f11_37 low11 f11_37.left := by
  refine tested [(0,0,760000000), (0,160000000,600000000), (80000000,0,680000000), (80000000,160000000,520000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_37_1 : Tested law f11_37 high11 f11_37.right := by
  refine tested [(0,0,760000000), (0,160000000,600000000), (80000000,0,680000000), (80000000,160000000,520000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_38_0 : Tested law f11_38 low11 f11_38.left := by
  refine tested [(0,51498996,760000000), (0,160000000,651498996), (51498996,0,760000000), (80000000,0,731498996), (80000000,160000000,571498996)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_38_1 : Tested law f11_38 high11 f11_38.right := by
  refine tested [(0,51498996,760000000), (0,160000000,651498996), (51498996,0,760000000), (80000000,0,731498996), (80000000,160000000,571498996)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_39_0 : Tested law f11_39 low11 f11_39.left := by
  refine tested [(0,80000000,760000000), (0,160000000,680000000), (80000000,0,760000000), (80000000,160000000,600000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_39_1 : Tested law f11_39 high11 f11_39.right := by
  refine tested [(0,80000000,760000000), (0,160000000,680000000), (80000000,0,760000000), (80000000,160000000,600000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_40_0 : Tested law f11_40 low11 f11_40.left := by
  refine tested [(0,123113572,760000000), (0,160000000,723113572), (80000000,43113572,760000000), (80000000,160000000,643113572)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_40_1 : Tested law f11_40 high11 f11_40.right := by
  refine tested [(0,123113572,760000000), (0,160000000,723113572), (80000000,43113572,760000000), (80000000,160000000,643113572)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows11_41_0 : Tested law f11_41 low11 f11_41.left := by
  refine tested [(0,160000000,760000000), (80000000,80000000,760000000), (80000000,160000000,680000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows11_41_1 : Tested law f11_41 high11 f11_41.right := by
  refine tested [(0,160000000,760000000), (80000000,80000000,760000000), (80000000,160000000,680000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows11_42_0 : Tested law f11_42 low11 f11_42.left := by
  refine tested [(16042660,160000000,760000000), (80000000,96042660,760000000), (80000000,160000000,696042660)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows11_42_1 : Tested law f11_42 high11 f11_42.right := by
  refine tested [(16042660,160000000,760000000), (80000000,96042660,760000000), (80000000,160000000,696042660)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows11_43_0 : Tested law f11_43 low11 f11_43.left := by
  refine tested [(30527930,160000000,760000000), (80000000,110527930,760000000), (80000000,160000000,710527930)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows11_43_1 : Tested law f11_43 high11 f11_43.right := by
  refine tested [(30527930,160000000,760000000), (80000000,110527930,760000000), (80000000,160000000,710527930)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows11_44_0 : Tested law f11_44 low11 f11_44.left := by
  refine tested [(48171461,160000000,760000000), (80000000,128171461,760000000), (80000000,160000000,728171461)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows11_44_1 : Tested law f11_44 high11 f11_44.right := by
  refine tested [(48171461,160000000,760000000), (80000000,128171461,760000000), (80000000,160000000,728171461)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows11_45_0 : Tested law f11_45 low11 f11_45.left := by
  refine tested [(60186484,160000000,760000000), (80000000,140186484,760000000), (80000000,160000000,740186484)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows11_45_1 : Tested law f11_45 high11 f11_45.right := by
  refine tested [(60186484,160000000,760000000), (80000000,140186484,760000000), (80000000,160000000,740186484)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows11_46_0 : Tested law f11_46 low11 f11_46.left := by
  refine tested [(67125310,160000000,760000000), (80000000,147125310,760000000), (80000000,160000000,747125310)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows11_46_1 : Tested law f11_46 high11 f11_46.right := by
  refine tested [(67125310,160000000,760000000), (80000000,147125310,760000000), (80000000,160000000,747125310)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows11_47_0 : Tested law f11_47 low11 f11_47.left := by
  refine tested [(74161443,160000000,760000000), (80000000,154161443,760000000), (80000000,160000000,754161443)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows11_47_1 : Tested law f11_47 high11 f11_47.right := by
  refine tested [(74161443,160000000,760000000), (80000000,154161443,760000000), (80000000,160000000,754161443)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows11_48_0 : Tested law f11_48 low11 f11_48.left := by
  refine tested [(77486521,160000000,760000000), (80000000,157486521,760000000), (80000000,160000000,757486521)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel


end
end N18.Triple
