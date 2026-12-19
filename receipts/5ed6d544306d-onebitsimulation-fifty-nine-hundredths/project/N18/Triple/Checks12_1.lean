import N18.Triple.Frames12

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

theorem rows12_1_0 : Tested law f12_1 low12 f12_1.left := by
  refine tested [(0,0,4000000), (0,4000000,0), (4000000,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows12_1_1 : Tested law f12_1 high12 f12_1.right := by
  refine tested [(0,0,4000000), (0,4000000,0), (4000000,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows12_2_0 : Tested law f12_2 low12 f12_2.left := by
  refine tested [(0,0,20560023), (0,20560023,0), (20560023,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows12_2_1 : Tested law f12_2 high12 f12_2.right := by
  refine tested [(0,0,20560023), (0,20560023,0), (20560023,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows12_3_0 : Tested law f12_3 low12 f12_3.left := by
  refine tested [(0,0,39376939), (0,39376939,0), (39376939,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows12_3_1 : Tested law f12_3 high12 f12_3.right := by
  refine tested [(0,0,39376939), (0,39376939,0), (39376939,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows12_4_0 : Tested law f12_4 low12 f12_4.left := by
  refine tested [(0,0,60491338), (0,60491338,0), (60491338,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows12_4_1 : Tested law f12_4 high12 f12_4.right := by
  refine tested [(0,0,60491338), (0,60491338,0), (60491338,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows12_5_0 : Tested law f12_5 low12 f12_5.left := by
  refine tested [(0,0,80000000), (0,80000000,0), (80000000,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows12_5_1 : Tested law f12_5 high12 f12_5.right := by
  refine tested [(0,0,80000000), (0,80000000,0), (80000000,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows12_6_0 : Tested law f12_6 low12 f12_6.left := by
  refine tested [(0,0,104613625), (0,104613625,0), (80000000,0,24613625), (80000000,24613625,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_6_1 : Tested law f12_6 high12 f12_6.right := by
  refine tested [(0,0,104613625), (0,104613625,0), (80000000,0,24613625), (80000000,24613625,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_7_0 : Tested law f12_7 low12 f12_7.left := by
  refine tested [(0,0,123220959), (0,123220959,0), (80000000,0,43220959), (80000000,43220959,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_7_1 : Tested law f12_7 high12 f12_7.right := by
  refine tested [(0,0,123220959), (0,123220959,0), (80000000,0,43220959), (80000000,43220959,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_8_0 : Tested law f12_8 low12 f12_8.left := by
  refine tested [(0,0,140868186), (0,140868186,0), (80000000,0,60868186), (80000000,60868186,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_8_1 : Tested law f12_8 high12 f12_8.right := by
  refine tested [(0,0,140868186), (0,140868186,0), (80000000,0,60868186), (80000000,60868186,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_9_0 : Tested law f12_9 low12 f12_9.left := by
  refine tested [(0,0,160000000), (0,160000000,0), (80000000,0,80000000), (80000000,80000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_9_1 : Tested law f12_9 high12 f12_9.right := by
  refine tested [(0,0,160000000), (0,160000000,0), (80000000,0,80000000), (80000000,80000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_10_0 : Tested law f12_10 low12 f12_10.left := by
  refine tested [(0,0,180142984), (0,160000000,20142984), (20142984,160000000,0), (80000000,0,100142984), (80000000,100142984,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_10_1 : Tested law f12_10 high12 f12_10.right := by
  refine tested [(0,0,180142984), (0,160000000,20142984), (20142984,160000000,0), (80000000,0,100142984), (80000000,100142984,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_11_0 : Tested law f12_11 low12 f12_11.left := by
  refine tested [(0,0,200616335), (0,160000000,40616335), (40616335,160000000,0), (80000000,0,120616335), (80000000,120616335,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_11_1 : Tested law f12_11 high12 f12_11.right := by
  refine tested [(0,0,200616335), (0,160000000,40616335), (40616335,160000000,0), (80000000,0,120616335), (80000000,120616335,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_12_0 : Tested law f12_12 low12 f12_12.left := by
  refine tested [(0,0,220325134), (0,160000000,60325134), (60325134,160000000,0), (80000000,0,140325134), (80000000,140325134,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_12_1 : Tested law f12_12 high12 f12_12.right := by
  refine tested [(0,0,220325134), (0,160000000,60325134), (60325134,160000000,0), (80000000,0,140325134), (80000000,140325134,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_13_0 : Tested law f12_13 low12 f12_13.left := by
  refine tested [(0,0,240000000), (0,160000000,80000000), (80000000,0,160000000), (80000000,160000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_13_1 : Tested law f12_13 high12 f12_13.right := by
  refine tested [(0,0,240000000), (0,160000000,80000000), (80000000,0,160000000), (80000000,160000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_14_0 : Tested law f12_14 low12 f12_14.left := by
  refine tested [(0,0,256872372), (0,160000000,96872372), (80000000,0,176872372), (80000000,160000000,16872372)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_14_1 : Tested law f12_14 high12 f12_14.right := by
  refine tested [(0,0,256872372), (0,160000000,96872372), (80000000,0,176872372), (80000000,160000000,16872372)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_15_0 : Tested law f12_15 low12 f12_15.left := by
  refine tested [(0,0,270438435), (0,160000000,110438435), (80000000,0,190438435), (80000000,160000000,30438435)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_15_1 : Tested law f12_15 high12 f12_15.right := by
  refine tested [(0,0,270438435), (0,160000000,110438435), (80000000,0,190438435), (80000000,160000000,30438435)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_16_0 : Tested law f12_16 low12 f12_16.left := by
  refine tested [(0,0,281225078), (0,160000000,121225078), (80000000,0,201225078), (80000000,160000000,41225078)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_16_1 : Tested law f12_16 high12 f12_16.right := by
  refine tested [(0,0,281225078), (0,160000000,121225078), (80000000,0,201225078), (80000000,160000000,41225078)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_17_0 : Tested law f12_17 low12 f12_17.left := by
  refine tested [(0,0,291219407), (0,160000000,131219407), (80000000,0,211219407), (80000000,160000000,51219407)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_17_1 : Tested law f12_17 high12 f12_17.right := by
  refine tested [(0,0,291219407), (0,160000000,131219407), (80000000,0,211219407), (80000000,160000000,51219407)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_18_0 : Tested law f12_18 low12 f12_18.left := by
  refine tested [(0,0,301396728), (0,160000000,141396728), (80000000,0,221396728), (80000000,160000000,61396728)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_18_1 : Tested law f12_18 high12 f12_18.right := by
  refine tested [(0,0,301396728), (0,160000000,141396728), (80000000,0,221396728), (80000000,160000000,61396728)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_19_0 : Tested law f12_19 low12 f12_19.left := by
  refine tested [(0,0,311480516), (0,160000000,151480516), (80000000,0,231480516), (80000000,160000000,71480516)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_19_1 : Tested law f12_19 high12 f12_19.right := by
  refine tested [(0,0,311480516), (0,160000000,151480516), (80000000,0,231480516), (80000000,160000000,71480516)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_20_0 : Tested law f12_20 low12 f12_20.left := by
  refine tested [(0,0,321738744), (0,160000000,161738744), (80000000,0,241738744), (80000000,160000000,81738744)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_20_1 : Tested law f12_20 high12 f12_20.right := by
  refine tested [(0,0,321738744), (0,160000000,161738744), (80000000,0,241738744), (80000000,160000000,81738744)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_21_0 : Tested law f12_21 low12 f12_21.left := by
  refine tested [(0,0,330714537), (0,160000000,170714537), (80000000,0,250714537), (80000000,160000000,90714537)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_21_1 : Tested law f12_21 high12 f12_21.right := by
  refine tested [(0,0,330714537), (0,160000000,170714537), (80000000,0,250714537), (80000000,160000000,90714537)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_22_0 : Tested law f12_22 low12 f12_22.left := by
  refine tested [(0,0,338154273), (0,160000000,178154273), (80000000,0,258154273), (80000000,160000000,98154273)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_22_1 : Tested law f12_22 high12 f12_22.right := by
  refine tested [(0,0,338154273), (0,160000000,178154273), (80000000,0,258154273), (80000000,160000000,98154273)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_23_0 : Tested law f12_23 low12 f12_23.left := by
  refine tested [(0,0,345199796), (0,160000000,185199796), (80000000,0,265199796), (80000000,160000000,105199796)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_23_1 : Tested law f12_23 high12 f12_23.right := by
  refine tested [(0,0,345199796), (0,160000000,185199796), (80000000,0,265199796), (80000000,160000000,105199796)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_24_0 : Tested law f12_24 low12 f12_24.left := by
  refine tested [(0,0,352821915), (0,160000000,192821915), (80000000,0,272821915), (80000000,160000000,112821915)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_24_1 : Tested law f12_24 high12 f12_24.right := by
  refine tested [(0,0,352821915), (0,160000000,192821915), (80000000,0,272821915), (80000000,160000000,112821915)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_25_0 : Tested law f12_25 low12 f12_25.left := by
  refine tested [(0,0,361292629), (0,160000000,201292629), (80000000,0,281292629), (80000000,160000000,121292629)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_25_1 : Tested law f12_25 high12 f12_25.right := by
  refine tested [(0,0,361292629), (0,160000000,201292629), (80000000,0,281292629), (80000000,160000000,121292629)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_26_0 : Tested law f12_26 low12 f12_26.left := by
  refine tested [(0,0,373485563), (0,160000000,213485563), (80000000,0,293485563), (80000000,160000000,133485563)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_26_1 : Tested law f12_26 high12 f12_26.right := by
  refine tested [(0,0,373485563), (0,160000000,213485563), (80000000,0,293485563), (80000000,160000000,133485563)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_27_0 : Tested law f12_27 low12 f12_27.left := by
  refine tested [(0,0,389814254), (0,160000000,229814254), (80000000,0,309814254), (80000000,160000000,149814254)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_27_1 : Tested law f12_27 high12 f12_27.right := by
  refine tested [(0,0,389814254), (0,160000000,229814254), (80000000,0,309814254), (80000000,160000000,149814254)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_28_0 : Tested law f12_28 low12 f12_28.left := by
  refine tested [(0,0,408544525), (0,160000000,248544525), (80000000,0,328544525), (80000000,160000000,168544525)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_28_1 : Tested law f12_28 high12 f12_28.right := by
  refine tested [(0,0,408544525), (0,160000000,248544525), (80000000,0,328544525), (80000000,160000000,168544525)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_29_0 : Tested law f12_29 low12 f12_29.left := by
  refine tested [(0,0,434553387), (0,160000000,274553387), (80000000,0,354553387), (80000000,160000000,194553387)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_29_1 : Tested law f12_29 high12 f12_29.right := by
  refine tested [(0,0,434553387), (0,160000000,274553387), (80000000,0,354553387), (80000000,160000000,194553387)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_30_0 : Tested law f12_30 low12 f12_30.left := by
  refine tested [(0,0,462689047), (0,160000000,302689047), (80000000,0,382689047), (80000000,160000000,222689047)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_30_1 : Tested law f12_30 high12 f12_30.right := by
  refine tested [(0,0,462689047), (0,160000000,302689047), (80000000,0,382689047), (80000000,160000000,222689047)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_31_0 : Tested law f12_31 low12 f12_31.left := by
  refine tested [(0,0,498864946), (0,160000000,338864946), (80000000,0,418864946), (80000000,160000000,258864946)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_31_1 : Tested law f12_31 high12 f12_31.right := by
  refine tested [(0,0,498864946), (0,160000000,338864946), (80000000,0,418864946), (80000000,160000000,258864946)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_32_0 : Tested law f12_32 low12 f12_32.left := by
  refine tested [(0,0,546212079), (0,160000000,386212079), (80000000,0,466212079), (80000000,160000000,306212079)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_32_1 : Tested law f12_32 high12 f12_32.right := by
  refine tested [(0,0,546212079), (0,160000000,386212079), (80000000,0,466212079), (80000000,160000000,306212079)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_33_0 : Tested law f12_33 low12 f12_33.left := by
  refine tested [(0,0,607520616), (0,160000000,447520616), (80000000,0,527520616), (80000000,160000000,367520616)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_33_1 : Tested law f12_33 high12 f12_33.right := by
  refine tested [(0,0,607520616), (0,160000000,447520616), (80000000,0,527520616), (80000000,160000000,367520616)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_34_0 : Tested law f12_34 low12 f12_34.left := by
  refine tested [(0,0,688547736), (0,160000000,528547736), (80000000,0,608547736), (80000000,160000000,448547736)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_34_1 : Tested law f12_34 high12 f12_34.right := by
  refine tested [(0,0,688547736), (0,160000000,528547736), (80000000,0,608547736), (80000000,160000000,448547736)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_35_0 : Tested law f12_35 low12 f12_35.left := by
  refine tested [(0,0,760000000), (0,160000000,600000000), (80000000,0,680000000), (80000000,160000000,520000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_35_1 : Tested law f12_35 high12 f12_35.right := by
  refine tested [(0,0,760000000), (0,160000000,600000000), (80000000,0,680000000), (80000000,160000000,520000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_36_0 : Tested law f12_36 low12 f12_36.left := by
  refine tested [(0,51807996,760000000), (0,160000000,651807996), (51807996,0,760000000), (80000000,0,731807996), (80000000,160000000,571807996)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_36_1 : Tested law f12_36 high12 f12_36.right := by
  refine tested [(0,51807996,760000000), (0,160000000,651807996), (51807996,0,760000000), (80000000,0,731807996), (80000000,160000000,571807996)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_37_0 : Tested law f12_37 low12 f12_37.left := by
  refine tested [(0,80000000,760000000), (0,160000000,680000000), (80000000,0,760000000), (80000000,160000000,600000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_37_1 : Tested law f12_37 high12 f12_37.right := by
  refine tested [(0,80000000,760000000), (0,160000000,680000000), (80000000,0,760000000), (80000000,160000000,600000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_38_0 : Tested law f12_38 low12 f12_38.left := by
  refine tested [(0,122783996,760000000), (0,160000000,722783996), (80000000,42783996,760000000), (80000000,160000000,642783996)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_38_1 : Tested law f12_38 high12 f12_38.right := by
  refine tested [(0,122783996,760000000), (0,160000000,722783996), (80000000,42783996,760000000), (80000000,160000000,642783996)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows12_39_0 : Tested law f12_39 low12 f12_39.left := by
  refine tested [(0,160000000,760000000), (80000000,80000000,760000000), (80000000,160000000,680000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows12_39_1 : Tested law f12_39 high12 f12_39.right := by
  refine tested [(0,160000000,760000000), (80000000,80000000,760000000), (80000000,160000000,680000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows12_40_0 : Tested law f12_40 low12 f12_40.left := by
  refine tested [(16103126,160000000,760000000), (80000000,96103126,760000000), (80000000,160000000,696103126)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows12_40_1 : Tested law f12_40 high12 f12_40.right := by
  refine tested [(16103126,160000000,760000000), (80000000,96103126,760000000), (80000000,160000000,696103126)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows12_41_0 : Tested law f12_41 low12 f12_41.left := by
  refine tested [(30684859,160000000,760000000), (80000000,110684859,760000000), (80000000,160000000,710684859)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows12_41_1 : Tested law f12_41 high12 f12_41.right := by
  refine tested [(30684859,160000000,760000000), (80000000,110684859,760000000), (80000000,160000000,710684859)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows12_42_0 : Tested law f12_42 low12 f12_42.left := by
  refine tested [(48311891,160000000,760000000), (80000000,128311891,760000000), (80000000,160000000,728311891)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows12_42_1 : Tested law f12_42 high12 f12_42.right := by
  refine tested [(48311891,160000000,760000000), (80000000,128311891,760000000), (80000000,160000000,728311891)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows12_43_0 : Tested law f12_43 low12 f12_43.left := by
  refine tested [(60317855,160000000,760000000), (80000000,140317855,760000000), (80000000,160000000,740317855)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows12_43_1 : Tested law f12_43 high12 f12_43.right := by
  refine tested [(60317855,160000000,760000000), (80000000,140317855,760000000), (80000000,160000000,740317855)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows12_44_0 : Tested law f12_44 low12 f12_44.left := by
  refine tested [(67273381,160000000,760000000), (80000000,147273381,760000000), (80000000,160000000,747273381)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows12_44_1 : Tested law f12_44 high12 f12_44.right := by
  refine tested [(67273381,160000000,760000000), (80000000,147273381,760000000), (80000000,160000000,747273381)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows12_45_0 : Tested law f12_45 low12 f12_45.left := by
  refine tested [(74370125,160000000,760000000), (80000000,154370125,760000000), (80000000,160000000,754370125)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows12_45_1 : Tested law f12_45 high12 f12_45.right := by
  refine tested [(74370125,160000000,760000000), (80000000,154370125,760000000), (80000000,160000000,754370125)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows12_46_0 : Tested law f12_46 low12 f12_46.left := by
  refine tested [(78000000,160000000,760000000), (80000000,158000000,760000000), (80000000,160000000,758000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows12_46_1 : Tested law f12_46 high12 f12_46.right := by
  refine tested [(78000000,160000000,760000000), (80000000,158000000,760000000), (80000000,160000000,758000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel


end
end N18.Triple
