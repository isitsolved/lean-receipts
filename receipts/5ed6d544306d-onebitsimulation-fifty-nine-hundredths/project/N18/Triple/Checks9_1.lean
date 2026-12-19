import N18.Triple.Frames9

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

theorem rows9_1_0 : Tested law f9_1 low9 f9_1.left := by
  refine tested [(0,0,4000000), (0,4000000,0), (4000000,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows9_1_1 : Tested law f9_1 high9 f9_1.right := by
  refine tested [(0,0,4000000), (0,4000000,0), (4000000,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows9_2_0 : Tested law f9_2 low9 f9_2.left := by
  refine tested [(0,0,17167953), (0,17167953,0), (17167953,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows9_2_1 : Tested law f9_2 high9 f9_2.right := by
  refine tested [(0,0,17167953), (0,17167953,0), (17167953,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows9_3_0 : Tested law f9_3 low9 f9_3.left := by
  refine tested [(0,0,37099001), (0,37099001,0), (37099001,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows9_3_1 : Tested law f9_3 high9 f9_3.right := by
  refine tested [(0,0,37099001), (0,37099001,0), (37099001,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows9_4_0 : Tested law f9_4 low9 f9_4.left := by
  refine tested [(0,0,57334784), (0,57334784,0), (57334784,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows9_4_1 : Tested law f9_4 high9 f9_4.right := by
  refine tested [(0,0,57334784), (0,57334784,0), (57334784,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows9_5_0 : Tested law f9_5 low9 f9_5.left := by
  refine tested [(0,0,76389858), (0,76389858,0), (76389858,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows9_5_1 : Tested law f9_5 high9 f9_5.right := by
  refine tested [(0,0,76389858), (0,76389858,0), (76389858,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows9_6_0 : Tested law f9_6 low9 f9_6.left := by
  refine tested [(0,0,80000000), (0,80000000,0), (80000000,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows9_6_1 : Tested law f9_6 high9 f9_6.right := by
  refine tested [(0,0,80000000), (0,80000000,0), (80000000,0,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows9_7_0 : Tested law f9_7 low9 f9_7.left := by
  refine tested [(0,0,94235981), (0,94235981,0), (80000000,0,14235981), (80000000,14235981,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_7_1 : Tested law f9_7 high9 f9_7.right := by
  refine tested [(0,0,94235981), (0,94235981,0), (80000000,0,14235981), (80000000,14235981,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_8_0 : Tested law f9_8 low9 f9_8.left := by
  refine tested [(0,0,108043903), (0,108043903,0), (80000000,0,28043903), (80000000,28043903,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_8_1 : Tested law f9_8 high9 f9_8.right := by
  refine tested [(0,0,108043903), (0,108043903,0), (80000000,0,28043903), (80000000,28043903,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_9_0 : Tested law f9_9 low9 f9_9.left := by
  refine tested [(0,0,122350005), (0,122350005,0), (80000000,0,42350005), (80000000,42350005,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_9_1 : Tested law f9_9 high9 f9_9.right := by
  refine tested [(0,0,122350005), (0,122350005,0), (80000000,0,42350005), (80000000,42350005,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_10_0 : Tested law f9_10 low9 f9_10.left := by
  refine tested [(0,0,138203094), (0,138203094,0), (80000000,0,58203094), (80000000,58203094,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_10_1 : Tested law f9_10 high9 f9_10.right := by
  refine tested [(0,0,138203094), (0,138203094,0), (80000000,0,58203094), (80000000,58203094,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_11_0 : Tested law f9_11 low9 f9_11.left := by
  refine tested [(0,0,155506114), (0,155506114,0), (80000000,0,75506114), (80000000,75506114,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_11_1 : Tested law f9_11 high9 f9_11.right := by
  refine tested [(0,0,155506114), (0,155506114,0), (80000000,0,75506114), (80000000,75506114,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_12_0 : Tested law f9_12 low9 f9_12.left := by
  refine tested [(0,0,160000000), (0,160000000,0), (80000000,0,80000000), (80000000,80000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_12_1 : Tested law f9_12 high9 f9_12.right := by
  refine tested [(0,0,160000000), (0,160000000,0), (80000000,0,80000000), (80000000,80000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_13_0 : Tested law f9_13 low9 f9_13.left := by
  refine tested [(0,0,180743769), (0,160000000,20743769), (20743769,160000000,0), (80000000,0,100743769), (80000000,100743769,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_13_1 : Tested law f9_13 high9 f9_13.right := by
  refine tested [(0,0,180743769), (0,160000000,20743769), (20743769,160000000,0), (80000000,0,100743769), (80000000,100743769,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_14_0 : Tested law f9_14 low9 f9_14.left := by
  refine tested [(0,0,203666782), (0,160000000,43666782), (43666782,160000000,0), (80000000,0,123666782), (80000000,123666782,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_14_1 : Tested law f9_14 high9 f9_14.right := by
  refine tested [(0,0,203666782), (0,160000000,43666782), (43666782,160000000,0), (80000000,0,123666782), (80000000,123666782,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_15_0 : Tested law f9_15 low9 f9_15.left := by
  refine tested [(0,0,224443710), (0,160000000,64443710), (64443710,160000000,0), (80000000,0,144443710), (80000000,144443710,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_15_1 : Tested law f9_15 high9 f9_15.right := by
  refine tested [(0,0,224443710), (0,160000000,64443710), (64443710,160000000,0), (80000000,0,144443710), (80000000,144443710,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_16_0 : Tested law f9_16 low9 f9_16.left := by
  refine tested [(0,0,240000000), (0,160000000,80000000), (80000000,0,160000000), (80000000,160000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_16_1 : Tested law f9_16 high9 f9_16.right := by
  refine tested [(0,0,240000000), (0,160000000,80000000), (80000000,0,160000000), (80000000,160000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_17_0 : Tested law f9_17 low9 f9_17.left := by
  refine tested [(0,0,262560850), (0,160000000,102560850), (80000000,0,182560850), (80000000,160000000,22560850)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_17_1 : Tested law f9_17 high9 f9_17.right := by
  refine tested [(0,0,262560850), (0,160000000,102560850), (80000000,0,182560850), (80000000,160000000,22560850)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_18_0 : Tested law f9_18 low9 f9_18.left := by
  refine tested [(0,0,279892833), (0,160000000,119892833), (80000000,0,199892833), (80000000,160000000,39892833)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_18_1 : Tested law f9_18 high9 f9_18.right := by
  refine tested [(0,0,279892833), (0,160000000,119892833), (80000000,0,199892833), (80000000,160000000,39892833)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_19_0 : Tested law f9_19 low9 f9_19.left := by
  refine tested [(0,0,295985034), (0,160000000,135985034), (80000000,0,215985034), (80000000,160000000,55985034)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_19_1 : Tested law f9_19 high9 f9_19.right := by
  refine tested [(0,0,295985034), (0,160000000,135985034), (80000000,0,215985034), (80000000,160000000,55985034)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_20_0 : Tested law f9_20 low9 f9_20.left := by
  refine tested [(0,0,311197058), (0,160000000,151197058), (80000000,0,231197058), (80000000,160000000,71197058)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_20_1 : Tested law f9_20 high9 f9_20.right := by
  refine tested [(0,0,311197058), (0,160000000,151197058), (80000000,0,231197058), (80000000,160000000,71197058)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_21_0 : Tested law f9_21 low9 f9_21.left := by
  refine tested [(0,0,327034192), (0,160000000,167034192), (80000000,0,247034192), (80000000,160000000,87034192)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_21_1 : Tested law f9_21 high9 f9_21.right := by
  refine tested [(0,0,327034192), (0,160000000,167034192), (80000000,0,247034192), (80000000,160000000,87034192)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_22_0 : Tested law f9_22 low9 f9_22.left := by
  refine tested [(0,0,344433146), (0,160000000,184433146), (80000000,0,264433146), (80000000,160000000,104433146)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_22_1 : Tested law f9_22 high9 f9_22.right := by
  refine tested [(0,0,344433146), (0,160000000,184433146), (80000000,0,264433146), (80000000,160000000,104433146)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_23_0 : Tested law f9_23 low9 f9_23.left := by
  refine tested [(0,0,363275093), (0,160000000,203275093), (80000000,0,283275093), (80000000,160000000,123275093)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_23_1 : Tested law f9_23 high9 f9_23.right := by
  refine tested [(0,0,363275093), (0,160000000,203275093), (80000000,0,283275093), (80000000,160000000,123275093)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_24_0 : Tested law f9_24 low9 f9_24.left := by
  refine tested [(0,0,383959568), (0,160000000,223959568), (80000000,0,303959568), (80000000,160000000,143959568)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_24_1 : Tested law f9_24 high9 f9_24.right := by
  refine tested [(0,0,383959568), (0,160000000,223959568), (80000000,0,303959568), (80000000,160000000,143959568)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_25_0 : Tested law f9_25 low9 f9_25.left := by
  refine tested [(0,0,410753243), (0,160000000,250753243), (80000000,0,330753243), (80000000,160000000,170753243)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_25_1 : Tested law f9_25 high9 f9_25.right := by
  refine tested [(0,0,410753243), (0,160000000,250753243), (80000000,0,330753243), (80000000,160000000,170753243)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_26_0 : Tested law f9_26 low9 f9_26.left := by
  refine tested [(0,0,441861037), (0,160000000,281861037), (80000000,0,361861037), (80000000,160000000,201861037)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_26_1 : Tested law f9_26 high9 f9_26.right := by
  refine tested [(0,0,441861037), (0,160000000,281861037), (80000000,0,361861037), (80000000,160000000,201861037)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_27_0 : Tested law f9_27 low9 f9_27.left := by
  refine tested [(0,0,479103419), (0,160000000,319103419), (80000000,0,399103419), (80000000,160000000,239103419)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_27_1 : Tested law f9_27 high9 f9_27.right := by
  refine tested [(0,0,479103419), (0,160000000,319103419), (80000000,0,399103419), (80000000,160000000,239103419)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_28_0 : Tested law f9_28 low9 f9_28.left := by
  refine tested [(0,0,526431156), (0,160000000,366431156), (80000000,0,446431156), (80000000,160000000,286431156)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_28_1 : Tested law f9_28 high9 f9_28.right := by
  refine tested [(0,0,526431156), (0,160000000,366431156), (80000000,0,446431156), (80000000,160000000,286431156)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_29_0 : Tested law f9_29 low9 f9_29.left := by
  refine tested [(0,0,586948043), (0,160000000,426948043), (80000000,0,506948043), (80000000,160000000,346948043)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_29_1 : Tested law f9_29 high9 f9_29.right := by
  refine tested [(0,0,586948043), (0,160000000,426948043), (80000000,0,506948043), (80000000,160000000,346948043)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_30_0 : Tested law f9_30 low9 f9_30.left := by
  refine tested [(0,0,661971050), (0,160000000,501971050), (80000000,0,581971050), (80000000,160000000,421971050)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_30_1 : Tested law f9_30 high9 f9_30.right := by
  refine tested [(0,0,661971050), (0,160000000,501971050), (80000000,0,581971050), (80000000,160000000,421971050)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_31_0 : Tested law f9_31 low9 f9_31.left := by
  refine tested [(0,0,737869691), (0,160000000,577869691), (80000000,0,657869691), (80000000,160000000,497869691)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_31_1 : Tested law f9_31 high9 f9_31.right := by
  refine tested [(0,0,737869691), (0,160000000,577869691), (80000000,0,657869691), (80000000,160000000,497869691)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_32_0 : Tested law f9_32 low9 f9_32.left := by
  refine tested [(0,0,760000000), (0,160000000,600000000), (80000000,0,680000000), (80000000,160000000,520000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_32_1 : Tested law f9_32 high9 f9_32.right := by
  refine tested [(0,0,760000000), (0,160000000,600000000), (80000000,0,680000000), (80000000,160000000,520000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_33_0 : Tested law f9_33 low9 f9_33.left := by
  refine tested [(0,61998178,760000000), (0,160000000,661998178), (61998178,0,760000000), (80000000,0,741998178), (80000000,160000000,581998178)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_33_1 : Tested law f9_33 high9 f9_33.right := by
  refine tested [(0,61998178,760000000), (0,160000000,661998178), (61998178,0,760000000), (80000000,0,741998178), (80000000,160000000,581998178)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_34_0 : Tested law f9_34 low9 f9_34.left := by
  refine tested [(0,80000000,760000000), (0,160000000,680000000), (80000000,0,760000000), (80000000,160000000,600000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_34_1 : Tested law f9_34 high9 f9_34.right := by
  refine tested [(0,80000000,760000000), (0,160000000,680000000), (80000000,0,760000000), (80000000,160000000,600000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_35_0 : Tested law f9_35 low9 f9_35.left := by
  refine tested [(0,126160185,760000000), (0,160000000,726160185), (80000000,46160185,760000000), (80000000,160000000,646160185)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_35_1 : Tested law f9_35 high9 f9_35.right := by
  refine tested [(0,126160185,760000000), (0,160000000,726160185), (80000000,46160185,760000000), (80000000,160000000,646160185)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows9_36_0 : Tested law f9_36 low9 f9_36.left := by
  refine tested [(0,160000000,760000000), (80000000,80000000,760000000), (80000000,160000000,680000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows9_36_1 : Tested law f9_36 high9 f9_36.right := by
  refine tested [(0,160000000,760000000), (80000000,80000000,760000000), (80000000,160000000,680000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows9_37_0 : Tested law f9_37 low9 f9_37.left := by
  refine tested [(18612259,160000000,760000000), (80000000,98612259,760000000), (80000000,160000000,698612259)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows9_37_1 : Tested law f9_37 high9 f9_37.right := by
  refine tested [(18612259,160000000,760000000), (80000000,98612259,760000000), (80000000,160000000,698612259)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows9_38_0 : Tested law f9_38 low9 f9_38.left := by
  refine tested [(35192009,160000000,760000000), (80000000,115192009,760000000), (80000000,160000000,715192009)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows9_38_1 : Tested law f9_38 high9 f9_38.right := by
  refine tested [(35192009,160000000,760000000), (80000000,115192009,760000000), (80000000,160000000,715192009)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows9_39_0 : Tested law f9_39 low9 f9_39.left := by
  refine tested [(54254011,160000000,760000000), (80000000,134254011,760000000), (80000000,160000000,734254011)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows9_39_1 : Tested law f9_39 high9 f9_39.right := by
  refine tested [(54254011,160000000,760000000), (80000000,134254011,760000000), (80000000,160000000,734254011)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows9_40_0 : Tested law f9_40 low9 f9_40.left := by
  refine tested [(64182169,160000000,760000000), (80000000,144182169,760000000), (80000000,160000000,744182169)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows9_40_1 : Tested law f9_40 high9 f9_40.right := by
  refine tested [(64182169,160000000,760000000), (80000000,144182169,760000000), (80000000,160000000,744182169)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows9_41_0 : Tested law f9_41 low9 f9_41.left := by
  refine tested [(71566556,160000000,760000000), (80000000,151566556,760000000), (80000000,160000000,751566556)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows9_41_1 : Tested law f9_41 high9 f9_41.right := by
  refine tested [(71566556,160000000,760000000), (80000000,151566556,760000000), (80000000,160000000,751566556)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows9_42_0 : Tested law f9_42 low9 f9_42.left := by
  refine tested [(77152079,160000000,760000000), (80000000,157152079,760000000), (80000000,160000000,757152079)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows9_42_1 : Tested law f9_42 high9 f9_42.right := by
  refine tested [(77152079,160000000,760000000), (80000000,157152079,760000000), (80000000,160000000,757152079)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows9_43_0 : Tested law f9_43 low9 f9_43.left := by
  refine tested [(78000000,160000000,760000000), (80000000,158000000,760000000), (80000000,160000000,758000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows9_43_1 : Tested law f9_43 high9 f9_43.right := by
  refine tested [(78000000,160000000,760000000), (80000000,158000000,760000000), (80000000,160000000,758000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel


end
end N18.Triple
