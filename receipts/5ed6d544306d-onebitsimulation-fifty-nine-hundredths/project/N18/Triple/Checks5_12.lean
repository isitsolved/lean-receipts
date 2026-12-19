import N18.Triple.Frames5

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

theorem rows5_17_0 : Tested law f5_17 low5 f5_17.left := by
  refine tested [(0,0,136277567), (0,136277567,0), (80000000,0,56277567), (80000000,56277567,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_17_1 : Tested law f5_17 high5 f5_17.right := by
  refine tested [(0,0,136277567), (0,136277567,0), (80000000,0,56277567), (80000000,56277567,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_18_0 : Tested law f5_18 low5 f5_18.left := by
  refine tested [(0,0,144928730), (0,144928730,0), (80000000,0,64928730), (80000000,64928730,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_18_1 : Tested law f5_18 high5 f5_18.right := by
  refine tested [(0,0,144928730), (0,144928730,0), (80000000,0,64928730), (80000000,64928730,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_19_0 : Tested law f5_19 low5 f5_19.left := by
  refine tested [(0,0,153232326), (0,153232326,0), (80000000,0,73232326), (80000000,73232326,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_19_1 : Tested law f5_19 high5 f5_19.right := by
  refine tested [(0,0,153232326), (0,153232326,0), (80000000,0,73232326), (80000000,73232326,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_20_0 : Tested law f5_20 low5 f5_20.left := by
  refine tested [(0,0,160000000), (0,160000000,0), (80000000,0,80000000), (80000000,80000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_20_1 : Tested law f5_20 high5 f5_20.right := by
  refine tested [(0,0,160000000), (0,160000000,0), (80000000,0,80000000), (80000000,80000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_21_0 : Tested law f5_21 low5 f5_21.left := by
  refine tested [(0,0,171397065), (0,160000000,11397065), (11397065,160000000,0), (80000000,0,91397065), (80000000,91397065,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_21_1 : Tested law f5_21 high5 f5_21.right := by
  refine tested [(0,0,171397065), (0,160000000,11397065), (11397065,160000000,0), (80000000,0,91397065), (80000000,91397065,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_22_0 : Tested law f5_22 low5 f5_22.left := by
  refine tested [(0,0,187155375), (0,160000000,27155375), (27155375,160000000,0), (80000000,0,107155375), (80000000,107155375,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_22_1 : Tested law f5_22 high5 f5_22.right := by
  refine tested [(0,0,187155375), (0,160000000,27155375), (27155375,160000000,0), (80000000,0,107155375), (80000000,107155375,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_23_0 : Tested law f5_23 low5 f5_23.left := by
  refine tested [(0,0,207789088), (0,160000000,47789088), (47789088,160000000,0), (80000000,0,127789088), (80000000,127789088,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_23_1 : Tested law f5_23 high5 f5_23.right := by
  refine tested [(0,0,207789088), (0,160000000,47789088), (47789088,160000000,0), (80000000,0,127789088), (80000000,127789088,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_24_0 : Tested law f5_24 low5 f5_24.left := by
  refine tested [(0,0,230037283), (0,160000000,70037283), (70037283,160000000,0), (80000000,0,150037283), (80000000,150037283,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_24_1 : Tested law f5_24 high5 f5_24.right := by
  refine tested [(0,0,230037283), (0,160000000,70037283), (70037283,160000000,0), (80000000,0,150037283), (80000000,150037283,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_25_0 : Tested law f5_25 low5 f5_25.left := by
  refine tested [(0,0,240000000), (0,160000000,80000000), (80000000,0,160000000), (80000000,160000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_25_1 : Tested law f5_25 high5 f5_25.right := by
  refine tested [(0,0,240000000), (0,160000000,80000000), (80000000,0,160000000), (80000000,160000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_26_0 : Tested law f5_26 low5 f5_26.left := by
  refine tested [(0,0,274955068), (0,160000000,114955068), (80000000,0,194955068), (80000000,160000000,34955068)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_26_1 : Tested law f5_26 high5 f5_26.right := by
  refine tested [(0,0,274955068), (0,160000000,114955068), (80000000,0,194955068), (80000000,160000000,34955068)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_27_0 : Tested law f5_27 low5 f5_27.left := by
  refine tested [(0,0,310831329), (0,160000000,150831329), (80000000,0,230831329), (80000000,160000000,70831329)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_27_1 : Tested law f5_27 high5 f5_27.right := by
  refine tested [(0,0,310831329), (0,160000000,150831329), (80000000,0,230831329), (80000000,160000000,70831329)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_28_0 : Tested law f5_28 low5 f5_28.left := by
  refine tested [(0,0,357472212), (0,160000000,197472212), (80000000,0,277472212), (80000000,160000000,117472212)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_28_1 : Tested law f5_28 high5 f5_28.right := by
  refine tested [(0,0,357472212), (0,160000000,197472212), (80000000,0,277472212), (80000000,160000000,117472212)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_29_0 : Tested law f5_29 low5 f5_29.left := by
  refine tested [(0,0,394035997), (0,160000000,234035997), (80000000,0,314035997), (80000000,160000000,154035997)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_29_1 : Tested law f5_29 high5 f5_29.right := by
  refine tested [(0,0,394035997), (0,160000000,234035997), (80000000,0,314035997), (80000000,160000000,154035997)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_30_0 : Tested law f5_30 low5 f5_30.left := by
  refine tested [(0,0,430253813), (0,160000000,270253813), (80000000,0,350253813), (80000000,160000000,190253813)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_30_1 : Tested law f5_30 high5 f5_30.right := by
  refine tested [(0,0,430253813), (0,160000000,270253813), (80000000,0,350253813), (80000000,160000000,190253813)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_31_0 : Tested law f5_31 low5 f5_31.left := by
  refine tested [(0,0,471270595), (0,160000000,311270595), (80000000,0,391270595), (80000000,160000000,231270595)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_31_1 : Tested law f5_31 high5 f5_31.right := by
  refine tested [(0,0,471270595), (0,160000000,311270595), (80000000,0,391270595), (80000000,160000000,231270595)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_32_0 : Tested law f5_32 low5 f5_32.left := by
  refine tested [(0,0,519024750), (0,160000000,359024750), (80000000,0,439024750), (80000000,160000000,279024750)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_32_1 : Tested law f5_32 high5 f5_32.right := by
  refine tested [(0,0,519024750), (0,160000000,359024750), (80000000,0,439024750), (80000000,160000000,279024750)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_33_0 : Tested law f5_33 low5 f5_33.left := by
  refine tested [(0,0,581940649), (0,160000000,421940649), (80000000,0,501940649), (80000000,160000000,341940649)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_33_1 : Tested law f5_33 high5 f5_33.right := by
  refine tested [(0,0,581940649), (0,160000000,421940649), (80000000,0,501940649), (80000000,160000000,341940649)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_34_0 : Tested law f5_34 low5 f5_34.left := by
  refine tested [(0,0,654204937), (0,160000000,494204937), (80000000,0,574204937), (80000000,160000000,414204937)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_34_1 : Tested law f5_34 high5 f5_34.right := by
  refine tested [(0,0,654204937), (0,160000000,494204937), (80000000,0,574204937), (80000000,160000000,414204937)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_35_0 : Tested law f5_35 low5 f5_35.left := by
  refine tested [(0,0,734434995), (0,160000000,574434995), (80000000,0,654434995), (80000000,160000000,494434995)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_35_1 : Tested law f5_35 high5 f5_35.right := by
  refine tested [(0,0,734434995), (0,160000000,574434995), (80000000,0,654434995), (80000000,160000000,494434995)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_36_0 : Tested law f5_36 low5 f5_36.left := by
  refine tested [(0,0,760000000), (0,160000000,600000000), (80000000,0,680000000), (80000000,160000000,520000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_36_1 : Tested law f5_36 high5 f5_36.right := by
  refine tested [(0,0,760000000), (0,160000000,600000000), (80000000,0,680000000), (80000000,160000000,520000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_37_0 : Tested law f5_37 low5 f5_37.left := by
  refine tested [(0,68303334,760000000), (0,160000000,668303334), (68303334,0,760000000), (80000000,0,748303334), (80000000,160000000,588303334)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_37_1 : Tested law f5_37 high5 f5_37.right := by
  refine tested [(0,68303334,760000000), (0,160000000,668303334), (68303334,0,760000000), (80000000,0,748303334), (80000000,160000000,588303334)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_38_0 : Tested law f5_38 low5 f5_38.left := by
  refine tested [(0,80000000,760000000), (0,160000000,680000000), (80000000,0,760000000), (80000000,160000000,600000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_38_1 : Tested law f5_38 high5 f5_38.right := by
  refine tested [(0,80000000,760000000), (0,160000000,680000000), (80000000,0,760000000), (80000000,160000000,600000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_39_0 : Tested law f5_39 low5 f5_39.left := by
  refine tested [(0,133984335,760000000), (0,160000000,733984335), (80000000,53984335,760000000), (80000000,160000000,653984335)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_39_1 : Tested law f5_39 high5 f5_39.right := by
  refine tested [(0,133984335,760000000), (0,160000000,733984335), (80000000,53984335,760000000), (80000000,160000000,653984335)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows5_40_0 : Tested law f5_40 low5 f5_40.left := by
  refine tested [(0,160000000,760000000), (80000000,80000000,760000000), (80000000,160000000,680000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows5_40_1 : Tested law f5_40 high5 f5_40.right := by
  refine tested [(0,160000000,760000000), (80000000,80000000,760000000), (80000000,160000000,680000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows5_41_0 : Tested law f5_41 low5 f5_41.left := by
  refine tested [(30052750,160000000,760000000), (80000000,110052750,760000000), (80000000,160000000,710052750)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows5_41_1 : Tested law f5_41 high5 f5_41.right := by
  refine tested [(30052750,160000000,760000000), (80000000,110052750,760000000), (80000000,160000000,710052750)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows5_42_0 : Tested law f5_42 low5 f5_42.left := by
  refine tested [(52321802,160000000,760000000), (80000000,132321802,760000000), (80000000,160000000,732321802)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows5_42_1 : Tested law f5_42 high5 f5_42.right := by
  refine tested [(52321802,160000000,760000000), (80000000,132321802,760000000), (80000000,160000000,732321802)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows5_43_0 : Tested law f5_43 low5 f5_43.left := by
  refine tested [(66863436,160000000,760000000), (80000000,146863436,760000000), (80000000,160000000,746863436)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows5_43_1 : Tested law f5_43 high5 f5_43.right := by
  refine tested [(66863436,160000000,760000000), (80000000,146863436,760000000), (80000000,160000000,746863436)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows5_44_0 : Tested law f5_44 low5 f5_44.left := by
  refine tested [(76370616,160000000,760000000), (80000000,156370616,760000000), (80000000,160000000,756370616)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows5_44_1 : Tested law f5_44 high5 f5_44.right := by
  refine tested [(76370616,160000000,760000000), (80000000,156370616,760000000), (80000000,160000000,756370616)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows5_45_0 : Tested law f5_45 low5 f5_45.left := by
  refine tested [(78000000,160000000,760000000), (80000000,158000000,760000000), (80000000,160000000,758000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows5_45_1 : Tested law f5_45 high5 f5_45.right := by
  refine tested [(78000000,160000000,760000000), (80000000,158000000,760000000), (80000000,160000000,758000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel


end
end N18.Triple
