import N18.Triple.Constraints
import N18.Triple.Meshes
import N18.Triple.Rules
import N18.Triple.Checks7_1
import N18.Triple.Checks7_2
import N18.Triple.Checks7_3
import N18.Triple.Checks7_4
import N18.Triple.Checks7_5
import N18.Triple.Checks7_6
import N18.Triple.Checks7_7
import N18.Triple.Checks7_8
import N18.Triple.Checks7_9
import N18.Triple.Checks7_10

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

theorem covered7 : Covers band7 := by
  apply covers_of complete7
  exact ⟨
    ⟨meshOk606,⟨certified512⟩,inputs7_1.1,inputs7_1.2,rows7_1_0,rows7_1_1⟩,
    ⟨meshOk564,⟨certified512⟩,inputs7_2.1,inputs7_2.2,rows7_2_0,rows7_2_1⟩,
    ⟨meshOk652,⟨certified1024⟩,inputs7_3.1,inputs7_3.2,rows7_3_0,rows7_3_1⟩,
    ⟨meshOk585,⟨certified512⟩,inputs7_4.1,inputs7_4.2,rows7_4_0,rows7_4_1⟩,
    ⟨meshOk403,⟨certified512⟩,inputs7_5.1,inputs7_5.2,rows7_5_0,rows7_5_1⟩,
    ⟨meshOk384,⟨certified512⟩,inputs7_6.1,inputs7_6.2,rows7_6_0,rows7_6_1⟩,
    ⟨meshOk358,⟨certified512⟩,inputs7_7.1,inputs7_7.2,rows7_7_0,rows7_7_1⟩,
    ⟨meshOk274,⟨certified256⟩,inputs7_8.1,inputs7_8.2,rows7_8_0,rows7_8_1⟩,
    ⟨meshOk186,⟨certified256⟩,inputs7_9.1,inputs7_9.2,rows7_9_0,rows7_9_1⟩,
    ⟨meshOk127,⟨certified128⟩,inputs7_10.1,inputs7_10.2,rows7_10_0,rows7_10_1⟩,
    ⟨meshOk75,⟨certified64⟩,inputs7_11.1,inputs7_11.2,rows7_11_0,rows7_11_1⟩,
    ⟨meshOk52,⟨certified64⟩,inputs7_12.1,inputs7_12.2,rows7_12_0,rows7_12_1⟩,
    ⟨meshOk51,⟨certified64⟩,inputs7_13.1,inputs7_13.2,rows7_13_0,rows7_13_1⟩,
    ⟨meshOk61,⟨certified64⟩,inputs7_14.1,inputs7_14.2,rows7_14_0,rows7_14_1⟩,
    ⟨meshOk74,⟨certified64⟩,inputs7_15.1,inputs7_15.2,rows7_15_0,rows7_15_1⟩,
    ⟨meshOk86,⟨certified128⟩,inputs7_16.1,inputs7_16.2,rows7_16_0,rows7_16_1⟩,
    ⟨meshOk92,⟨certified128⟩,inputs7_17.1,inputs7_17.2,rows7_17_0,rows7_17_1⟩,
    ⟨meshOk88,⟨certified128⟩,inputs7_18.1,inputs7_18.2,rows7_18_0,rows7_18_1⟩,
    ⟨meshOk66,⟨certified64⟩,inputs7_19.1,inputs7_19.2,rows7_19_0,rows7_19_1⟩,
    ⟨meshOk49,⟨certified64⟩,inputs7_20.1,inputs7_20.2,rows7_20_0,rows7_20_1⟩,
    ⟨meshOk49,⟨certified64⟩,inputs7_21.1,inputs7_21.2,rows7_21_0,rows7_21_1⟩,
    ⟨meshOk48,⟨certified64⟩,inputs7_22.1,inputs7_22.2,rows7_22_0,rows7_22_1⟩,
    ⟨meshOk41,⟨certified64⟩,inputs7_23.1,inputs7_23.2,rows7_23_0,rows7_23_1⟩,
    ⟨meshOk36,⟨certified64⟩,inputs7_24.1,inputs7_24.2,rows7_24_0,rows7_24_1⟩,
    ⟨meshOk35,⟨certified64⟩,inputs7_25.1,inputs7_25.2,rows7_25_0,rows7_25_1⟩,
    ⟨meshOk36,⟨certified64⟩,inputs7_26.1,inputs7_26.2,rows7_26_0,rows7_26_1⟩,
    ⟨meshOk34,⟨certified64⟩,inputs7_27.1,inputs7_27.2,rows7_27_0,rows7_27_1⟩,
    ⟨meshOk30,⟨certified64⟩,inputs7_28.1,inputs7_28.2,rows7_28_0,rows7_28_1⟩,
    ⟨meshOk27,⟨certified64⟩,inputs7_29.1,inputs7_29.2,rows7_29_0,rows7_29_1⟩,
    ⟨meshOk24,⟨certified64⟩,inputs7_30.1,inputs7_30.2,rows7_30_0,rows7_30_1⟩,
    ⟨meshOk22,⟨certified64⟩,inputs7_31.1,inputs7_31.2,rows7_31_0,rows7_31_1⟩,
    ⟨meshOk22,⟨certified64⟩,inputs7_32.1,inputs7_32.2,rows7_32_0,rows7_32_1⟩,
    ⟨meshOk23,⟨certified64⟩,inputs7_33.1,inputs7_33.2,rows7_33_0,rows7_33_1⟩,
    ⟨meshOk24,⟨certified64⟩,inputs7_34.1,inputs7_34.2,rows7_34_0,rows7_34_1⟩,
    ⟨meshOk29,⟨certified64⟩,inputs7_35.1,inputs7_35.2,rows7_35_0,rows7_35_1⟩,
    ⟨meshOk33,⟨certified64⟩,inputs7_36.1,inputs7_36.2,rows7_36_0,rows7_36_1⟩,
    ⟨meshOk43,⟨certified64⟩,inputs7_37.1,inputs7_37.2,rows7_37_0,rows7_37_1⟩,
    ⟨meshOk61,⟨certified64⟩,inputs7_38.1,inputs7_38.2,rows7_38_0,rows7_38_1⟩,
    ⟨meshOk92,⟨certified128⟩,inputs7_39.1,inputs7_39.2,rows7_39_0,rows7_39_1⟩,
    ⟨meshOk246,⟨certified256⟩,inputs7_40.1,inputs7_40.2,rows7_40_0,rows7_40_1⟩,
    True.intro⟩

#print axioms covered7

end
end N18.Triple
