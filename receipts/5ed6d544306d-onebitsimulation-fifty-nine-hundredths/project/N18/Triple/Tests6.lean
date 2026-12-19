import N18.Triple.Constraints
import N18.Triple.Meshes
import N18.Triple.Rules
import N18.Triple.Checks6_1
import N18.Triple.Checks6_2
import N18.Triple.Checks6_3
import N18.Triple.Checks6_4
import N18.Triple.Checks6_5
import N18.Triple.Checks6_6
import N18.Triple.Checks6_7
import N18.Triple.Checks6_8
import N18.Triple.Checks6_9
import N18.Triple.Checks6_10
import N18.Triple.Checks6_11

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

theorem covered6 : Covers band6 := by
  apply covers_of complete6
  exact ⟨
    ⟨meshOk601,⟨certified512⟩,inputs6_1.1,inputs6_1.2,rows6_1_0,rows6_1_1⟩,
    ⟨meshOk571,⟨certified512⟩,inputs6_2.1,inputs6_2.2,rows6_2_0,rows6_2_1⟩,
    ⟨meshOk675,⟨certified1024⟩,inputs6_3.1,inputs6_3.2,rows6_3_0,rows6_3_1⟩,
    ⟨meshOk633,⟨certified1024⟩,inputs6_4.1,inputs6_4.2,rows6_4_0,rows6_4_1⟩,
    ⟨meshOk441,⟨certified512⟩,inputs6_5.1,inputs6_5.2,rows6_5_0,rows6_5_1⟩,
    ⟨meshOk415,⟨certified512⟩,inputs6_6.1,inputs6_6.2,rows6_6_0,rows6_6_1⟩,
    ⟨meshOk405,⟨certified512⟩,inputs6_7.1,inputs6_7.2,rows6_7_0,rows6_7_1⟩,
    ⟨meshOk322,⟨certified512⟩,inputs6_8.1,inputs6_8.2,rows6_8_0,rows6_8_1⟩,
    ⟨meshOk233,⟨certified256⟩,inputs6_9.1,inputs6_9.2,rows6_9_0,rows6_9_1⟩,
    ⟨meshOk156,⟨certified256⟩,inputs6_10.1,inputs6_10.2,rows6_10_0,rows6_10_1⟩,
    ⟨meshOk103,⟨certified128⟩,inputs6_11.1,inputs6_11.2,rows6_11_0,rows6_11_1⟩,
    ⟨meshOk65,⟨certified64⟩,inputs6_12.1,inputs6_12.2,rows6_12_0,rows6_12_1⟩,
    ⟨meshOk52,⟨certified64⟩,inputs6_13.1,inputs6_13.2,rows6_13_0,rows6_13_1⟩,
    ⟨meshOk64,⟨certified64⟩,inputs6_14.1,inputs6_14.2,rows6_14_0,rows6_14_1⟩,
    ⟨meshOk80,⟨certified128⟩,inputs6_15.1,inputs6_15.2,rows6_15_0,rows6_15_1⟩,
    ⟨meshOk95,⟨certified128⟩,inputs6_16.1,inputs6_16.2,rows6_16_0,rows6_16_1⟩,
    ⟨meshOk107,⟨certified128⟩,inputs6_17.1,inputs6_17.2,rows6_17_0,rows6_17_1⟩,
    ⟨meshOk111,⟨certified128⟩,inputs6_18.1,inputs6_18.2,rows6_18_0,rows6_18_1⟩,
    ⟨meshOk106,⟨certified128⟩,inputs6_19.1,inputs6_19.2,rows6_19_0,rows6_19_1⟩,
    ⟨meshOk80,⟨certified128⟩,inputs6_20.1,inputs6_20.2,rows6_20_0,rows6_20_1⟩,
    ⟨meshOk55,⟨certified64⟩,inputs6_21.1,inputs6_21.2,rows6_21_0,rows6_21_1⟩,
    ⟨meshOk50,⟨certified64⟩,inputs6_22.1,inputs6_22.2,rows6_22_0,rows6_22_1⟩,
    ⟨meshOk51,⟨certified64⟩,inputs6_23.1,inputs6_23.2,rows6_23_0,rows6_23_1⟩,
    ⟨meshOk51,⟨certified64⟩,inputs6_24.1,inputs6_24.2,rows6_24_0,rows6_24_1⟩,
    ⟨meshOk42,⟨certified64⟩,inputs6_25.1,inputs6_25.2,rows6_25_0,rows6_25_1⟩,
    ⟨meshOk38,⟨certified64⟩,inputs6_26.1,inputs6_26.2,rows6_26_0,rows6_26_1⟩,
    ⟨meshOk37,⟨certified64⟩,inputs6_27.1,inputs6_27.2,rows6_27_0,rows6_27_1⟩,
    ⟨meshOk38,⟨certified64⟩,inputs6_28.1,inputs6_28.2,rows6_28_0,rows6_28_1⟩,
    ⟨meshOk35,⟨certified64⟩,inputs6_29.1,inputs6_29.2,rows6_29_0,rows6_29_1⟩,
    ⟨meshOk32,⟨certified64⟩,inputs6_30.1,inputs6_30.2,rows6_30_0,rows6_30_1⟩,
    ⟨meshOk28,⟨certified64⟩,inputs6_31.1,inputs6_31.2,rows6_31_0,rows6_31_1⟩,
    ⟨meshOk25,⟨certified64⟩,inputs6_32.1,inputs6_32.2,rows6_32_0,rows6_32_1⟩,
    ⟨meshOk23,⟨certified64⟩,inputs6_33.1,inputs6_33.2,rows6_33_0,rows6_33_1⟩,
    ⟨meshOk22,⟨certified64⟩,inputs6_34.1,inputs6_34.2,rows6_34_0,rows6_34_1⟩,
    ⟨meshOk24,⟨certified64⟩,inputs6_35.1,inputs6_35.2,rows6_35_0,rows6_35_1⟩,
    ⟨meshOk24,⟨certified64⟩,inputs6_36.1,inputs6_36.2,rows6_36_0,rows6_36_1⟩,
    ⟨meshOk29,⟨certified64⟩,inputs6_37.1,inputs6_37.2,rows6_37_0,rows6_37_1⟩,
    ⟨meshOk33,⟨certified64⟩,inputs6_38.1,inputs6_38.2,rows6_38_0,rows6_38_1⟩,
    ⟨meshOk43,⟨certified64⟩,inputs6_39.1,inputs6_39.2,rows6_39_0,rows6_39_1⟩,
    ⟨meshOk61,⟨certified64⟩,inputs6_40.1,inputs6_40.2,rows6_40_0,rows6_40_1⟩,
    ⟨meshOk91,⟨certified128⟩,inputs6_41.1,inputs6_41.2,rows6_41_0,rows6_41_1⟩,
    ⟨meshOk181,⟨certified256⟩,inputs6_42.1,inputs6_42.2,rows6_42_0,rows6_42_1⟩,
    ⟨meshOk245,⟨certified256⟩,inputs6_43.1,inputs6_43.2,rows6_43_0,rows6_43_1⟩,
    True.intro⟩

#print axioms covered6

end
end N18.Triple
