import N18.Triple.Constraints
import N18.Triple.Meshes
import N18.Triple.Rules
import N18.Triple.Checks2_1
import N18.Triple.Checks2_2
import N18.Triple.Checks2_3
import N18.Triple.Checks2_4
import N18.Triple.Checks2_5
import N18.Triple.Checks2_6
import N18.Triple.Checks2_7
import N18.Triple.Checks2_8
import N18.Triple.Checks2_9
import N18.Triple.Checks2_10

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

theorem covered2 : Covers band2 := by
  apply covers_of complete2
  exact ⟨
    ⟨meshOk637,⟨certified1024⟩,inputs2_1.1,inputs2_1.2,rows2_1_0,rows2_1_1⟩,
    ⟨meshOk512,⟨certified1024⟩,inputs2_2.1,inputs2_2.2,rows2_2_0,rows2_2_1⟩,
    ⟨meshOk568,⟨certified1024⟩,inputs2_3.1,inputs2_3.2,rows2_3_0,rows2_3_1⟩,
    ⟨meshOk489,⟨certified512⟩,inputs2_4.1,inputs2_4.2,rows2_4_0,rows2_4_1⟩,
    ⟨meshOk340,⟨certified512⟩,inputs2_5.1,inputs2_5.2,rows2_5_0,rows2_5_1⟩,
    ⟨meshOk250,⟨certified512⟩,inputs2_6.1,inputs2_6.2,rows2_6_0,rows2_6_1⟩,
    ⟨meshOk141,⟨certified256⟩,inputs2_7.1,inputs2_7.2,rows2_7_0,rows2_7_1⟩,
    ⟨meshOk76,⟨certified128⟩,inputs2_8.1,inputs2_8.2,rows2_8_0,rows2_8_1⟩,
    ⟨meshOk45,⟨certified64⟩,inputs2_9.1,inputs2_9.2,rows2_9_0,rows2_9_1⟩,
    ⟨meshOk32,⟨certified64⟩,inputs2_10.1,inputs2_10.2,rows2_10_0,rows2_10_1⟩,
    ⟨meshOk22,⟨certified64⟩,inputs2_11.1,inputs2_11.2,rows2_11_0,rows2_11_1⟩,
    ⟨meshOk20,⟨certified64⟩,inputs2_12.1,inputs2_12.2,rows2_12_0,rows2_12_1⟩,
    ⟨meshOk18,⟨certified64⟩,inputs2_13.1,inputs2_13.2,rows2_13_0,rows2_13_1⟩,
    ⟨meshOk19,⟨certified64⟩,inputs2_14.1,inputs2_14.2,rows2_14_0,rows2_14_1⟩,
    ⟨meshOk21,⟨certified64⟩,inputs2_15.1,inputs2_15.2,rows2_15_0,rows2_15_1⟩,
    ⟨meshOk23,⟨certified64⟩,inputs2_16.1,inputs2_16.2,rows2_16_0,rows2_16_1⟩,
    ⟨meshOk26,⟨certified64⟩,inputs2_17.1,inputs2_17.2,rows2_17_0,rows2_17_1⟩,
    ⟨meshOk28,⟨certified64⟩,inputs2_18.1,inputs2_18.2,rows2_18_0,rows2_18_1⟩,
    ⟨meshOk28,⟨certified64⟩,inputs2_19.1,inputs2_19.2,rows2_19_0,rows2_19_1⟩,
    ⟨meshOk29,⟨certified64⟩,inputs2_20.1,inputs2_20.2,rows2_20_0,rows2_20_1⟩,
    ⟨meshOk34,⟨certified64⟩,inputs2_21.1,inputs2_21.2,rows2_21_0,rows2_21_1⟩,
    ⟨meshOk37,⟨certified64⟩,inputs2_22.1,inputs2_22.2,rows2_22_0,rows2_22_1⟩,
    ⟨meshOk46,⟨certified64⟩,inputs2_23.1,inputs2_23.2,rows2_23_0,rows2_23_1⟩,
    ⟨meshOk56,⟨certified64⟩,inputs2_24.1,inputs2_24.2,rows2_24_0,rows2_24_1⟩,
    ⟨meshOk70,⟨certified128⟩,inputs2_25.1,inputs2_25.2,rows2_25_0,rows2_25_1⟩,
    ⟨meshOk76,⟨certified128⟩,inputs2_26.1,inputs2_26.2,rows2_26_0,rows2_26_1⟩,
    ⟨meshOk79,⟨certified128⟩,inputs2_27.1,inputs2_27.2,rows2_27_0,rows2_27_1⟩,
    ⟨meshOk84,⟨certified128⟩,inputs2_28.1,inputs2_28.2,rows2_28_0,rows2_28_1⟩,
    ⟨meshOk87,⟨certified128⟩,inputs2_29.1,inputs2_29.2,rows2_29_0,rows2_29_1⟩,
    ⟨meshOk98,⟨certified128⟩,inputs2_30.1,inputs2_30.2,rows2_30_0,rows2_30_1⟩,
    ⟨meshOk104,⟨certified128⟩,inputs2_31.1,inputs2_31.2,rows2_31_0,rows2_31_1⟩,
    ⟨meshOk103,⟨certified128⟩,inputs2_32.1,inputs2_32.2,rows2_32_0,rows2_32_1⟩,
    ⟨meshOk110,⟨certified128⟩,inputs2_33.1,inputs2_33.2,rows2_33_0,rows2_33_1⟩,
    ⟨meshOk120,⟨certified128⟩,inputs2_34.1,inputs2_34.2,rows2_34_0,rows2_34_1⟩,
    ⟨meshOk130,⟨certified256⟩,inputs2_35.1,inputs2_35.2,rows2_35_0,rows2_35_1⟩,
    ⟨meshOk142,⟨certified256⟩,inputs2_36.1,inputs2_36.2,rows2_36_0,rows2_36_1⟩,
    ⟨meshOk158,⟨certified256⟩,inputs2_37.1,inputs2_37.2,rows2_37_0,rows2_37_1⟩,
    ⟨meshOk185,⟨certified256⟩,inputs2_38.1,inputs2_38.2,rows2_38_0,rows2_38_1⟩,
    ⟨meshOk242,⟨certified256⟩,inputs2_39.1,inputs2_39.2,rows2_39_0,rows2_39_1⟩,
    ⟨meshOk343,⟨certified512⟩,inputs2_40.1,inputs2_40.2,rows2_40_0,rows2_40_1⟩,
    ⟨meshOk643,⟨certified1024⟩,inputs2_41.1,inputs2_41.2,rows2_41_0,rows2_41_1⟩,
    True.intro⟩

#print axioms covered2

end
end N18.Triple
