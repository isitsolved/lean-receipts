import N18.Triple.Constraints
import N18.Triple.Meshes
import N18.Triple.Rules
import N18.Triple.Checks5_1
import N18.Triple.Checks5_2
import N18.Triple.Checks5_3
import N18.Triple.Checks5_4
import N18.Triple.Checks5_5
import N18.Triple.Checks5_6
import N18.Triple.Checks5_7
import N18.Triple.Checks5_8
import N18.Triple.Checks5_9
import N18.Triple.Checks5_10
import N18.Triple.Checks5_11
import N18.Triple.Checks5_12

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

theorem covered5 : Covers band5 := by
  apply covers_of complete5
  exact ⟨
    ⟨meshOk593,⟨certified512⟩,inputs5_1.1,inputs5_1.2,rows5_1_0,rows5_1_1⟩,
    ⟨meshOk567,⟨certified512⟩,inputs5_2.1,inputs5_2.2,rows5_2_0,rows5_2_1⟩,
    ⟨meshOk687,⟨certified1024⟩,inputs5_3.1,inputs5_3.2,rows5_3_0,rows5_3_1⟩,
    ⟨meshOk673,⟨certified1024⟩,inputs5_4.1,inputs5_4.2,rows5_4_0,rows5_4_1⟩,
    ⟨meshOk471,⟨certified512⟩,inputs5_5.1,inputs5_5.2,rows5_5_0,rows5_5_1⟩,
    ⟨meshOk455,⟨certified512⟩,inputs5_6.1,inputs5_6.2,rows5_6_0,rows5_6_1⟩,
    ⟨meshOk411,⟨certified512⟩,inputs5_7.1,inputs5_7.2,rows5_7_0,rows5_7_1⟩,
    ⟨meshOk320,⟨certified512⟩,inputs5_8.1,inputs5_8.2,rows5_8_0,rows5_8_1⟩,
    ⟨meshOk220,⟨certified256⟩,inputs5_9.1,inputs5_9.2,rows5_9_0,rows5_9_1⟩,
    ⟨meshOk143,⟨certified128⟩,inputs5_10.1,inputs5_10.2,rows5_10_0,rows5_10_1⟩,
    ⟨meshOk87,⟨certified128⟩,inputs5_11.1,inputs5_11.2,rows5_11_0,rows5_11_1⟩,
    ⟨meshOk58,⟨certified64⟩,inputs5_12.1,inputs5_12.2,rows5_12_0,rows5_12_1⟩,
    ⟨meshOk54,⟨certified64⟩,inputs5_13.1,inputs5_13.2,rows5_13_0,rows5_13_1⟩,
    ⟨meshOk67,⟨certified64⟩,inputs5_14.1,inputs5_14.2,rows5_14_0,rows5_14_1⟩,
    ⟨meshOk84,⟨certified128⟩,inputs5_15.1,inputs5_15.2,rows5_15_0,rows5_15_1⟩,
    ⟨meshOk103,⟨certified128⟩,inputs5_16.1,inputs5_16.2,rows5_16_0,rows5_16_1⟩,
    ⟨meshOk123,⟨certified128⟩,inputs5_17.1,inputs5_17.2,rows5_17_0,rows5_17_1⟩,
    ⟨meshOk137,⟨certified128⟩,inputs5_18.1,inputs5_18.2,rows5_18_0,rows5_18_1⟩,
    ⟨meshOk138,⟨certified128⟩,inputs5_19.1,inputs5_19.2,rows5_19_0,rows5_19_1⟩,
    ⟨meshOk130,⟨certified128⟩,inputs5_20.1,inputs5_20.2,rows5_20_0,rows5_20_1⟩,
    ⟨meshOk96,⟨certified128⟩,inputs5_21.1,inputs5_21.2,rows5_21_0,rows5_21_1⟩,
    ⟨meshOk63,⟨certified64⟩,inputs5_22.1,inputs5_22.2,rows5_22_0,rows5_22_1⟩,
    ⟨meshOk51,⟨certified64⟩,inputs5_23.1,inputs5_23.2,rows5_23_0,rows5_23_1⟩,
    ⟨meshOk54,⟨certified64⟩,inputs5_24.1,inputs5_24.2,rows5_24_0,rows5_24_1⟩,
    ⟨meshOk53,⟨certified64⟩,inputs5_25.1,inputs5_25.2,rows5_25_0,rows5_25_1⟩,
    ⟨meshOk45,⟨certified64⟩,inputs5_26.1,inputs5_26.2,rows5_26_0,rows5_26_1⟩,
    ⟨meshOk40,⟨certified64⟩,inputs5_27.1,inputs5_27.2,rows5_27_0,rows5_27_1⟩,
    ⟨meshOk38,⟨certified64⟩,inputs5_28.1,inputs5_28.2,rows5_28_0,rows5_28_1⟩,
    ⟨meshOk40,⟨certified64⟩,inputs5_29.1,inputs5_29.2,rows5_29_0,rows5_29_1⟩,
    ⟨meshOk38,⟨certified64⟩,inputs5_30.1,inputs5_30.2,rows5_30_0,rows5_30_1⟩,
    ⟨meshOk34,⟨certified64⟩,inputs5_31.1,inputs5_31.2,rows5_31_0,rows5_31_1⟩,
    ⟨meshOk30,⟨certified64⟩,inputs5_32.1,inputs5_32.2,rows5_32_0,rows5_32_1⟩,
    ⟨meshOk26,⟨certified64⟩,inputs5_33.1,inputs5_33.2,rows5_33_0,rows5_33_1⟩,
    ⟨meshOk23,⟨certified64⟩,inputs5_34.1,inputs5_34.2,rows5_34_0,rows5_34_1⟩,
    ⟨meshOk22,⟨certified64⟩,inputs5_35.1,inputs5_35.2,rows5_35_0,rows5_35_1⟩,
    ⟨meshOk22,⟨certified64⟩,inputs5_36.1,inputs5_36.2,rows5_36_0,rows5_36_1⟩,
    ⟨meshOk24,⟨certified64⟩,inputs5_37.1,inputs5_37.2,rows5_37_0,rows5_37_1⟩,
    ⟨meshOk24,⟨certified64⟩,inputs5_38.1,inputs5_38.2,rows5_38_0,rows5_38_1⟩,
    ⟨meshOk29,⟨certified64⟩,inputs5_39.1,inputs5_39.2,rows5_39_0,rows5_39_1⟩,
    ⟨meshOk33,⟨certified64⟩,inputs5_40.1,inputs5_40.2,rows5_40_0,rows5_40_1⟩,
    ⟨meshOk44,⟨certified64⟩,inputs5_41.1,inputs5_41.2,rows5_41_0,rows5_41_1⟩,
    ⟨meshOk61,⟨certified64⟩,inputs5_42.1,inputs5_42.2,rows5_42_0,rows5_42_1⟩,
    ⟨meshOk91,⟨certified128⟩,inputs5_43.1,inputs5_43.2,rows5_43_0,rows5_43_1⟩,
    ⟨meshOk178,⟨certified256⟩,inputs5_44.1,inputs5_44.2,rows5_44_0,rows5_44_1⟩,
    ⟨meshOk244,⟨certified256⟩,inputs5_45.1,inputs5_45.2,rows5_45_0,rows5_45_1⟩,
    True.intro⟩

#print axioms covered5

end
end N18.Triple
