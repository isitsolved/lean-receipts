import N18.Triple.Constraints
import N18.Triple.Meshes
import N18.Triple.Rules
import N18.Triple.Checks9_1

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

theorem covered9 : Covers band9 := by
  apply covers_of complete9
  exact ⟨
    ⟨meshOk140,⟨certified128⟩,inputs9_1.1,inputs9_1.2,rows9_1_0,rows9_1_1⟩,
    ⟨meshOk72,⟨certified64⟩,inputs9_2.1,inputs9_2.2,rows9_2_0,rows9_2_1⟩,
    ⟨meshOk55,⟨certified64⟩,inputs9_3.1,inputs9_3.2,rows9_3_0,rows9_3_1⟩,
    ⟨meshOk54,⟨certified64⟩,inputs9_4.1,inputs9_4.2,rows9_4_0,rows9_4_1⟩,
    ⟨meshOk64,⟨certified64⟩,inputs9_5.1,inputs9_5.2,rows9_5_0,rows9_5_1⟩,
    ⟨meshOk68,⟨certified64⟩,inputs9_6.1,inputs9_6.2,rows9_6_0,rows9_6_1⟩,
    ⟨meshOk75,⟨certified64⟩,inputs9_7.1,inputs9_7.2,rows9_7_0,rows9_7_1⟩,
    ⟨meshOk79,⟨certified64⟩,inputs9_8.1,inputs9_8.2,rows9_8_0,rows9_8_1⟩,
    ⟨meshOk76,⟨certified64⟩,inputs9_9.1,inputs9_9.2,rows9_9_0,rows9_9_1⟩,
    ⟨meshOk69,⟨certified64⟩,inputs9_10.1,inputs9_10.2,rows9_10_0,rows9_10_1⟩,
    ⟨meshOk66,⟨certified64⟩,inputs9_11.1,inputs9_11.2,rows9_11_0,rows9_11_1⟩,
    ⟨meshOk66,⟨certified64⟩,inputs9_12.1,inputs9_12.2,rows9_12_0,rows9_12_1⟩,
    ⟨meshOk58,⟨certified64⟩,inputs9_13.1,inputs9_13.2,rows9_13_0,rows9_13_1⟩,
    ⟨meshOk56,⟨certified64⟩,inputs9_14.1,inputs9_14.2,rows9_14_0,rows9_14_1⟩,
    ⟨meshOk64,⟨certified64⟩,inputs9_15.1,inputs9_15.2,rows9_15_0,rows9_15_1⟩,
    ⟨meshOk67,⟨certified64⟩,inputs9_16.1,inputs9_16.2,rows9_16_0,rows9_16_1⟩,
    ⟨meshOk69,⟨certified64⟩,inputs9_17.1,inputs9_17.2,rows9_17_0,rows9_17_1⟩,
    ⟨meshOk78,⟨certified64⟩,inputs9_18.1,inputs9_18.2,rows9_18_0,rows9_18_1⟩,
    ⟨meshOk86,⟨certified64⟩,inputs9_19.1,inputs9_19.2,rows9_19_0,rows9_19_1⟩,
    ⟨meshOk86,⟨certified64⟩,inputs9_20.1,inputs9_20.2,rows9_20_0,rows9_20_1⟩,
    ⟨meshOk84,⟨certified64⟩,inputs9_21.1,inputs9_21.2,rows9_21_0,rows9_21_1⟩,
    ⟨meshOk80,⟨certified64⟩,inputs9_22.1,inputs9_22.2,rows9_22_0,rows9_22_1⟩,
    ⟨meshOk76,⟨certified64⟩,inputs9_23.1,inputs9_23.2,rows9_23_0,rows9_23_1⟩,
    ⟨meshOk69,⟨certified64⟩,inputs9_24.1,inputs9_24.2,rows9_24_0,rows9_24_1⟩,
    ⟨meshOk60,⟨certified64⟩,inputs9_25.1,inputs9_25.2,rows9_25_0,rows9_25_1⟩,
    ⟨meshOk50,⟨certified64⟩,inputs9_26.1,inputs9_26.2,rows9_26_0,rows9_26_1⟩,
    ⟨meshOk39,⟨certified64⟩,inputs9_27.1,inputs9_27.2,rows9_27_0,rows9_27_1⟩,
    ⟨meshOk31,⟨certified64⟩,inputs9_28.1,inputs9_28.2,rows9_28_0,rows9_28_1⟩,
    ⟨meshOk25,⟨certified64⟩,inputs9_29.1,inputs9_29.2,rows9_29_0,rows9_29_1⟩,
    ⟨meshOk22,⟨certified64⟩,inputs9_30.1,inputs9_30.2,rows9_30_0,rows9_30_1⟩,
    ⟨meshOk21,⟨certified64⟩,inputs9_31.1,inputs9_31.2,rows9_31_0,rows9_31_1⟩,
    ⟨meshOk21,⟨certified64⟩,inputs9_32.1,inputs9_32.2,rows9_32_0,rows9_32_1⟩,
    ⟨meshOk24,⟨certified64⟩,inputs9_33.1,inputs9_33.2,rows9_33_0,rows9_33_1⟩,
    ⟨meshOk26,⟨certified64⟩,inputs9_34.1,inputs9_34.2,rows9_34_0,rows9_34_1⟩,
    ⟨meshOk33,⟨certified64⟩,inputs9_35.1,inputs9_35.2,rows9_35_0,rows9_35_1⟩,
    ⟨meshOk42,⟨certified64⟩,inputs9_36.1,inputs9_36.2,rows9_36_0,rows9_36_1⟩,
    ⟨meshOk50,⟨certified64⟩,inputs9_37.1,inputs9_37.2,rows9_37_0,rows9_37_1⟩,
    ⟨meshOk62,⟨certified64⟩,inputs9_38.1,inputs9_38.2,rows9_38_0,rows9_38_1⟩,
    ⟨meshOk89,⟨certified64⟩,inputs9_39.1,inputs9_39.2,rows9_39_0,rows9_39_1⟩,
    ⟨meshOk120,⟨certified64⟩,inputs9_40.1,inputs9_40.2,rows9_40_0,rows9_40_1⟩,
    ⟨meshOk174,⟨certified128⟩,inputs9_41.1,inputs9_41.2,rows9_41_0,rows9_41_1⟩,
    ⟨meshOk326,⟨certified256⟩,inputs9_42.1,inputs9_42.2,rows9_42_0,rows9_42_1⟩,
    ⟨meshOk406,⟨certified256⟩,inputs9_43.1,inputs9_43.2,rows9_43_0,rows9_43_1⟩,
    True.intro⟩

#print axioms covered9

end
end N18.Triple
