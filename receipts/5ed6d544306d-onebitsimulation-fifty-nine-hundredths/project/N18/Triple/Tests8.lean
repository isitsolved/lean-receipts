import N18.Triple.Constraints
import N18.Triple.Meshes
import N18.Triple.Rules
import N18.Triple.Checks8_1
import N18.Triple.Checks8_2
import N18.Triple.Checks8_3
import N18.Triple.Checks8_4
import N18.Triple.Checks8_5
import N18.Triple.Checks8_6

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

theorem covered8 : Covers band8 := by
  apply covers_of complete8
  exact ⟨
    ⟨meshOk482,⟨certified512⟩,inputs8_1.1,inputs8_1.2,rows8_1_0,rows8_1_1⟩,
    ⟨meshOk459,⟨certified512⟩,inputs8_2.1,inputs8_2.2,rows8_2_0,rows8_2_1⟩,
    ⟨meshOk468,⟨certified512⟩,inputs8_3.1,inputs8_3.2,rows8_3_0,rows8_3_1⟩,
    ⟨meshOk347,⟨certified512⟩,inputs8_4.1,inputs8_4.2,rows8_4_0,rows8_4_1⟩,
    ⟨meshOk318,⟨certified512⟩,inputs8_5.1,inputs8_5.2,rows8_5_0,rows8_5_1⟩,
    ⟨meshOk291,⟨certified256⟩,inputs8_6.1,inputs8_6.2,rows8_6_0,rows8_6_1⟩,
    ⟨meshOk228,⟨certified256⟩,inputs8_7.1,inputs8_7.2,rows8_7_0,rows8_7_1⟩,
    ⟨meshOk155,⟨certified128⟩,inputs8_8.1,inputs8_8.2,rows8_8_0,rows8_8_1⟩,
    ⟨meshOk101,⟨certified128⟩,inputs8_9.1,inputs8_9.2,rows8_9_0,rows8_9_1⟩,
    ⟨meshOk62,⟨certified64⟩,inputs8_10.1,inputs8_10.2,rows8_10_0,rows8_10_1⟩,
    ⟨meshOk49,⟨certified64⟩,inputs8_11.1,inputs8_11.2,rows8_11_0,rows8_11_1⟩,
    ⟨meshOk57,⟨certified64⟩,inputs8_12.1,inputs8_12.2,rows8_12_0,rows8_12_1⟩,
    ⟨meshOk68,⟨certified64⟩,inputs8_13.1,inputs8_13.2,rows8_13_0,rows8_13_1⟩,
    ⟨meshOk76,⟨certified64⟩,inputs8_14.1,inputs8_14.2,rows8_14_0,rows8_14_1⟩,
    ⟨meshOk78,⟨certified64⟩,inputs8_15.1,inputs8_15.2,rows8_15_0,rows8_15_1⟩,
    ⟨meshOk75,⟨certified64⟩,inputs8_16.1,inputs8_16.2,rows8_16_0,rows8_16_1⟩,
    ⟨meshOk56,⟨certified64⟩,inputs8_17.1,inputs8_17.2,rows8_17_0,rows8_17_1⟩,
    ⟨meshOk44,⟨certified64⟩,inputs8_18.1,inputs8_18.2,rows8_18_0,rows8_18_1⟩,
    ⟨meshOk46,⟨certified64⟩,inputs8_19.1,inputs8_19.2,rows8_19_0,rows8_19_1⟩,
    ⟨meshOk45,⟨certified64⟩,inputs8_20.1,inputs8_20.2,rows8_20_0,rows8_20_1⟩,
    ⟨meshOk38,⟨certified64⟩,inputs8_21.1,inputs8_21.2,rows8_21_0,rows8_21_1⟩,
    ⟨meshOk34,⟨certified64⟩,inputs8_22.1,inputs8_22.2,rows8_22_0,rows8_22_1⟩,
    ⟨meshOk34,⟨certified64⟩,inputs8_23.1,inputs8_23.2,rows8_23_0,rows8_23_1⟩,
    ⟨meshOk34,⟨certified64⟩,inputs8_24.1,inputs8_24.2,rows8_24_0,rows8_24_1⟩,
    ⟨meshOk32,⟨certified64⟩,inputs8_25.1,inputs8_25.2,rows8_25_0,rows8_25_1⟩,
    ⟨meshOk29,⟨certified64⟩,inputs8_26.1,inputs8_26.2,rows8_26_0,rows8_26_1⟩,
    ⟨meshOk26,⟨certified64⟩,inputs8_27.1,inputs8_27.2,rows8_27_0,rows8_27_1⟩,
    ⟨meshOk23,⟨certified64⟩,inputs8_28.1,inputs8_28.2,rows8_28_0,rows8_28_1⟩,
    ⟨meshOk22,⟨certified64⟩,inputs8_29.1,inputs8_29.2,rows8_29_0,rows8_29_1⟩,
    ⟨meshOk22,⟨certified64⟩,inputs8_30.1,inputs8_30.2,rows8_30_0,rows8_30_1⟩,
    ⟨meshOk23,⟨certified64⟩,inputs8_31.1,inputs8_31.2,rows8_31_0,rows8_31_1⟩,
    ⟨meshOk24,⟨certified64⟩,inputs8_32.1,inputs8_32.2,rows8_32_0,rows8_32_1⟩,
    ⟨meshOk29,⟨certified64⟩,inputs8_33.1,inputs8_33.2,rows8_33_0,rows8_33_1⟩,
    ⟨meshOk33,⟨certified64⟩,inputs8_34.1,inputs8_34.2,rows8_34_0,rows8_34_1⟩,
    ⟨meshOk43,⟨certified64⟩,inputs8_35.1,inputs8_35.2,rows8_35_0,rows8_35_1⟩,
    ⟨meshOk61,⟨certified64⟩,inputs8_36.1,inputs8_36.2,rows8_36_0,rows8_36_1⟩,
    ⟨meshOk92,⟨certified128⟩,inputs8_37.1,inputs8_37.2,rows8_37_0,rows8_37_1⟩,
    ⟨meshOk242,⟨certified256⟩,inputs8_38.1,inputs8_38.2,rows8_38_0,rows8_38_1⟩,
    True.intro⟩

#print axioms covered8

end
end N18.Triple
