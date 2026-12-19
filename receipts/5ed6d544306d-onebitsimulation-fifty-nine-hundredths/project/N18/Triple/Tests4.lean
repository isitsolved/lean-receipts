import N18.Triple.Constraints
import N18.Triple.Meshes
import N18.Triple.Rules
import N18.Triple.Checks4_1
import N18.Triple.Checks4_2
import N18.Triple.Checks4_3
import N18.Triple.Checks4_4
import N18.Triple.Checks4_5
import N18.Triple.Checks4_6
import N18.Triple.Checks4_7
import N18.Triple.Checks4_8

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

theorem covered4 : Covers band4 := by
  apply covers_of complete4
  exact ⟨
    ⟨meshOk629,⟨certified1024⟩,inputs4_1.1,inputs4_1.2,rows4_1_0,rows4_1_1⟩,
    ⟨meshOk426,⟨certified512⟩,inputs4_2.1,inputs4_2.2,rows4_2_0,rows4_2_1⟩,
    ⟨meshOk459,⟨certified512⟩,inputs4_3.1,inputs4_3.2,rows4_3_0,rows4_3_1⟩,
    ⟨meshOk351,⟨certified512⟩,inputs4_4.1,inputs4_4.2,rows4_4_0,rows4_4_1⟩,
    ⟨meshOk247,⟨certified256⟩,inputs4_5.1,inputs4_5.2,rows4_5_0,rows4_5_1⟩,
    ⟨meshOk151,⟨certified256⟩,inputs4_6.1,inputs4_6.2,rows4_6_0,rows4_6_1⟩,
    ⟨meshOk82,⟨certified128⟩,inputs4_7.1,inputs4_7.2,rows4_7_0,rows4_7_1⟩,
    ⟨meshOk46,⟨certified64⟩,inputs4_8.1,inputs4_8.2,rows4_8_0,rows4_8_1⟩,
    ⟨meshOk32,⟨certified64⟩,inputs4_9.1,inputs4_9.2,rows4_9_0,rows4_9_1⟩,
    ⟨meshOk21,⟨certified64⟩,inputs4_10.1,inputs4_10.2,rows4_10_0,rows4_10_1⟩,
    ⟨meshOk19,⟨certified64⟩,inputs4_11.1,inputs4_11.2,rows4_11_0,rows4_11_1⟩,
    ⟨meshOk17,⟨certified64⟩,inputs4_12.1,inputs4_12.2,rows4_12_0,rows4_12_1⟩,
    ⟨meshOk17,⟨certified64⟩,inputs4_13.1,inputs4_13.2,rows4_13_0,rows4_13_1⟩,
    ⟨meshOk19,⟨certified64⟩,inputs4_14.1,inputs4_14.2,rows4_14_0,rows4_14_1⟩,
    ⟨meshOk21,⟨certified64⟩,inputs4_15.1,inputs4_15.2,rows4_15_0,rows4_15_1⟩,
    ⟨meshOk23,⟨certified64⟩,inputs4_16.1,inputs4_16.2,rows4_16_0,rows4_16_1⟩,
    ⟨meshOk24,⟨certified64⟩,inputs4_17.1,inputs4_17.2,rows4_17_0,rows4_17_1⟩,
    ⟨meshOk24,⟨certified64⟩,inputs4_18.1,inputs4_18.2,rows4_18_0,rows4_18_1⟩,
    ⟨meshOk27,⟨certified64⟩,inputs4_19.1,inputs4_19.2,rows4_19_0,rows4_19_1⟩,
    ⟨meshOk29,⟨certified64⟩,inputs4_20.1,inputs4_20.2,rows4_20_0,rows4_20_1⟩,
    ⟨meshOk34,⟨certified64⟩,inputs4_21.1,inputs4_21.2,rows4_21_0,rows4_21_1⟩,
    ⟨meshOk40,⟨certified64⟩,inputs4_22.1,inputs4_22.2,rows4_22_0,rows4_22_1⟩,
    ⟨meshOk44,⟨certified64⟩,inputs4_23.1,inputs4_23.2,rows4_23_0,rows4_23_1⟩,
    ⟨meshOk49,⟨certified64⟩,inputs4_24.1,inputs4_24.2,rows4_24_0,rows4_24_1⟩,
    ⟨meshOk57,⟨certified64⟩,inputs4_25.1,inputs4_25.2,rows4_25_0,rows4_25_1⟩,
    ⟨meshOk58,⟨certified64⟩,inputs4_26.1,inputs4_26.2,rows4_26_0,rows4_26_1⟩,
    ⟨meshOk63,⟨certified64⟩,inputs4_27.1,inputs4_27.2,rows4_27_0,rows4_27_1⟩,
    ⟨meshOk72,⟨certified128⟩,inputs4_28.1,inputs4_28.2,rows4_28_0,rows4_28_1⟩,
    ⟨meshOk86,⟨certified128⟩,inputs4_29.1,inputs4_29.2,rows4_29_0,rows4_29_1⟩,
    ⟨meshOk120,⟨certified128⟩,inputs4_30.1,inputs4_30.2,rows4_30_0,rows4_30_1⟩,
    ⟨meshOk183,⟨certified256⟩,inputs4_31.1,inputs4_31.2,rows4_31_0,rows4_31_1⟩,
    ⟨meshOk450,⟨certified512⟩,inputs4_32.1,inputs4_32.2,rows4_32_0,rows4_32_1⟩,
    True.intro⟩

#print axioms covered4

end
end N18.Triple
