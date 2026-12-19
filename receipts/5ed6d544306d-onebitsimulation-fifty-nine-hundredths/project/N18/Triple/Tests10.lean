import N18.Triple.Constraints
import N18.Triple.Meshes
import N18.Triple.Rules
import N18.Triple.Checks10_1

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

theorem covered10 : Covers band10 := by
  apply covers_of complete10
  exact ⟨
    ⟨meshOk136,⟨certified128⟩,inputs10_1.1,inputs10_1.2,rows10_1_0,rows10_1_1⟩,
    ⟨meshOk69,⟨certified64⟩,inputs10_2.1,inputs10_2.2,rows10_2_0,rows10_2_1⟩,
    ⟨meshOk53,⟨certified64⟩,inputs10_3.1,inputs10_3.2,rows10_3_0,rows10_3_1⟩,
    ⟨meshOk52,⟨certified64⟩,inputs10_4.1,inputs10_4.2,rows10_4_0,rows10_4_1⟩,
    ⟨meshOk62,⟨certified64⟩,inputs10_5.1,inputs10_5.2,rows10_5_0,rows10_5_1⟩,
    ⟨meshOk68,⟨certified64⟩,inputs10_6.1,inputs10_6.2,rows10_6_0,rows10_6_1⟩,
    ⟨meshOk69,⟨certified64⟩,inputs10_7.1,inputs10_7.2,rows10_7_0,rows10_7_1⟩,
    ⟨meshOk65,⟨certified64⟩,inputs10_8.1,inputs10_8.2,rows10_8_0,rows10_8_1⟩,
    ⟨meshOk60,⟨certified64⟩,inputs10_9.1,inputs10_9.2,rows10_9_0,rows10_9_1⟩,
    ⟨meshOk60,⟨certified64⟩,inputs10_10.1,inputs10_10.2,rows10_10_0,rows10_10_1⟩,
    ⟨meshOk52,⟨certified64⟩,inputs10_11.1,inputs10_11.2,rows10_11_0,rows10_11_1⟩,
    ⟨meshOk53,⟨certified64⟩,inputs10_12.1,inputs10_12.2,rows10_12_0,rows10_12_1⟩,
    ⟨meshOk59,⟨certified64⟩,inputs10_13.1,inputs10_13.2,rows10_13_0,rows10_13_1⟩,
    ⟨meshOk60,⟨certified64⟩,inputs10_14.1,inputs10_14.2,rows10_14_0,rows10_14_1⟩,
    ⟨meshOk65,⟨certified64⟩,inputs10_15.1,inputs10_15.2,rows10_15_0,rows10_15_1⟩,
    ⟨meshOk74,⟨certified64⟩,inputs10_16.1,inputs10_16.2,rows10_16_0,rows10_16_1⟩,
    ⟨meshOk79,⟨certified64⟩,inputs10_17.1,inputs10_17.2,rows10_17_0,rows10_17_1⟩,
    ⟨meshOk79,⟨certified64⟩,inputs10_18.1,inputs10_18.2,rows10_18_0,rows10_18_1⟩,
    ⟨meshOk77,⟨certified64⟩,inputs10_19.1,inputs10_19.2,rows10_19_0,rows10_19_1⟩,
    ⟨meshOk74,⟨certified64⟩,inputs10_20.1,inputs10_20.2,rows10_20_0,rows10_20_1⟩,
    ⟨meshOk69,⟨certified64⟩,inputs10_21.1,inputs10_21.2,rows10_21_0,rows10_21_1⟩,
    ⟨meshOk60,⟨certified64⟩,inputs10_22.1,inputs10_22.2,rows10_22_0,rows10_22_1⟩,
    ⟨meshOk51,⟨certified64⟩,inputs10_23.1,inputs10_23.2,rows10_23_0,rows10_23_1⟩,
    ⟨meshOk41,⟨certified64⟩,inputs10_24.1,inputs10_24.2,rows10_24_0,rows10_24_1⟩,
    ⟨meshOk32,⟨certified64⟩,inputs10_25.1,inputs10_25.2,rows10_25_0,rows10_25_1⟩,
    ⟨meshOk26,⟨certified64⟩,inputs10_26.1,inputs10_26.2,rows10_26_0,rows10_26_1⟩,
    ⟨meshOk22,⟨certified64⟩,inputs10_27.1,inputs10_27.2,rows10_27_0,rows10_27_1⟩,
    ⟨meshOk21,⟨certified64⟩,inputs10_28.1,inputs10_28.2,rows10_28_0,rows10_28_1⟩,
    ⟨meshOk21,⟨certified64⟩,inputs10_29.1,inputs10_29.2,rows10_29_0,rows10_29_1⟩,
    ⟨meshOk24,⟨certified64⟩,inputs10_30.1,inputs10_30.2,rows10_30_0,rows10_30_1⟩,
    ⟨meshOk26,⟨certified64⟩,inputs10_31.1,inputs10_31.2,rows10_31_0,rows10_31_1⟩,
    ⟨meshOk33,⟨certified64⟩,inputs10_32.1,inputs10_32.2,rows10_32_0,rows10_32_1⟩,
    ⟨meshOk41,⟨certified64⟩,inputs10_33.1,inputs10_33.2,rows10_33_0,rows10_33_1⟩,
    ⟨meshOk50,⟨certified64⟩,inputs10_34.1,inputs10_34.2,rows10_34_0,rows10_34_1⟩,
    ⟨meshOk62,⟨certified64⟩,inputs10_35.1,inputs10_35.2,rows10_35_0,rows10_35_1⟩,
    ⟨meshOk89,⟨certified64⟩,inputs10_36.1,inputs10_36.2,rows10_36_0,rows10_36_1⟩,
    ⟨meshOk120,⟨certified64⟩,inputs10_37.1,inputs10_37.2,rows10_37_0,rows10_37_1⟩,
    ⟨meshOk205,⟨certified128⟩,inputs10_38.1,inputs10_38.2,rows10_38_0,rows10_38_1⟩,
    ⟨meshOk404,⟨certified256⟩,inputs10_39.1,inputs10_39.2,rows10_39_0,rows10_39_1⟩,
    True.intro⟩

#print axioms covered10

end
end N18.Triple
