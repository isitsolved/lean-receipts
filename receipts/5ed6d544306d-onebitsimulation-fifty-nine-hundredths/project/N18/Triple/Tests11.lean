import N18.Triple.Constraints
import N18.Triple.Meshes
import N18.Triple.Rules
import N18.Triple.Checks11_1
import N18.Triple.Checks11_2

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

theorem covered11 : Covers band11 := by
  apply covers_of complete11
  exact ⟨
    ⟨meshOk115,⟨certified64⟩,inputs11_1.1,inputs11_1.2,rows11_1_0,rows11_1_1⟩,
    ⟨meshOk64,⟨certified64⟩,inputs11_2.1,inputs11_2.2,rows11_2_0,rows11_2_1⟩,
    ⟨meshOk52,⟨certified64⟩,inputs11_3.1,inputs11_3.2,rows11_3_0,rows11_3_1⟩,
    ⟨meshOk46,⟨certified64⟩,inputs11_4.1,inputs11_4.2,rows11_4_0,rows11_4_1⟩,
    ⟨meshOk48,⟨certified64⟩,inputs11_5.1,inputs11_5.2,rows11_5_0,rows11_5_1⟩,
    ⟨meshOk63,⟨certified64⟩,inputs11_6.1,inputs11_6.2,rows11_6_0,rows11_6_1⟩,
    ⟨meshOk90,⟨certified64⟩,inputs11_7.1,inputs11_7.2,rows11_7_0,rows11_7_1⟩,
    ⟨meshOk93,⟨certified64⟩,inputs11_8.1,inputs11_8.2,rows11_8_0,rows11_8_1⟩,
    ⟨meshOk81,⟨certified64⟩,inputs11_9.1,inputs11_9.2,rows11_9_0,rows11_9_1⟩,
    ⟨meshOk79,⟨certified64⟩,inputs11_10.1,inputs11_10.2,rows11_10_0,rows11_10_1⟩,
    ⟨meshOk62,⟨certified64⟩,inputs11_11.1,inputs11_11.2,rows11_11_0,rows11_11_1⟩,
    ⟨meshOk58,⟨certified64⟩,inputs11_12.1,inputs11_12.2,rows11_12_0,rows11_12_1⟩,
    ⟨meshOk63,⟨certified64⟩,inputs11_13.1,inputs11_13.2,rows11_13_0,rows11_13_1⟩,
    ⟨meshOk75,⟨certified64⟩,inputs11_14.1,inputs11_14.2,rows11_14_0,rows11_14_1⟩,
    ⟨meshOk87,⟨certified64⟩,inputs11_15.1,inputs11_15.2,rows11_15_0,rows11_15_1⟩,
    ⟨meshOk92,⟨certified64⟩,inputs11_16.1,inputs11_16.2,rows11_16_0,rows11_16_1⟩,
    ⟨meshOk106,⟨certified64⟩,inputs11_17.1,inputs11_17.2,rows11_17_0,rows11_17_1⟩,
    ⟨meshOk122,⟨certified64⟩,inputs11_18.1,inputs11_18.2,rows11_18_0,rows11_18_1⟩,
    ⟨meshOk137,⟨certified64⟩,inputs11_19.1,inputs11_19.2,rows11_19_0,rows11_19_1⟩,
    ⟨meshOk151,⟨certified64⟩,inputs11_20.1,inputs11_20.2,rows11_20_0,rows11_20_1⟩,
    ⟨meshOk152,⟨certified64⟩,inputs11_21.1,inputs11_21.2,rows11_21_0,rows11_21_1⟩,
    ⟨meshOk142,⟨certified64⟩,inputs11_22.1,inputs11_22.2,rows11_22_0,rows11_22_1⟩,
    ⟨meshOk135,⟨certified64⟩,inputs11_23.1,inputs11_23.2,rows11_23_0,rows11_23_1⟩,
    ⟨meshOk154,⟨certified64⟩,inputs11_24.1,inputs11_24.2,rows11_24_0,rows11_24_1⟩,
    ⟨meshOk168,⟨certified128⟩,inputs11_25.1,inputs11_25.2,rows11_25_0,rows11_25_1⟩,
    ⟨meshOk163,⟨certified64⟩,inputs11_26.1,inputs11_26.2,rows11_26_0,rows11_26_1⟩,
    ⟨meshOk141,⟨certified64⟩,inputs11_27.1,inputs11_27.2,rows11_27_0,rows11_27_1⟩,
    ⟨meshOk114,⟨certified64⟩,inputs11_28.1,inputs11_28.2,rows11_28_0,rows11_28_1⟩,
    ⟨meshOk87,⟨certified64⟩,inputs11_29.1,inputs11_29.2,rows11_29_0,rows11_29_1⟩,
    ⟨meshOk67,⟨certified64⟩,inputs11_30.1,inputs11_30.2,rows11_30_0,rows11_30_1⟩,
    ⟨meshOk63,⟨certified64⟩,inputs11_31.1,inputs11_31.2,rows11_31_0,rows11_31_1⟩,
    ⟨meshOk52,⟨certified64⟩,inputs11_32.1,inputs11_32.2,rows11_32_0,rows11_32_1⟩,
    ⟨meshOk41,⟨certified64⟩,inputs11_33.1,inputs11_33.2,rows11_33_0,rows11_33_1⟩,
    ⟨meshOk32,⟨certified64⟩,inputs11_34.1,inputs11_34.2,rows11_34_0,rows11_34_1⟩,
    ⟨meshOk24,⟨certified64⟩,inputs11_35.1,inputs11_35.2,rows11_35_0,rows11_35_1⟩,
    ⟨meshOk21,⟨certified64⟩,inputs11_36.1,inputs11_36.2,rows11_36_0,rows11_36_1⟩,
    ⟨meshOk21,⟨certified64⟩,inputs11_37.1,inputs11_37.2,rows11_37_0,rows11_37_1⟩,
    ⟨meshOk25,⟨certified64⟩,inputs11_38.1,inputs11_38.2,rows11_38_0,rows11_38_1⟩,
    ⟨meshOk28,⟨certified64⟩,inputs11_39.1,inputs11_39.2,rows11_39_0,rows11_39_1⟩,
    ⟨meshOk35,⟨certified64⟩,inputs11_40.1,inputs11_40.2,rows11_40_0,rows11_40_1⟩,
    ⟨meshOk48,⟨certified64⟩,inputs11_41.1,inputs11_41.2,rows11_41_0,rows11_41_1⟩,
    ⟨meshOk57,⟨certified64⟩,inputs11_42.1,inputs11_42.2,rows11_42_0,rows11_42_1⟩,
    ⟨meshOk70,⟨certified64⟩,inputs11_43.1,inputs11_43.2,rows11_43_0,rows11_43_1⟩,
    ⟨meshOk97,⟨certified64⟩,inputs11_44.1,inputs11_44.2,rows11_44_0,rows11_44_1⟩,
    ⟨meshOk135,⟨certified64⟩,inputs11_45.1,inputs11_45.2,rows11_45_0,rows11_45_1⟩,
    ⟨meshOk179,⟨certified128⟩,inputs11_46.1,inputs11_46.2,rows11_46_0,rows11_46_1⟩,
    ⟨meshOk288,⟨certified128⟩,inputs11_47.1,inputs11_47.2,rows11_47_0,rows11_47_1⟩,
    ⟨meshOk461,⟨certified256⟩,inputs11_48.1,inputs11_48.2,rows11_48_0,rows11_48_1⟩,
    ⟨meshOk555,⟨certified256⟩,inputs11_49.1,inputs11_49.2,rows11_49_0,rows11_49_1⟩,
    True.intro⟩

#print axioms covered11

end
end N18.Triple
