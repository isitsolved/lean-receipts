import N18.Triple.Constraints
import N18.Triple.Meshes
import N18.Triple.Rules
import N18.Triple.Checks12_1

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

theorem covered12 : Covers band12 := by
  apply covers_of complete12
  exact ⟨
    ⟨meshOk112,⟨certified64⟩,inputs12_1.1,inputs12_1.2,rows12_1_0,rows12_1_1⟩,
    ⟨meshOk62,⟨certified64⟩,inputs12_2.1,inputs12_2.2,rows12_2_0,rows12_2_1⟩,
    ⟨meshOk50,⟨certified64⟩,inputs12_3.1,inputs12_3.2,rows12_3_0,rows12_3_1⟩,
    ⟨meshOk45,⟨certified64⟩,inputs12_4.1,inputs12_4.2,rows12_4_0,rows12_4_1⟩,
    ⟨meshOk46,⟨certified64⟩,inputs12_5.1,inputs12_5.2,rows12_5_0,rows12_5_1⟩,
    ⟨meshOk59,⟨certified64⟩,inputs12_6.1,inputs12_6.2,rows12_6_0,rows12_6_1⟩,
    ⟨meshOk78,⟨certified64⟩,inputs12_7.1,inputs12_7.2,rows12_7_0,rows12_7_1⟩,
    ⟨meshOk72,⟨certified64⟩,inputs12_8.1,inputs12_8.2,rows12_8_0,rows12_8_1⟩,
    ⟨meshOk65,⟨certified64⟩,inputs12_9.1,inputs12_9.2,rows12_9_0,rows12_9_1⟩,
    ⟨meshOk53,⟨certified64⟩,inputs12_10.1,inputs12_10.2,rows12_10_0,rows12_10_1⟩,
    ⟨meshOk55,⟨certified64⟩,inputs12_11.1,inputs12_11.2,rows12_11_0,rows12_11_1⟩,
    ⟨meshOk60,⟨certified64⟩,inputs12_12.1,inputs12_12.2,rows12_12_0,rows12_12_1⟩,
    ⟨meshOk77,⟨certified64⟩,inputs12_13.1,inputs12_13.2,rows12_13_0,rows12_13_1⟩,
    ⟨meshOk83,⟨certified64⟩,inputs12_14.1,inputs12_14.2,rows12_14_0,rows12_14_1⟩,
    ⟨meshOk96,⟨certified64⟩,inputs12_15.1,inputs12_15.2,rows12_15_0,rows12_15_1⟩,
    ⟨meshOk109,⟨certified64⟩,inputs12_16.1,inputs12_16.2,rows12_16_0,rows12_16_1⟩,
    ⟨meshOk125,⟨certified64⟩,inputs12_17.1,inputs12_17.2,rows12_17_0,rows12_17_1⟩,
    ⟨meshOk134,⟨certified64⟩,inputs12_18.1,inputs12_18.2,rows12_18_0,rows12_18_1⟩,
    ⟨meshOk130,⟨certified64⟩,inputs12_19.1,inputs12_19.2,rows12_19_0,rows12_19_1⟩,
    ⟨meshOk136,⟨certified64⟩,inputs12_20.1,inputs12_20.2,rows12_20_0,rows12_20_1⟩,
    ⟨meshOk162,⟨certified64⟩,inputs12_21.1,inputs12_21.2,rows12_21_0,rows12_21_1⟩,
    ⟨meshOk184,⟨certified128⟩,inputs12_22.1,inputs12_22.2,rows12_22_0,rows12_22_1⟩,
    ⟨meshOk192,⟨certified128⟩,inputs12_23.1,inputs12_23.2,rows12_23_0,rows12_23_1⟩,
    ⟨meshOk180,⟨certified128⟩,inputs12_24.1,inputs12_24.2,rows12_24_0,rows12_24_1⟩,
    ⟨meshOk151,⟨certified64⟩,inputs12_25.1,inputs12_25.2,rows12_25_0,rows12_25_1⟩,
    ⟨meshOk113,⟨certified64⟩,inputs12_26.1,inputs12_26.2,rows12_26_0,rows12_26_1⟩,
    ⟨meshOk85,⟨certified64⟩,inputs12_27.1,inputs12_27.2,rows12_27_0,rows12_27_1⟩,
    ⟨meshOk71,⟨certified64⟩,inputs12_28.1,inputs12_28.2,rows12_28_0,rows12_28_1⟩,
    ⟨meshOk66,⟨certified64⟩,inputs12_29.1,inputs12_29.2,rows12_29_0,rows12_29_1⟩,
    ⟨meshOk51,⟨certified64⟩,inputs12_30.1,inputs12_30.2,rows12_30_0,rows12_30_1⟩,
    ⟨meshOk39,⟨certified64⟩,inputs12_31.1,inputs12_31.2,rows12_31_0,rows12_31_1⟩,
    ⟨meshOk31,⟨certified64⟩,inputs12_32.1,inputs12_32.2,rows12_32_0,rows12_32_1⟩,
    ⟨meshOk23,⟨certified64⟩,inputs12_33.1,inputs12_33.2,rows12_33_0,rows12_33_1⟩,
    ⟨meshOk20,⟨certified64⟩,inputs12_34.1,inputs12_34.2,rows12_34_0,rows12_34_1⟩,
    ⟨meshOk21,⟨certified64⟩,inputs12_35.1,inputs12_35.2,rows12_35_0,rows12_35_1⟩,
    ⟨meshOk25,⟨certified64⟩,inputs12_36.1,inputs12_36.2,rows12_36_0,rows12_36_1⟩,
    ⟨meshOk28,⟨certified64⟩,inputs12_37.1,inputs12_37.2,rows12_37_0,rows12_37_1⟩,
    ⟨meshOk35,⟨certified64⟩,inputs12_38.1,inputs12_38.2,rows12_38_0,rows12_38_1⟩,
    ⟨meshOk48,⟨certified64⟩,inputs12_39.1,inputs12_39.2,rows12_39_0,rows12_39_1⟩,
    ⟨meshOk57,⟨certified64⟩,inputs12_40.1,inputs12_40.2,rows12_40_0,rows12_40_1⟩,
    ⟨meshOk70,⟨certified64⟩,inputs12_41.1,inputs12_41.2,rows12_41_0,rows12_41_1⟩,
    ⟨meshOk97,⟨certified64⟩,inputs12_42.1,inputs12_42.2,rows12_42_0,rows12_42_1⟩,
    ⟨meshOk135,⟨certified64⟩,inputs12_43.1,inputs12_43.2,rows12_43_0,rows12_43_1⟩,
    ⟨meshOk180,⟨certified128⟩,inputs12_44.1,inputs12_44.2,rows12_44_0,rows12_44_1⟩,
    ⟨meshOk294,⟨certified128⟩,inputs12_45.1,inputs12_45.2,rows12_45_0,rows12_45_1⟩,
    ⟨meshOk554,⟨certified256⟩,inputs12_46.1,inputs12_46.2,rows12_46_0,rows12_46_1⟩,
    True.intro⟩

#print axioms covered12

end
end N18.Triple
