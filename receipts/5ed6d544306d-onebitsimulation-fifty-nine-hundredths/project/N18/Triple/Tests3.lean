import N18.Triple.Constraints
import N18.Triple.Meshes
import N18.Triple.Rules
import N18.Triple.Checks3_1
import N18.Triple.Checks3_2
import N18.Triple.Checks3_3
import N18.Triple.Checks3_4
import N18.Triple.Checks3_5
import N18.Triple.Checks3_6
import N18.Triple.Checks3_7
import N18.Triple.Checks3_8
import N18.Triple.Checks3_9
import N18.Triple.Checks3_10

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

theorem covered3 : Covers band3 := by
  apply covers_of complete3
  exact ⟨
    ⟨meshOk677,⟨certified1024⟩,inputs3_1.1,inputs3_1.2,rows3_1_0,rows3_1_1⟩,
    ⟨meshOk485,⟨certified512⟩,inputs3_2.1,inputs3_2.2,rows3_2_0,rows3_2_1⟩,
    ⟨meshOk540,⟨certified1024⟩,inputs3_3.1,inputs3_3.2,rows3_3_0,rows3_3_1⟩,
    ⟨meshOk449,⟨certified512⟩,inputs3_4.1,inputs3_4.2,rows3_4_0,rows3_4_1⟩,
    ⟨meshOk305,⟨certified512⟩,inputs3_5.1,inputs3_5.2,rows3_5_0,rows3_5_1⟩,
    ⟨meshOk218,⟨certified256⟩,inputs3_6.1,inputs3_6.2,rows3_6_0,rows3_6_1⟩,
    ⟨meshOk121,⟨certified128⟩,inputs3_7.1,inputs3_7.2,rows3_7_0,rows3_7_1⟩,
    ⟨meshOk66,⟨certified128⟩,inputs3_8.1,inputs3_8.2,rows3_8_0,rows3_8_1⟩,
    ⟨meshOk41,⟨certified64⟩,inputs3_9.1,inputs3_9.2,rows3_9_0,rows3_9_1⟩,
    ⟨meshOk32,⟨certified64⟩,inputs3_10.1,inputs3_10.2,rows3_10_0,rows3_10_1⟩,
    ⟨meshOk21,⟨certified64⟩,inputs3_11.1,inputs3_11.2,rows3_11_0,rows3_11_1⟩,
    ⟨meshOk20,⟨certified64⟩,inputs3_12.1,inputs3_12.2,rows3_12_0,rows3_12_1⟩,
    ⟨meshOk18,⟨certified64⟩,inputs3_13.1,inputs3_13.2,rows3_13_0,rows3_13_1⟩,
    ⟨meshOk18,⟨certified64⟩,inputs3_14.1,inputs3_14.2,rows3_14_0,rows3_14_1⟩,
    ⟨meshOk20,⟨certified64⟩,inputs3_15.1,inputs3_15.2,rows3_15_0,rows3_15_1⟩,
    ⟨meshOk22,⟨certified64⟩,inputs3_16.1,inputs3_16.2,rows3_16_0,rows3_16_1⟩,
    ⟨meshOk24,⟨certified64⟩,inputs3_17.1,inputs3_17.2,rows3_17_0,rows3_17_1⟩,
    ⟨meshOk26,⟨certified64⟩,inputs3_18.1,inputs3_18.2,rows3_18_0,rows3_18_1⟩,
    ⟨meshOk26,⟨certified64⟩,inputs3_19.1,inputs3_19.2,rows3_19_0,rows3_19_1⟩,
    ⟨meshOk27,⟨certified64⟩,inputs3_20.1,inputs3_20.2,rows3_20_0,rows3_20_1⟩,
    ⟨meshOk33,⟨certified64⟩,inputs3_21.1,inputs3_21.2,rows3_21_0,rows3_21_1⟩,
    ⟨meshOk39,⟨certified64⟩,inputs3_22.1,inputs3_22.2,rows3_22_0,rows3_22_1⟩,
    ⟨meshOk47,⟨certified64⟩,inputs3_23.1,inputs3_23.2,rows3_23_0,rows3_23_1⟩,
    ⟨meshOk50,⟨certified64⟩,inputs3_24.1,inputs3_24.2,rows3_24_0,rows3_24_1⟩,
    ⟨meshOk55,⟨certified64⟩,inputs3_25.1,inputs3_25.2,rows3_25_0,rows3_25_1⟩,
    ⟨meshOk59,⟨certified64⟩,inputs3_26.1,inputs3_26.2,rows3_26_0,rows3_26_1⟩,
    ⟨meshOk64,⟨certified128⟩,inputs3_27.1,inputs3_27.2,rows3_27_0,rows3_27_1⟩,
    ⟨meshOk74,⟨certified128⟩,inputs3_28.1,inputs3_28.2,rows3_28_0,rows3_28_1⟩,
    ⟨meshOk76,⟨certified128⟩,inputs3_29.1,inputs3_29.2,rows3_29_0,rows3_29_1⟩,
    ⟨meshOk86,⟨certified128⟩,inputs3_30.1,inputs3_30.2,rows3_30_0,rows3_30_1⟩,
    ⟨meshOk96,⟨certified128⟩,inputs3_31.1,inputs3_31.2,rows3_31_0,rows3_31_1⟩,
    ⟨meshOk111,⟨certified128⟩,inputs3_32.1,inputs3_32.2,rows3_32_0,rows3_32_1⟩,
    ⟨meshOk145,⟨certified256⟩,inputs3_33.1,inputs3_33.2,rows3_33_0,rows3_33_1⟩,
    ⟨meshOk201,⟨certified256⟩,inputs3_34.1,inputs3_34.2,rows3_34_0,rows3_34_1⟩,
    ⟨meshOk333,⟨certified512⟩,inputs3_35.1,inputs3_35.2,rows3_35_0,rows3_35_1⟩,
    ⟨meshOk540,⟨certified1024⟩,inputs3_36.1,inputs3_36.2,rows3_36_0,rows3_36_1⟩,
    True.intro⟩

#print axioms covered3

end
end N18.Triple
