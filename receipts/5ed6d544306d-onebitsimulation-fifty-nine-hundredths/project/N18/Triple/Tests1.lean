import N18.Triple.Constraints
import N18.Triple.Meshes
import N18.Triple.Rules
import N18.Triple.Checks1_1
import N18.Triple.Checks1_2
import N18.Triple.Checks1_3
import N18.Triple.Checks1_4
import N18.Triple.Checks1_5
import N18.Triple.Checks1_6
import N18.Triple.Checks1_7
import N18.Triple.Checks1_8
import N18.Triple.Checks1_9
import N18.Triple.Checks1_10
import N18.Triple.Checks1_11
import N18.Triple.Checks1_12
import N18.Triple.Checks1_13
import N18.Triple.Checks1_14
import N18.Triple.Checks1_15

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

theorem covered1 : Covers band1 := by
  apply covers_of complete1
  exact ⟨
    ⟨meshOk670,⟨certified1024⟩,inputs1_1.1,inputs1_1.2,rows1_1_0,rows1_1_1⟩,
    ⟨meshOk572,⟨certified1024⟩,inputs1_2.1,inputs1_2.2,rows1_2_0,rows1_2_1⟩,
    ⟨meshOk633,⟨certified1024⟩,inputs1_3.1,inputs1_3.2,rows1_3_0,rows1_3_1⟩,
    ⟨meshOk610,⟨certified1024⟩,inputs1_4.1,inputs1_4.2,rows1_4_0,rows1_4_1⟩,
    ⟨meshOk414,⟨certified512⟩,inputs1_5.1,inputs1_5.2,rows1_5_0,rows1_5_1⟩,
    ⟨meshOk323,⟨certified512⟩,inputs1_6.1,inputs1_6.2,rows1_6_0,rows1_6_1⟩,
    ⟨meshOk192,⟨certified256⟩,inputs1_7.1,inputs1_7.2,rows1_7_0,rows1_7_1⟩,
    ⟨meshOk103,⟨certified128⟩,inputs1_8.1,inputs1_8.2,rows1_8_0,rows1_8_1⟩,
    ⟨meshOk56,⟨certified64⟩,inputs1_9.1,inputs1_9.2,rows1_9_0,rows1_9_1⟩,
    ⟨meshOk38,⟨certified64⟩,inputs1_10.1,inputs1_10.2,rows1_10_0,rows1_10_1⟩,
    ⟨meshOk33,⟨certified64⟩,inputs1_11.1,inputs1_11.2,rows1_11_0,rows1_11_1⟩,
    ⟨meshOk22,⟨certified64⟩,inputs1_12.1,inputs1_12.2,rows1_12_0,rows1_12_1⟩,
    ⟨meshOk20,⟨certified64⟩,inputs1_13.1,inputs1_13.2,rows1_13_0,rows1_13_1⟩,
    ⟨meshOk19,⟨certified64⟩,inputs1_14.1,inputs1_14.2,rows1_14_0,rows1_14_1⟩,
    ⟨meshOk20,⟨certified64⟩,inputs1_15.1,inputs1_15.2,rows1_15_0,rows1_15_1⟩,
    ⟨meshOk22,⟨certified64⟩,inputs1_16.1,inputs1_16.2,rows1_16_0,rows1_16_1⟩,
    ⟨meshOk25,⟨certified64⟩,inputs1_17.1,inputs1_17.2,rows1_17_0,rows1_17_1⟩,
    ⟨meshOk27,⟨certified64⟩,inputs1_18.1,inputs1_18.2,rows1_18_0,rows1_18_1⟩,
    ⟨meshOk30,⟨certified64⟩,inputs1_19.1,inputs1_19.2,rows1_19_0,rows1_19_1⟩,
    ⟨meshOk31,⟨certified64⟩,inputs1_20.1,inputs1_20.2,rows1_20_0,rows1_20_1⟩,
    ⟨meshOk31,⟨certified64⟩,inputs1_21.1,inputs1_21.2,rows1_21_0,rows1_21_1⟩,
    ⟨meshOk34,⟨certified64⟩,inputs1_22.1,inputs1_22.2,rows1_22_0,rows1_22_1⟩,
    ⟨meshOk40,⟨certified64⟩,inputs1_23.1,inputs1_23.2,rows1_23_0,rows1_23_1⟩,
    ⟨meshOk45,⟨certified64⟩,inputs1_24.1,inputs1_24.2,rows1_24_0,rows1_24_1⟩,
    ⟨meshOk56,⟨certified64⟩,inputs1_25.1,inputs1_25.2,rows1_25_0,rows1_25_1⟩,
    ⟨meshOk70,⟨certified128⟩,inputs1_26.1,inputs1_26.2,rows1_26_0,rows1_26_1⟩,
    ⟨meshOk90,⟨certified128⟩,inputs1_27.1,inputs1_27.2,rows1_27_0,rows1_27_1⟩,
    ⟨meshOk119,⟨certified128⟩,inputs1_28.1,inputs1_28.2,rows1_28_0,rows1_28_1⟩,
    ⟨meshOk164,⟨certified256⟩,inputs1_29.1,inputs1_29.2,rows1_29_0,rows1_29_1⟩,
    ⟨meshOk193,⟨certified256⟩,inputs1_30.1,inputs1_30.2,rows1_30_0,rows1_30_1⟩,
    ⟨meshOk217,⟨certified256⟩,inputs1_31.1,inputs1_31.2,rows1_31_0,rows1_31_1⟩,
    ⟨meshOk232,⟨certified256⟩,inputs1_32.1,inputs1_32.2,rows1_32_0,rows1_32_1⟩,
    ⟨meshOk235,⟨certified256⟩,inputs1_33.1,inputs1_33.2,rows1_33_0,rows1_33_1⟩,
    ⟨meshOk225,⟨certified256⟩,inputs1_34.1,inputs1_34.2,rows1_34_0,rows1_34_1⟩,
    ⟨meshOk217,⟨certified256⟩,inputs1_35.1,inputs1_35.2,rows1_35_0,rows1_35_1⟩,
    ⟨meshOk248,⟨certified256⟩,inputs1_36.1,inputs1_36.2,rows1_36_0,rows1_36_1⟩,
    ⟨meshOk268,⟨certified512⟩,inputs1_37.1,inputs1_37.2,rows1_37_0,rows1_37_1⟩,
    ⟨meshOk269,⟨certified512⟩,inputs1_38.1,inputs1_38.2,rows1_38_0,rows1_38_1⟩,
    ⟨meshOk255,⟨certified512⟩,inputs1_39.1,inputs1_39.2,rows1_39_0,rows1_39_1⟩,
    ⟨meshOk233,⟨certified256⟩,inputs1_40.1,inputs1_40.2,rows1_40_0,rows1_40_1⟩,
    ⟨meshOk238,⟨certified256⟩,inputs1_41.1,inputs1_41.2,rows1_41_0,rows1_41_1⟩,
    ⟨meshOk280,⟨certified512⟩,inputs1_42.1,inputs1_42.2,rows1_42_0,rows1_42_1⟩,
    ⟨meshOk320,⟨certified512⟩,inputs1_43.1,inputs1_43.2,rows1_43_0,rows1_43_1⟩,
    ⟨meshOk358,⟨certified512⟩,inputs1_44.1,inputs1_44.2,rows1_44_0,rows1_44_1⟩,
    ⟨meshOk397,⟨certified512⟩,inputs1_45.1,inputs1_45.2,rows1_45_0,rows1_45_1⟩,
    ⟨meshOk421,⟨certified512⟩,inputs1_46.1,inputs1_46.2,rows1_46_0,rows1_46_1⟩,
    ⟨meshOk285,⟨certified512⟩,inputs1_47.1,inputs1_47.2,rows1_47_0,rows1_47_1⟩,
    ⟨meshOk264,⟨certified512⟩,inputs1_48.1,inputs1_48.2,rows1_48_0,rows1_48_1⟩,
    ⟨meshOk251,⟨certified512⟩,inputs1_49.1,inputs1_49.2,rows1_49_0,rows1_49_1⟩,
    ⟨meshOk240,⟨certified256⟩,inputs1_50.1,inputs1_50.2,rows1_50_0,rows1_50_1⟩,
    ⟨meshOk242,⟨certified256⟩,inputs1_51.1,inputs1_51.2,rows1_51_0,rows1_51_1⟩,
    ⟨meshOk247,⟨certified256⟩,inputs1_52.1,inputs1_52.2,rows1_52_0,rows1_52_1⟩,
    ⟨meshOk262,⟨certified512⟩,inputs1_53.1,inputs1_53.2,rows1_53_0,rows1_53_1⟩,
    ⟨meshOk265,⟨certified512⟩,inputs1_54.1,inputs1_54.2,rows1_54_0,rows1_54_1⟩,
    ⟨meshOk261,⟨certified512⟩,inputs1_55.1,inputs1_55.2,rows1_55_0,rows1_55_1⟩,
    ⟨meshOk256,⟨certified512⟩,inputs1_56.1,inputs1_56.2,rows1_56_0,rows1_56_1⟩,
    ⟨meshOk258,⟨certified512⟩,inputs1_57.1,inputs1_57.2,rows1_57_0,rows1_57_1⟩,
    ⟨meshOk257,⟨certified512⟩,inputs1_58.1,inputs1_58.2,rows1_58_0,rows1_58_1⟩,
    ⟨meshOk265,⟨certified512⟩,inputs1_59.1,inputs1_59.2,rows1_59_0,rows1_59_1⟩,
    ⟨meshOk286,⟨certified512⟩,inputs1_60.1,inputs1_60.2,rows1_60_0,rows1_60_1⟩,
    ⟨meshOk314,⟨certified512⟩,inputs1_61.1,inputs1_61.2,rows1_61_0,rows1_61_1⟩,
    ⟨meshOk357,⟨certified512⟩,inputs1_62.1,inputs1_62.2,rows1_62_0,rows1_62_1⟩,
    ⟨meshOk452,⟨certified512⟩,inputs1_63.1,inputs1_63.2,rows1_63_0,rows1_63_1⟩,
    ⟨meshOk631,⟨certified1024⟩,inputs1_64.1,inputs1_64.2,rows1_64_0,rows1_64_1⟩,
    ⟨meshOk1116,⟨certified2048⟩,inputs1_65.1,inputs1_65.2,rows1_65_0,rows1_65_1⟩,
    True.intro⟩

#print axioms covered1

end
end N18.Triple
