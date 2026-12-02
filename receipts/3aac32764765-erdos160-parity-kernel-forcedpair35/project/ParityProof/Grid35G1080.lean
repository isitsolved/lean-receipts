import ParityProof.Grid35Predicate
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace ParityPalettes
theorem block35_1080 : masks35L_1080.all row35 = true := by decide +kernel
theorem block35_1092 : masks35L_1092.all row35 = true := by decide +kernel
theorem block35_1104 : masks35L_1104.all row35 = true := by decide +kernel
theorem block35_1116 : masks35L_1116.all row35 = true := by decide +kernel
theorem block35_1128 : masks35L_1128.all row35 = true := by decide +kernel
end ParityPalettes
