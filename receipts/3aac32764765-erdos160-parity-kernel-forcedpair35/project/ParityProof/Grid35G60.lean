import ParityProof.Grid35Predicate
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace ParityPalettes
theorem block35_60 : masks35L_60.all row35 = true := by decide +kernel
theorem block35_72 : masks35L_72.all row35 = true := by decide +kernel
theorem block35_84 : masks35L_84.all row35 = true := by decide +kernel
theorem block35_96 : masks35L_96.all row35 = true := by decide +kernel
theorem block35_108 : masks35L_108.all row35 = true := by decide +kernel
end ParityPalettes
