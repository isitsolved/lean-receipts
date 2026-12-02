import ParityProof.Grid35Predicate
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace ParityPalettes
theorem block35_180 : masks35L_180.all row35 = true := by decide +kernel
theorem block35_192 : masks35L_192.all row35 = true := by decide +kernel
theorem block35_204 : masks35L_204.all row35 = true := by decide +kernel
theorem block35_216 : masks35L_216.all row35 = true := by decide +kernel
theorem block35_228 : masks35L_228.all row35 = true := by decide +kernel
end ParityPalettes
