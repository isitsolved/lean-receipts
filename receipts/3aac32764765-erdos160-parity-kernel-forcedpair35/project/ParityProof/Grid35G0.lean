import ParityProof.Grid35Predicate
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace ParityPalettes
theorem block35_0 : masks35L_0.all row35 = true := by decide +kernel
theorem block35_12 : masks35L_12.all row35 = true := by decide +kernel
theorem block35_24 : masks35L_24.all row35 = true := by decide +kernel
theorem block35_36 : masks35L_36.all row35 = true := by decide +kernel
theorem block35_48 : masks35L_48.all row35 = true := by decide +kernel
end ParityPalettes
