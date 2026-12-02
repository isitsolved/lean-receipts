import ParityProof.Grid35Predicate
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace ParityPalettes
theorem block35_360 : masks35L_360.all row35 = true := by decide +kernel
theorem block35_372 : masks35L_372.all row35 = true := by decide +kernel
theorem block35_384 : masks35L_384.all row35 = true := by decide +kernel
theorem block35_396 : masks35L_396.all row35 = true := by decide +kernel
theorem block35_408 : masks35L_408.all row35 = true := by decide +kernel
end ParityPalettes
