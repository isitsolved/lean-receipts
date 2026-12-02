import ParityProof.Grid35Predicate
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace ParityPalettes
theorem block35_300 : masks35L_300.all row35 = true := by decide +kernel
theorem block35_312 : masks35L_312.all row35 = true := by decide +kernel
theorem block35_324 : masks35L_324.all row35 = true := by decide +kernel
theorem block35_336 : masks35L_336.all row35 = true := by decide +kernel
theorem block35_348 : masks35L_348.all row35 = true := by decide +kernel
end ParityPalettes
