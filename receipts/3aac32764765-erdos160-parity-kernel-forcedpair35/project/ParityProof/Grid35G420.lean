import ParityProof.Grid35Predicate
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace ParityPalettes
theorem block35_420 : masks35L_420.all row35 = true := by decide +kernel
theorem block35_432 : masks35L_432.all row35 = true := by decide +kernel
theorem block35_444 : masks35L_444.all row35 = true := by decide +kernel
theorem block35_456 : masks35L_456.all row35 = true := by decide +kernel
theorem block35_468 : masks35L_468.all row35 = true := by decide +kernel
end ParityPalettes
