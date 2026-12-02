import ParityProof.Grid35Predicate
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace ParityPalettes
theorem block35_600 : masks35L_600.all row35 = true := by decide +kernel
theorem block35_612 : masks35L_612.all row35 = true := by decide +kernel
theorem block35_624 : masks35L_624.all row35 = true := by decide +kernel
theorem block35_636 : masks35L_636.all row35 = true := by decide +kernel
theorem block35_648 : masks35L_648.all row35 = true := by decide +kernel
end ParityPalettes
