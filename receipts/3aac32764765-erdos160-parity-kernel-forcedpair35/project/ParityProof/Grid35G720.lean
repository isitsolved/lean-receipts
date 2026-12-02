import ParityProof.Grid35Predicate
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace ParityPalettes
theorem block35_720 : masks35L_720.all row35 = true := by decide +kernel
theorem block35_732 : masks35L_732.all row35 = true := by decide +kernel
theorem block35_744 : masks35L_744.all row35 = true := by decide +kernel
theorem block35_756 : masks35L_756.all row35 = true := by decide +kernel
theorem block35_768 : masks35L_768.all row35 = true := by decide +kernel
end ParityPalettes
