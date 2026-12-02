import ParityProof.Grid35Predicate
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace ParityPalettes
theorem block35_120 : masks35L_120.all row35 = true := by decide +kernel
theorem block35_132 : masks35L_132.all row35 = true := by decide +kernel
theorem block35_144 : masks35L_144.all row35 = true := by decide +kernel
theorem block35_156 : masks35L_156.all row35 = true := by decide +kernel
theorem block35_168 : masks35L_168.all row35 = true := by decide +kernel
end ParityPalettes
