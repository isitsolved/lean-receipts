import ParityProof.Grid35Predicate
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace ParityPalettes
theorem block35_240 : masks35L_240.all row35 = true := by decide +kernel
theorem block35_252 : masks35L_252.all row35 = true := by decide +kernel
theorem block35_264 : masks35L_264.all row35 = true := by decide +kernel
theorem block35_276 : masks35L_276.all row35 = true := by decide +kernel
theorem block35_288 : masks35L_288.all row35 = true := by decide +kernel
end ParityPalettes
