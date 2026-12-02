import ParityProof.Grid35Predicate
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace ParityPalettes
theorem block35_900 : masks35L_900.all row35 = true := by decide +kernel
theorem block35_912 : masks35L_912.all row35 = true := by decide +kernel
theorem block35_924 : masks35L_924.all row35 = true := by decide +kernel
theorem block35_936 : masks35L_936.all row35 = true := by decide +kernel
theorem block35_948 : masks35L_948.all row35 = true := by decide +kernel
end ParityPalettes
