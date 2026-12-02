import ParityProof.Grid35Predicate
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace ParityPalettes
theorem block35_480 : masks35L_480.all row35 = true := by decide +kernel
theorem block35_492 : masks35L_492.all row35 = true := by decide +kernel
theorem block35_504 : masks35L_504.all row35 = true := by decide +kernel
theorem block35_516 : masks35L_516.all row35 = true := by decide +kernel
theorem block35_528 : masks35L_528.all row35 = true := by decide +kernel
end ParityPalettes
