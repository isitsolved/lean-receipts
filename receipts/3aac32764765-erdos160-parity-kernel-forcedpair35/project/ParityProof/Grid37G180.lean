import ParityProof.Grid37Predicate
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace ParityPalettes
theorem block37_180 : masks37L_180.all row37 = true := by decide +kernel
theorem block37_192 : masks37L_192.all row37 = true := by decide +kernel
theorem block37_204 : masks37L_204.all row37 = true := by decide +kernel
theorem block37_216 : masks37L_216.all row37 = true := by decide +kernel
theorem block37_228 : masks37L_228.all row37 = true := by decide +kernel
end ParityPalettes
