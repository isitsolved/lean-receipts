import ParityProof.Grid37Predicate
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace ParityPalettes
theorem block37_0 : masks37L_0.all row37 = true := by decide +kernel
theorem block37_12 : masks37L_12.all row37 = true := by decide +kernel
theorem block37_24 : masks37L_24.all row37 = true := by decide +kernel
theorem block37_36 : masks37L_36.all row37 = true := by decide +kernel
theorem block37_48 : masks37L_48.all row37 = true := by decide +kernel
end ParityPalettes
