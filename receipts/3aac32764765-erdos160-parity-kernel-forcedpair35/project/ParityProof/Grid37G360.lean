import ParityProof.Grid37Predicate
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace ParityPalettes
theorem block37_360 : masks37L_360.all row37 = true := by decide +kernel
theorem block37_372 : masks37L_372.all row37 = true := by decide +kernel
theorem block37_384 : masks37L_384.all row37 = true := by decide +kernel
theorem block37_396 : masks37L_396.all row37 = true := by decide +kernel
theorem block37_408 : masks37L_408.all row37 = true := by decide +kernel
end ParityPalettes
