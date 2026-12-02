import ParityProof.Grid37Predicate
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace ParityPalettes
theorem block37_60 : masks37L_60.all row37 = true := by decide +kernel
theorem block37_72 : masks37L_72.all row37 = true := by decide +kernel
theorem block37_84 : masks37L_84.all row37 = true := by decide +kernel
theorem block37_96 : masks37L_96.all row37 = true := by decide +kernel
theorem block37_108 : masks37L_108.all row37 = true := by decide +kernel
end ParityPalettes
