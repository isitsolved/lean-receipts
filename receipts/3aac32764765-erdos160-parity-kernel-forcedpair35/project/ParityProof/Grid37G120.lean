import ParityProof.Grid37Predicate
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace ParityPalettes
theorem block37_120 : masks37L_120.all row37 = true := by decide +kernel
theorem block37_132 : masks37L_132.all row37 = true := by decide +kernel
theorem block37_144 : masks37L_144.all row37 = true := by decide +kernel
theorem block37_156 : masks37L_156.all row37 = true := by decide +kernel
theorem block37_168 : masks37L_168.all row37 = true := by decide +kernel
end ParityPalettes
