import LinSinghal.Model34Data
/-! Kernel checks for `Model34` (order-ideal witnesses, part 1). -/
namespace LS

theorem mono_M34_3_9 : (H34_3_9.all (isDownHeights 4 2) &&
    H34_3_9.map (fun h => strip (hfOfHeights 4 2 9 h)) == M34_3_9) = true := by decide +kernel
theorem mono_M34_3_10 : (H34_3_10.all (isDownHeights 4 2) &&
    H34_3_10.map (fun h => strip (hfOfHeights 4 2 9 h)) == M34_3_10) = true := by decide +kernel
theorem mono_M34_3_11 : (H34_3_11.all (isDownHeights 4 2) &&
    H34_3_11.map (fun h => strip (hfOfHeights 4 2 9 h)) == M34_3_11) = true := by decide +kernel
theorem mono_M34_3_12 : (H34_3_12.all (isDownHeights 4 2) &&
    H34_3_12.map (fun h => strip (hfOfHeights 4 2 9 h)) == M34_3_12) = true := by decide +kernel
theorem mono_M34_3_13 : (H34_3_13.all (isDownHeights 4 2) &&
    H34_3_13.map (fun h => strip (hfOfHeights 4 2 9 h)) == M34_3_13) = true := by decide +kernel
theorem mono_M34_3_14 : (H34_3_14.all (isDownHeights 4 2) &&
    H34_3_14.map (fun h => strip (hfOfHeights 4 2 9 h)) == M34_3_14) = true := by decide +kernel
theorem mono_M34_3_15 : (H34_3_15.all (isDownHeights 4 2) &&
    H34_3_15.map (fun h => strip (hfOfHeights 4 2 9 h)) == M34_3_15) = true := by decide +kernel
theorem mono_M34_3_16 : (H34_3_16.all (isDownHeights 4 2) &&
    H34_3_16.map (fun h => strip (hfOfHeights 4 2 9 h)) == M34_3_16) = true := by decide +kernel
theorem mono_M34_3_17 : (H34_3_17.all (isDownHeights 4 2) &&
    H34_3_17.map (fun h => strip (hfOfHeights 4 2 9 h)) == M34_3_17) = true := by decide +kernel

end LS
