import LinSinghal.Model34Data
/-! Kernel checks for `Model34` (order-ideal witnesses, part 0). -/
namespace LS

theorem mono_M34_3_0 : (H34_3_0.all (isDownHeights 4 2) &&
    H34_3_0.map (fun h => strip (hfOfHeights 4 2 9 h)) == M34_3_0) = true := by decide +kernel
theorem mono_M34_3_1 : (H34_3_1.all (isDownHeights 4 2) &&
    H34_3_1.map (fun h => strip (hfOfHeights 4 2 9 h)) == M34_3_1) = true := by decide +kernel
theorem mono_M34_3_2 : (H34_3_2.all (isDownHeights 4 2) &&
    H34_3_2.map (fun h => strip (hfOfHeights 4 2 9 h)) == M34_3_2) = true := by decide +kernel
theorem mono_M34_3_3 : (H34_3_3.all (isDownHeights 4 2) &&
    H34_3_3.map (fun h => strip (hfOfHeights 4 2 9 h)) == M34_3_3) = true := by decide +kernel
theorem mono_M34_3_4 : (H34_3_4.all (isDownHeights 4 2) &&
    H34_3_4.map (fun h => strip (hfOfHeights 4 2 9 h)) == M34_3_4) = true := by decide +kernel
theorem mono_M34_3_5 : (H34_3_5.all (isDownHeights 4 2) &&
    H34_3_5.map (fun h => strip (hfOfHeights 4 2 9 h)) == M34_3_5) = true := by decide +kernel
theorem mono_M34_3_6 : (H34_3_6.all (isDownHeights 4 2) &&
    H34_3_6.map (fun h => strip (hfOfHeights 4 2 9 h)) == M34_3_6) = true := by decide +kernel
theorem mono_M34_3_7 : (H34_3_7.all (isDownHeights 4 2) &&
    H34_3_7.map (fun h => strip (hfOfHeights 4 2 9 h)) == M34_3_7) = true := by decide +kernel
theorem mono_M34_3_8 : (H34_3_8.all (isDownHeights 4 2) &&
    H34_3_8.map (fun h => strip (hfOfHeights 4 2 9 h)) == M34_3_8) = true := by decide +kernel

end LS
