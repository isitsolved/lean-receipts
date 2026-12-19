import LinSinghal.Model34Data
/-! Kernel checks for `Model34` (hypothesis fields, part 8). -/
namespace LS

theorem ck_M34_3_24 : M34_3_24.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_25 : M34_3_25.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_26 : M34_3_26.all (checkAll 4 mem34 3) = true := by decide +kernel

end LS
