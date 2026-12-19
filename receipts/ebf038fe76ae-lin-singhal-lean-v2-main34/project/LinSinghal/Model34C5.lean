import LinSinghal.Model34Data
/-! Kernel checks for `Model34` (hypothesis fields, part 5). -/
namespace LS

theorem ck_M34_3_15 : M34_3_15.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_16 : M34_3_16.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_17 : M34_3_17.all (checkAll 4 mem34 3) = true := by decide +kernel

end LS
