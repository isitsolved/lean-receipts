import LinSinghal.Model34Data
/-! Kernel checks for `Model34` (hypothesis fields, part 21). -/
namespace LS

theorem ck_M34_3_63 : M34_3_63.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_64 : M34_3_64.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_65 : M34_3_65.all (checkAll 4 mem34 3) = true := by decide +kernel

end LS
