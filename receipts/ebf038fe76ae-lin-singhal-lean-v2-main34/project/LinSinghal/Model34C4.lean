import LinSinghal.Model34Data
/-! Kernel checks for `Model34` (hypothesis fields, part 4). -/
namespace LS

theorem ck_M34_3_12 : M34_3_12.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_13 : M34_3_13.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_14 : M34_3_14.all (checkAll 4 mem34 3) = true := by decide +kernel

end LS
