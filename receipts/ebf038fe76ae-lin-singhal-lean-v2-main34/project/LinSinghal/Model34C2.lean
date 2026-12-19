import LinSinghal.Model34Data
/-! Kernel checks for `Model34` (hypothesis fields, part 2). -/
namespace LS

theorem ck_M34_3_6 : M34_3_6.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_7 : M34_3_7.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_8 : M34_3_8.all (checkAll 4 mem34 3) = true := by decide +kernel

end LS
