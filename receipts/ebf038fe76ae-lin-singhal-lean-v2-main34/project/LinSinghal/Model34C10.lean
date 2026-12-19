import LinSinghal.Model34Data
/-! Kernel checks for `Model34` (hypothesis fields, part 10). -/
namespace LS

theorem ck_M34_3_30 : M34_3_30.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_31 : M34_3_31.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_32 : M34_3_32.all (checkAll 4 mem34 3) = true := by decide +kernel

end LS
