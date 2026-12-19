import LinSinghal.Model34Data
/-! Kernel checks for `Model34` (hypothesis fields, part 1). -/
namespace LS

theorem ck_M34_3_3 : M34_3_3.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_4 : M34_3_4.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_5 : M34_3_5.all (checkAll 4 mem34 3) = true := by decide +kernel

end LS
