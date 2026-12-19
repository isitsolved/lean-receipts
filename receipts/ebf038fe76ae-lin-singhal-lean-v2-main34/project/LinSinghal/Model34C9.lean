import LinSinghal.Model34Data
/-! Kernel checks for `Model34` (hypothesis fields, part 9). -/
namespace LS

theorem ck_M34_3_27 : M34_3_27.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_28 : M34_3_28.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_29 : M34_3_29.all (checkAll 4 mem34 3) = true := by decide +kernel

end LS
