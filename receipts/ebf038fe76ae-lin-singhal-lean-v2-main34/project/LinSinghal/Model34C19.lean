import LinSinghal.Model34Data
/-! Kernel checks for `Model34` (hypothesis fields, part 19). -/
namespace LS

theorem ck_M34_3_57 : M34_3_57.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_58 : M34_3_58.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_59 : M34_3_59.all (checkAll 4 mem34 3) = true := by decide +kernel

end LS
