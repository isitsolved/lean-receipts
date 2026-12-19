import LinSinghal.Model34Data
/-! Kernel checks for `Model34` (hypothesis fields, part 22). -/
namespace LS

theorem ck_M34_3_66 : M34_3_66.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_67 : M34_3_67.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_68 : M34_3_68.all (checkAll 4 mem34 3) = true := by decide +kernel

end LS
