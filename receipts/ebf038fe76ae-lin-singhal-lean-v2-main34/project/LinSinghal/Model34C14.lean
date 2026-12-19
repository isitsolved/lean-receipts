import LinSinghal.Model34Data
/-! Kernel checks for `Model34` (hypothesis fields, part 14). -/
namespace LS

theorem ck_M34_3_42 : M34_3_42.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_43 : M34_3_43.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_44 : M34_3_44.all (checkAll 4 mem34 3) = true := by decide +kernel

end LS
