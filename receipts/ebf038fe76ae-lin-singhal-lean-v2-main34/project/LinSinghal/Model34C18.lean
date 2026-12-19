import LinSinghal.Model34Data
/-! Kernel checks for `Model34` (hypothesis fields, part 18). -/
namespace LS

theorem ck_M34_3_54 : M34_3_54.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_55 : M34_3_55.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_56 : M34_3_56.all (checkAll 4 mem34 3) = true := by decide +kernel

end LS
