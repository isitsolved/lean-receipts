import LinSinghal.Model34Data
/-! Kernel checks for `Model34` (hypothesis fields, part 16). -/
namespace LS

theorem ck_M34_3_48 : M34_3_48.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_49 : M34_3_49.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_50 : M34_3_50.all (checkAll 4 mem34 3) = true := by decide +kernel

end LS
