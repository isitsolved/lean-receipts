import LinSinghal.Model34Data
/-! Kernel checks for `Model34` (hypothesis fields, part 23). -/
namespace LS

theorem ck_M34_3_69 : M34_3_69.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_70 : M34_3_70.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_71 : M34_3_71.all (checkAll 4 mem34 3) = true := by decide +kernel

end LS
