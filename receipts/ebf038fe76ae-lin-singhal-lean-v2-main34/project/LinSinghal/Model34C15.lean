import LinSinghal.Model34Data
/-! Kernel checks for `Model34` (hypothesis fields, part 15). -/
namespace LS

theorem ck_M34_3_45 : M34_3_45.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_46 : M34_3_46.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_47 : M34_3_47.all (checkAll 4 mem34 3) = true := by decide +kernel

end LS
