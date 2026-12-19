import LinSinghal.Model34Data
/-! Kernel checks for `Model34` (hypothesis fields, part 0). -/
namespace LS

theorem ck_M34_3_0 : M34_3_0.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_1 : M34_3_1.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_2 : M34_3_2.all (checkAll 4 mem34 3) = true := by decide +kernel

end LS
