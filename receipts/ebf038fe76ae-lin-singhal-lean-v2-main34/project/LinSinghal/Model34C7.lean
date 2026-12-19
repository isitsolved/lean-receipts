import LinSinghal.Model34Data
/-! Kernel checks for `Model34` (hypothesis fields, part 7). -/
namespace LS

theorem ck_M34_3_21 : M34_3_21.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_22 : M34_3_22.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_23 : M34_3_23.all (checkAll 4 mem34 3) = true := by decide +kernel

end LS
