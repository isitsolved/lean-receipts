import LinSinghal.Model34Data
/-! Kernel checks for `Model34` (hypothesis fields, part 3). -/
namespace LS

theorem ck_M34_3_9 : M34_3_9.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_10 : M34_3_10.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_11 : M34_3_11.all (checkAll 4 mem34 3) = true := by decide +kernel

end LS
