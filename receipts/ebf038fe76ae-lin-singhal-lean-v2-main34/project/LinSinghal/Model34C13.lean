import LinSinghal.Model34Data
/-! Kernel checks for `Model34` (hypothesis fields, part 13). -/
namespace LS

theorem ck_M34_3_39 : M34_3_39.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_40 : M34_3_40.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_41 : M34_3_41.all (checkAll 4 mem34 3) = true := by decide +kernel

end LS
