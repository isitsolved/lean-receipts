import LinSinghal.Model34Data
/-! Kernel checks for `Model34` (hypothesis fields, part 20). -/
namespace LS

theorem ck_M34_3_60 : M34_3_60.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_61 : M34_3_61.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_62 : M34_3_62.all (checkAll 4 mem34 3) = true := by decide +kernel

end LS
