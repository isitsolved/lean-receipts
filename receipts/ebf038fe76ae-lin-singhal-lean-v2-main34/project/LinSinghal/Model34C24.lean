import LinSinghal.Model34Data
/-! Kernel checks for `Model34` (hypothesis fields, part 24). -/
namespace LS

theorem ck_M34_3_72 : M34_3_72.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_73 : M34_3_73.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_74 : M34_3_74.all (checkAll 4 mem34 3) = true := by decide +kernel

end LS
