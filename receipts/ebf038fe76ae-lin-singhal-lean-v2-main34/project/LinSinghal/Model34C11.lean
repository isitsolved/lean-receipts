import LinSinghal.Model34Data
/-! Kernel checks for `Model34` (hypothesis fields, part 11). -/
namespace LS

theorem ck_M34_3_33 : M34_3_33.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_34 : M34_3_34.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_35 : M34_3_35.all (checkAll 4 mem34 3) = true := by decide +kernel

end LS
