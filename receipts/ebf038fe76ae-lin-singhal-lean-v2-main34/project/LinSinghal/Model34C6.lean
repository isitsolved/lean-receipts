import LinSinghal.Model34Data
/-! Kernel checks for `Model34` (hypothesis fields, part 6). -/
namespace LS

theorem ck_M34_3_18 : M34_3_18.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_19 : M34_3_19.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_20 : M34_3_20.all (checkAll 4 mem34 3) = true := by decide +kernel

end LS
