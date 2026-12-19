import LinSinghal.Model34Data
/-! Kernel checks for `Model34` (hypothesis fields, part 12). -/
namespace LS

theorem ck_M34_3_36 : M34_3_36.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_37 : M34_3_37.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_38 : M34_3_38.all (checkAll 4 mem34 3) = true := by decide +kernel

end LS
