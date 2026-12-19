import LinSinghal.Model34Data
/-! Kernel checks for `Model34` (hypothesis fields, part 26). -/
namespace LS

theorem ck_M34_3_78 : M34_3_78.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_79 : M34_3_79.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_80 : M34_3_80.all (checkAll 4 mem34 3) = true := by decide +kernel

end LS
