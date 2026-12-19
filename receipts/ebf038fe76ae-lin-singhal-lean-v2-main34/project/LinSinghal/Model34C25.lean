import LinSinghal.Model34Data
/-! Kernel checks for `Model34` (hypothesis fields, part 25). -/
namespace LS

theorem ck_M34_3_75 : M34_3_75.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_76 : M34_3_76.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_77 : M34_3_77.all (checkAll 4 mem34 3) = true := by decide +kernel

end LS
