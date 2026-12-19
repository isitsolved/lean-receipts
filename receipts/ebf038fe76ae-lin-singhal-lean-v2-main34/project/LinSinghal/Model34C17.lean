import LinSinghal.Model34Data
/-! Kernel checks for `Model34` (hypothesis fields, part 17). -/
namespace LS

theorem ck_M34_3_51 : M34_3_51.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_52 : M34_3_52.all (checkAll 4 mem34 3) = true := by decide +kernel
theorem ck_M34_3_53 : M34_3_53.all (checkAll 4 mem34 3) = true := by decide +kernel

end LS
