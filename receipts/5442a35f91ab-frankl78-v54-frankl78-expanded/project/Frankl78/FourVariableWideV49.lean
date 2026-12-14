import Frankl78.TraceCapacityV49
import Frankl78.FiftyV48

namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}

theorem root_not_four_wide_28_v49 (R : Root F) (hd : R.d=4) (hj : 5≤R.j)
    (hk : R.k≤28) : False := by
  obtain ⟨t,ht⟩ := root_common_slack R (by omega)
  have hg := root_g_ge_five R
  have hh := root_min_frequency R
  have hk25 := root_k_ge_25_v48 R
  have hp : 16 ≤ 2^(R.j-1) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ R.j-1 by omega)
  have h := root_four_variable_strict_v49 R hd (by omega) (by omega) t ht
  have hj11 : R.j ≤ 11 := by omega
  interval_cases R.j <;> omega

#print axioms root_not_four_wide_28_v49
end Frankl78
