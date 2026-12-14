import Frankl78.PoolD2
import Frankl78.ThreeCommonMasterV48

namespace Frankl78
variable {α : Type*} [DecidableEq α]

theorem target78_from_v20_obligations (small : SmallGround12 α)
    (terminals : MasterTerminalObligations α) : Target78 α :=
  target78_from_v19_obligations small three_hit_support_direct_v20 terminals

theorem target78_from_v48_terminals (small : SmallGround12 α)
    (terminals : TerminalV48 α) : Target78 α :=
  target78_from_v20_obligations small (terminals_from_v48 terminals)

theorem root_large_dimension_checked_v48 {F : Family α} (R : Root F)
    (hd : 10≤R.d) : 2*R.d+8≤R.h :=
  root_large_dimension_v15 R three_hit_support_direct_v20 pool_existence_v19 hd

#print axioms target78_from_v20_obligations
#print axioms target78_from_v48_terminals
#print axioms root_large_dimension_checked_v48
end Frankl78
