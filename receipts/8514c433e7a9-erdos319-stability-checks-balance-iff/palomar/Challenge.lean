module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 8514c433e7a9; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Erdos319Finite.primitiveParts
--   Erdos319Finite.uniqueBalance

theorem Erdos319Finite.balance_iff :
    ∀ {ι : Type u_1} [inst : DecidableEq ι] {G : Type u_2} [inst_1 : AddCommGroup G]
      (w : ι → G) (P M : Finset ι),
      Disjoint P M → (Erdos319Finite.primitiveParts w P M ↔ Erdos319Finite.uniqueBalance w P M) := by
  sorry

end