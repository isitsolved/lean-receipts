module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt d655c7257c3f; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Erdos319Finite.primitiveParts
--   Erdos319Finite.uniqueBalance
--   Erdos319Witness.support
--   Erdos319Witness.support.card
--   Erdos319Witness.sign

theorem Erdos319Finite.balance_iff :
    ∀ {ι : Type u_1} [inst : DecidableEq ι] {G : Type u_2} [inst_1 : AddCommGroup G]
      (w : ι → G) (P M : Finset ι),
      Disjoint P M → (Erdos319Finite.primitiveParts w P M ↔ Erdos319Finite.uniqueBalance w P M) := by
  sorry

theorem Erdos319Witness.primitive80 :
    Erdos319Witness.support ⊆ Finset.Icc 1 80 ∧
      Erdos319Witness.support.card = 46 ∧
        ∑ n ∈ Erdos319Witness.support, ↑↑(Erdos319Witness.sign n) / ↑n = 0 ∧
          ∀ B ⊂ Erdos319Witness.support, B.Nonempty → ∑ n ∈ B, ↑↑(Erdos319Witness.sign n) / ↑n ≠ 0 := by
  sorry

theorem Erdos319Witness.exists_primitive_of_ge80 :
    ∀ {N : ℕ},
      80 ≤ N →
        ∃ A ⊆ Finset.Icc 1 N, A.card = 46 ∧ ∃ δ, ∑ n ∈ A, ↑↑(δ n) / ↑n = 0 ∧ ∀ B ⊂ A, B.Nonempty → ∑ n ∈ B, ↑↑(δ n) / ↑n ≠ 0 := by
  sorry

end