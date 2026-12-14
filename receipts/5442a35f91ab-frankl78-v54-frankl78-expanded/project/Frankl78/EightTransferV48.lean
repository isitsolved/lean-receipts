import Frankl78.EightBudgetV48
import Frankl78.SevenTransferV48
import Frankl78.TripleCostV48

namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}

theorem root_ge_nine_v48 (R : Root F) : 9 ≤ (activeGround F).card := by
  by_contra! h
  have h8 : (activeGround F).card=8 := by have := root_ge_eight_v48 R; omega
  obtain ⟨m,B,hm,hb,h7,hc,hr,h1,h2⟩ := eight_budget_v48 R h8
  obtain ⟨C,hlo,hhi⟩ := root_triple_cost_v48 R B hb h7
  have hk := R.kBound
  by_cases h25 : 25≤R.k
  · have h28 : 28≤C := by omega
    have hm : 55*C ≤ C^2+756 := by nlinarith
    omega
  · have h22 : 22≤C := by omega
    have hm : 43*C ≤ C^2+462 := by nlinarith
    omega

theorem target78_on_eight_v48 [Fintype α] (hn : Fintype.card α ≤ 8) : Target78 α := by
  apply target78_iff_no_root.mpr
  intro F R
  have h := root_ge_nine_v48 R
  have h' := Finset.card_le_univ (activeGround F)
  omega

theorem frankl78_at_most_eight_v48 (hU : UC F) (hN : HasNonemptyMember F)
    (h78 : F.card ≤ 78) (hn : (activeGround F).card ≤ 8) : HalfPoint F :=
  half_on_support_v48 hU hN h78 (target78_on_eight_v48 (by simpa using hn))

#print axioms root_ge_nine_v48
#print axioms frankl78_at_most_eight_v48
end Frankl78
