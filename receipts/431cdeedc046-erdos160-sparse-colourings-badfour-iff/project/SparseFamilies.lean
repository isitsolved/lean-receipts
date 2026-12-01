import RowObstructions
import RowCheck01
import RowCheck02
import RowCheck03
import RowCheck04
import RowCheck05
import RowCheck06
import RowCheck07
import RowCheck08
import RowCheck09
import RowCheck10
import RowCheck11
import RowCheck12
import RowCheck13
import RowCheck14
import RowCheck15
import RowCheck16
import RowCheck17
import RowCheck18
import RowCheck19
import RowCheck20
import RowCheck21
import RowCheck22
import RowCheck23
import RowCheck24
import RowCheck25
namespace RowObstructions
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem allRowLoads (a d : ℕ) (hpos : 0 < d) (hin : a + 3*d < 78) : load pack (a,d) ≤ cap := by
  have hd : d ≤ 25 := by omega
  have h : (List.range (78-3*d)).all (fun a => decide (load pack (a,d) ≤ cap)) = true := by
    have possibilities : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 16 ∨ d = 17 ∨ d = 18 ∨ d = 19 ∨ d = 20 ∨ d = 21 ∨ d = 22 ∨ d = 23 ∨ d = 24 ∨ d = 25 := by omega
    rcases possibilities with v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v
    · subst d
      exact capAt1
    · subst d
      exact capAt2
    · subst d
      exact capAt3
    · subst d
      exact capAt4
    · subst d
      exact capAt5
    · subst d
      exact capAt6
    · subst d
      exact capAt7
    · subst d
      exact capAt8
    · subst d
      exact capAt9
    · subst d
      exact capAt10
    · subst d
      exact capAt11
    · subst d
      exact capAt12
    · subst d
      exact capAt13
    · subst d
      exact capAt14
    · subst d
      exact capAt15
    · subst d
      exact capAt16
    · subst d
      exact capAt17
    · subst d
      exact capAt18
    · subst d
      exact capAt19
    · subst d
      exact capAt20
    · subst d
      exact capAt21
    · subst d
      exact capAt22
    · subst d
      exact capAt23
    · subst d
      exact capAt24
    · subst d
      exact capAt25
  exact of_decide_eq_true ((List.all_eq_true.mp h) a (List.mem_range.mpr (by omega)))

theorem sevenColoursForSparseFamilies (S : Finset Row) (valid : ∀ r ∈ S, 0 < r.2 ∧ r.1 + 3*r.2 < 78) (small : S.card ≤ 331) :
    ∃ f : ℕ → Fin 7, ∀ r ∈ S, 3 ≤ ({f r.1, f (r.1 + r.2), f (r.1 + 2*r.2), f (r.1 + 3*r.2)} : Finset (Fin 7)).card := by
  apply seven_on_subfamily pack S cap
  · intro r hr
    exact allRowLoads r.1 r.2 (valid r hr).1 (valid r hr).2
  · rw [totalMass]
    unfold cap
    omega
end RowObstructions
