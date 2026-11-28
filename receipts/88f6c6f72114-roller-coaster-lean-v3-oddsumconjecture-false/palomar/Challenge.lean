module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 88f6c6f72114; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   RC.OddSumConjecture
--   RC.OddSumConjectureOdd
--   RC.IsRollerCoaster
--   RC.pi0
--   RC.t
--   RC.InjOnN
--   RC.W
--   RC.Cert
--   RC.tDef
--   RC.Hyp
--   RC.St
--   RC.search
--   RC.Good

theorem RC.oddSumConjecture_false :
    ¬RC.OddSumConjecture := by
  sorry

theorem RC.oddSumConjectureOdd_false :
    ¬RC.OddSumConjectureOdd := by
  sorry

theorem RC.pi0_isRollerCoaster :
    RC.IsRollerCoaster RC.pi0 := by
  sorry

theorem RC.t_le_17 :
    ∀ (π : Equiv.Perm (Fin 17)), RC.t π ≤ 798783 := by
  sorry

theorem RC.t_pi0 :
    RC.t RC.pi0 = 798783 := by
  sorry

theorem RC.W_le_17 :
    ∀ (f : ℕ → ℤ), RC.InjOnN f 17 → RC.W f 0 0 17 ≤ 667865 := by
  sorry

theorem RC.cert :
    RC.Cert := by
  sorry

theorem RC.tDef_eq :
    ∀ (l : List ℤ),
      RC.tDef l + l.length + l.length.choose 2 + 1 = 2 ^ l.length + RC.W (fun i => l.getD i 0) 0 0 l.length := by
  sorry

theorem RC.ksearch_sound :
    ∀ {N : ℕ},
      RC.Hyp N → ∀ (fuel m : ℕ) (st : RC.St) (budget : ℕ), RC.search N fuel m st budget = true → RC.Good N (m, st, budget) := by
  sorry

end