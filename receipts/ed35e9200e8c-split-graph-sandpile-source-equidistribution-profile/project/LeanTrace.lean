import LeanTerminal

namespace SplitSandpile

def prefixState (cs : List Counts) (i : ℕ) : Counts :=
  (((cs.take i).map Prod.fst).sum, ((cs.take i).map Prod.snd).sum)

@[simp] theorem prefixState_zero (cs : List Counts) : prefixState cs 0 = (0,0) := by
  simp [prefixState]

@[simp] theorem prefixState_cons (c : Counts) (cs : List Counts) (i : ℕ) :
    prefixState (c::cs) (i+1) = (c.1+(prefixState cs i).1,c.2+(prefixState cs i).2) := by
  simp [prefixState]

theorem prefixState_next (cs : List Counts) (i : ℕ) (hi : i < cs.length) :
    prefixState cs (i+1) =
      ((prefixState cs i).1+cs[i].1,(prefixState cs i).2+cs[i].2) := by
  induction cs generalizing i with
  | nil => simp at hi
  | cons c cs ih =>
    cases i with
    | zero => simp [prefixState]
    | succ i =>
      have h := ih i (by simpa using hi)
      simp only [prefixState_cons,List.getElem_cons_succ,h]
      exact Prod.ext (Nat.add_assoc ..).symm (Nat.add_assoc ..).symm

theorem prefixState_monotone (cs : List Counts) : Monotone (prefixState cs) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases h : i < cs.length
  · rw [prefixState_next cs i h]
    exact ⟨Nat.le_add_right .., Nat.le_add_right ..⟩
  · have hi : cs.length ≤ i := by omega
    simp [prefixState,List.take_of_length_le hi,List.take_of_length_le (Nat.le_succ_of_le hi)]

@[simp] theorem prefixState_end (cs : List Counts) :
    prefixState cs cs.length = ((cs.map Prod.fst).sum,(cs.map Prod.snd).sum) := by
  simp [prefixState]

end SplitSandpile
