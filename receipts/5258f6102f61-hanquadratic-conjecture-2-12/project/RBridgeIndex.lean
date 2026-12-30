import RBox
import Mathlib.Tactic.IntervalCases

namespace BinaryHan.Two

/-- The row chosen by a binary recursion after the certified initial window. -/
def slot (n : ℕ) : ℕ :=
  if _ : n < 40 then 2*(n%8)-n%4 else left (slot (n/2)) + n%2
termination_by n
decreasing_by omega

theorem slot_start (n : ℕ) (hn : n < 40) : slot n = 2*(n%8)-n%4 := by
  rw [slot, dif_pos hn]

theorem slot_even (n : ℕ) (hn : 20 ≤ n) : slot (2*n) = left (slot n) := by
  rw [slot, dif_neg (by omega : ¬ 2*n < 40), show 2*n/2=n by omega,
      show 2*n%2=0 by omega, Nat.add_zero]

theorem slot_odd (n : ℕ) (hn : 20 ≤ n) : slot (2*n+1) = left (slot n)+1 := by
  rw [slot, dif_neg (by omega : ¬ 2*n+1 < 40), show (2*n+1)/2=n by omega,
      show (2*n+1)%2=1 by omega]

private theorem left_bound (i : ℕ) (h : i < 16) : left i + 1 < 16 := by
  interval_cases i <;> decide

private theorem within (i : ℕ) (h : i < 16) : Adj (left i) (left i+1) := by
  interval_cases i <;> unfold Adj <;> decide

private theorem across {i j : ℕ} (h : Adj i j) : Adj (left i+1) (left j) := by
  unfold Adj at h ⊢
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

theorem slot_bound (n : ℕ) : slot n < 16 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [slot]
    split
    · omega
    · have hl := left_bound _ (ih (n/2) (by omega))
      omega

theorem slot_adjacent (n : ℕ) (hn : 20 ≤ n) : Adj (slot n) (slot (n+1)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 39
    · rw [slot_start n (by omega), slot_start (n+1) (by omega)]
      interval_cases n <;> unfold Adj <;> decide
    by_cases heq : n = 39
    · subst n
      rw [slot_start 39 (by decide), show 39+1=2*20 by decide, slot_even 20 (by decide),
        slot_start 20 (by decide)]
      unfold Adj
      decide
    let m := n / 2
    have hm : 20 ≤ m := by unfold m; omega
    rcases (show n=2*m ∨ n=2*m+1 by unfold m; omega) with hn' | hn'
    · rw [hn', slot_even m hm, slot_odd m hm]
      exact within _ (slot_bound _)
    · have hp := ih m (by omega) hm
      rw [hn', slot_odd m hm, show 2*m+1+1=2*(m+1) by omega, slot_even (m+1) (by omega)]
      exact across hp

end BinaryHan.Two
