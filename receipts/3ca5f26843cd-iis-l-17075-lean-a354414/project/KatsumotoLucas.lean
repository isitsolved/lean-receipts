import KatsumotoStrip

namespace Katsumoto

/-- The sequence with initial terms `a,b`, governed by the Fibonacci recurrence. -/
def lucas (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => b
  | j+2 => lucas a b j + lucas a b (j+1)

/-- Some term of an admissible Lucas sequence is `x`. -/
def Occurs (n x : ℕ) : Prop :=
  ∃ a b : ℕ, 0 < b ∧ b ≤ a ∧ a ≤ n ∧ ∃ j, lucas a b j = x

private theorem lucas_succ (a b : ℕ) : ∀ j,
    lucas a b (j+1) = Nat.fib j*a+Nat.fib (j+1)*b
  | 0 => by simp [lucas]
  | 1 => by simp [lucas, Nat.fib]
  | j+2 => by
    change lucas a b (j+1)+lucas a b (j+1+1)=_
    rw [lucas_succ a b j, lucas_succ a b (j+1)]
    have h2 := @Nat.fib_add_two j
    have h3 := @Nat.fib_add_two (j+1)
    change _ = Nat.fib (j+2)*a+Nat.fib (j+1+2)*b
    rw [h3,h2]
    ring

theorem occurs_iff_reached {n x : ℕ} : Occurs n x ↔ Reached n x := by
  constructor
  · rintro ⟨a,b,hb,hba,han,j,rfl⟩
    cases j with
    | zero => exact ⟨0,a,a,by omega,le_rfl,han,by simp [lucas]⟩
    | succ j => exact ⟨j,a,b,hb,hba,han,lucas_succ a b j⟩
  · rintro ⟨j,a,b,hb,hba,han,rfl⟩
    exact ⟨a,b,hb,hba,han,j+1,lucas_succ a b j⟩

noncomputable def leastMissing (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ x, 0 < x ∧ ¬ Occurs n x then Nat.find h else 0

theorem leastMissing_eq {n m : ℕ} (hm : 0 < m) (hmiss : ¬ Reached n m)
    (hall : ∀ x, 0 < x → x < m → Reached n x) : leastMissing n = m := by
  classical
  have h : ∃ x, 0 < x ∧ ¬ Occurs n x := ⟨m,hm,fun h => hmiss (occurs_iff_reached.mp h)⟩
  unfold leastMissing
  rw [dif_pos h]
  refine le_antisymm (Nat.find_min' _ ⟨hm,fun h => hmiss (occurs_iff_reached.mp h)⟩) ?_
  by_contra! hlt
  exact (Nat.find_spec h).2 (occurs_iff_reached.mpr (hall _ (Nat.find_spec h).1 hlt))

theorem leastMissing_zero : leastMissing 0 = 1 := by
  apply leastMissing_eq (by decide)
  · rintro ⟨j,a,b,hb,hba,han,_⟩
    omega
  · omega

theorem leastMissing_one : leastMissing 1 = 4 := by
  apply leastMissing_eq (by decide)
  · intro hr
    obtain ⟨s,t,he⟩ := (strip (n:=1) (x:=4) (l:=4) (by decide) (by decide) (by decide)).mp hr
    norm_num [Nat.fib] at he
    omega
  · intro x h1 h2
    interval_cases x
    · exact ⟨0,1,1,by decide,le_rfl,le_rfl,by decide⟩
    · exact ⟨1,1,1,by decide,le_rfl,le_rfl,by decide⟩
    · exact ⟨2,1,1,by decide,le_rfl,le_rfl,by decide⟩

end Katsumoto
