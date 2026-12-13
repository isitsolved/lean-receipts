import Certificate
import Seed
import Window50
set_option autoImplicit false
namespace Trip.A486
def prepend (i : Start) (c : Code) : Code := (c.1,i::c.2.1,c.2.2)
theorem safeNext (i : Start) {n m : Nat} {u : Frame}
    (hs : Safe n u m) (hn : 61 ≤ n) : Safe (n-(P i).length) (shift i u) m := by
  intro c e
  have b : (P i).length ≤ 18 := by cases i <;> decide
  have h : weight (terminal (prepend i c)) = n := by
    simp only [weight,terminal,prepend,route,List.length_append] at e ⊢
    omega
  have H := hs _ h
  simp only [hit,terminal,prepend,route,run_cat,shift] at H ⊢
  exact H
theorem enough (n : Nat) (u : Frame) (m : Nat) (hu : Valid u) (hn : 43 ≤ n)
    (hs : Safe n u m) : joint n u ≤ m := by
  induction n using Nat.strongRecOn generalizing u with
  | ind n ih =>
    by_cases h : 61 ≤ n
    · rw [recurrence n u hu h]
      have H (i : Start) : joint (n-(P i).length) (shift i u) ≤ m := by
        have b : 10 ≤ (P i).length ∧ (P i).length ≤ 18 := by cases i <;> decide
        exact ih _ (by omega) _ (shift_ok _ hu) (by omega) (safeNext i hs h)
      exact Nat.max_le.mpr ⟨H .z,Nat.max_le.mpr ⟨H .a,H .b⟩⟩
    · exact Finite.bounded n u m hu hn (by omega) hs

theorem upperWord (n : Nat) (u : Frame) : Safe n u (joint n u) := by
  intro c h
  let p := terminal c
  have e : age p.1 + p.2.length = n := h
  have a := prefix_le p.2 (u p.1) 0
  rw [show 0+p.2.length=n-age p.1 by omega] at a
  exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans a (member _ _ _))
theorem characterization (n m : Nat) (hn : 43 ≤ n) :
    M f (n+10) ≤ m ↔ Safe n seed m := by
  rw [start n (by omega)]
  exact ⟨fun h c hc => Nat.le_trans (upperWord _ _ c hc) h, enough _ _ _ seed_ok hn⟩

-- A self-contained, terminating recurrence. The initial window has constant size.
def solve (n : Nat) (u : Frame) : Nat :=
  if _ : n < 61 then joint n u
  else max (solve (n-10) (shift .z u))
    (max (solve (n-14) (shift .a u)) (solve (n-18) (shift .b u)))
termination_by n
decreasing_by all_goals omega
theorem solve_ok (n : Nat) (u : Frame) (hu : Valid u) : solve n u = joint n u := by
  induction n using Nat.strongRecOn generalizing u with
  | ind n ih =>
    rw [solve]
    split
    · rfl
    · rw [ih (n-10) (by omega) _ (shift_ok _ hu), ih (n-14) (by omega) _ (shift_ok _ hu),
          ih (n-18) (by omega) _ (shift_ok _ hu)]
      exact (recurrence _ _ hu (by omega)).symm
theorem recTail (n : Nat) (hn : 39 ≤ n) : M f n = solve (n-10) seed := by
  rw [solve_ok _ _ seed_ok,← start _ (by omega),Nat.sub_add_cancel (by omega)]
#print axioms characterization
#print axioms recTail
end Trip.A486
