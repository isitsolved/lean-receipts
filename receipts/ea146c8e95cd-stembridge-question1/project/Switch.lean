import Natural
import Shift
namespace Orbit
noncomputable section
set_option linter.unusedVariables false
open Classical
abbrev Word := Nat → Nat
variable {s t : Board} {w v : Word} {x y z a : Nat}
def pair (a x : Nat) := x=a ∨ x=a+1
def lock (s : Board) (w : Word) (a i j : Nat) := Edge s i j ∧ w i=a+1 ∧ w j=a
def live (s : Board) (w : Word) (a i : Nat) :=
  i ∈ s ∧ pair a (w i) ∧ (∀ j, ¬lock s w a i j) ∧ ∀ j, ¬lock s w a j i
def free (s : Board) (w : Word) (a i j : Nat) :=
  Edge s i j ∧ live s w a i ∧ live s w a j
theorem lin (s : Board) (w : Word) (a : Nat) : Linear s (free s w a) :=
  ⟨fun h => ⟨h.1.1,h.1.2.1⟩,fun p q => p.1.out q.1,fun p q => p.1.inp q.1⟩
theorem flip_live (hx : live s w a x) : live s w a (mirror (free s w a) x) := by
  rcases mirCases (free s w a) x with p|⟨eq,_⟩
  · obtain ⟨l,r,k,j,f,g,c,d,e,u⟩ := p
    generalize mirror (free s w a) x = y at e u ⊢
    cases u with
    | cons h => exact h.2.1
    | nil =>
      cases e.flip with
      | cons h => exact h.2.2
      | nil => cases c; assumption
  · rwa [eq]
theorem freeMono (i j : Nat) (h : free s w a i j) : w i ≤ w j := by
  have v := h.2.1.2.2.1 j
  have p := h.2.1.2.1
  have q := h.2.2.2.1
  unfold lock at v; unfold pair at p q
  have := h.1; grind
def bk (s : Board) (a : Nat) (w : Word) (x : Nat) :=
  if live s w a x then 2*a+1-w (mirror (free s w a) x) else w x
theorem bkLive (h : live s w a x) : pair a (bk s a w x) := by
  have u := (flip_live h).2.1
  rw [bk,if_pos h]; unfold pair at *; omega
theorem bkRange (s : Board) (a : Nat) (w : Word) (x : Nat) :
    bk s a w x = w x ∨ (pair a (w x) ∧ pair a (bk s a w x)) := by
  by_cases b : live s w a x
  · exact .inr ⟨b.2.1,bkLive b⟩
  · exact .inl (if_neg b)
theorem bkLock (s : Board) (a : Nat) (w : Word) (x y : Nat) :
    lock s (bk s a w) a x y ↔ lock s w a x y := by
  constructor
  · rintro ⟨ed,c,d⟩
    have ux := bkRange s a w x
    have uy := bkRange s a w y
    have px : pair a (w x) := by unfold pair at *; omega
    have py : pair a (w y) := by unfold pair at *; omega
    by_cases h : lock s w a x y
    · exact h
    have lx : live s w a x := by
      refine ⟨ed.1,px,fun j l => h (by cases ed.out l.1; exact l),?_⟩
      intro i l
      have g : ¬live s w a x := fun v => v.2.2.2 i l
      rw [bk,if_neg g] at c
      have := l.2.2; omega
    have ly : live s w a y := by
      refine ⟨ed.2.1,py,?_,fun i l => h (by cases ed.inp l.1; exact l)⟩
      intro j l
      have g : ¬live s w a y := fun v => v.2.2.1 j l
      rw [bk,if_neg g] at d
      have := l.2.1; omega
    have := mirOrder (lin s w a) freeMono (x:=x) (y:=y) ⟨ed,lx,ly⟩
    rw [bk,if_pos lx] at c
    rw [bk,if_pos ly] at d
    omega
  · intro l
    have u : ¬live s w a x := fun v => v.2.2.1 y l
    have v : ¬live s w a y := fun t => t.2.2.2 x l
    exact ⟨l.1,(show bk s a w x=w x from if_neg u).trans l.2.1,
      (show bk s a w y=w y from if_neg v).trans l.2.2⟩
theorem bkDes (ed : Edge s x y) (a : Nat) (w : Word) :
    bk s a w x > bk s a w y ↔ w x > w y := by
  have u := bkRange s a w x
  have v := bkRange s a w y
  have t := bkLock s a w x y
  simp only [lock,ed,true_and] at t
  unfold pair at *; omega
theorem bk_live_iff (s : Board) (w : Word) (a i : Nat) :
    live s (bk s a w) a i ↔ live s w a i := by
  have h := bkRange s a w i
  simp only [live,bkLock]
  unfold pair at *; grind
theorem bkTwice (s : Board) (a : Nat) (w : Word) : bk s a (bk s a w) = w := by
  have eq : free s (bk s a w) a=free s w a := by
    funext i j; simp only [free,bk_live_iff]
  funext x
  rw [bk,eq]
  simp only [bk_live_iff]
  split
  · rename_i h
    rw [bk,if_pos (flip_live h),twice (lin s w a)]
    have := h.2.1; unfold pair at this; omega
  · exact if_neg (by assumption)
end
end Orbit
