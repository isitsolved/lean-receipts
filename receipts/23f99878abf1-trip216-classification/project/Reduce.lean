import Blocks
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
namespace Trip.A488
def add (v w : P) : P := (v.1+w.1,v.2+w.2)
def R (v w : P) := T 1 v ≤ T 1 w ∧ T 4 v ≤ T 4 w
def Q (v : P) : P := (2*v.1+v.2,2*v.1)
def G : Nat → P → P
 | 0,v => v
 | i+1,v => X (G i v)
theorem gx (i : Nat) (v : P) : G i (X v) = G (i+1) v := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg X ih
theorem gg (i j : Nat) (v : P) : G i (G j v) = G (j+i) v := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg X ih
theorem gc (i : Nat) {v : P} (h : cone v) : cone (G i v) := by
  cases i with
  | zero => exact h
  | succ i => exact cx _
theorem ga (i : Nat) (v w : P) : G i (add v w) = add (G i v) (G i w) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [G,ih]; simp only [G,X,A,B,add]; apply Prod.ext <;> simp <;> omega
theorem da (v w : P) : D (add v w) = add (D v) (D w) := by
  simp only [D,A,B,add]; apply Prod.ext <;> simp <;> omega
theorem ra {a b c d : P} (h : R a b) (j : R c d) : R (add a c) (add b d) := by
  simp only [R,T,add] at *; omega
theorem rd {v w : P} (h : R v w) : R (D v) (D w) := by
  simp only [R,T,D,A,B] at *; omega
theorem rx {v w : P} (h : R v w) : R (X v) (X w) := by
  simp only [R,T,X,A,B] at *; omega
theorem rg (i : Nat) {v w : P} (h : R v w) : R (G i v) (G i w) := by
  induction i with
  | zero => exact h
  | succ i ih => exact rx ih
theorem gap (r : P → P → Prop)
    (lin : ∀ a b c d, r a b → r c d → r (add a c) (add b d))
    (i : Nat) (v w : P) (h : r v w) (j : r (Q v) (Q w)) : r (G i v) (G i w) := by
  have x (a : P) : X a = add a (Q a) := by
    simp only [X,A,B,add,Q]; apply Prod.ext <;> simp <;> omega
  have y (a : P) : Q (X a) = add (Q a) (add (X a) (X a)) := by
    simp only [X,A,B,add,Q]; apply Prod.ext <;> simp <;> omega
  suffices r (G i v) (G i w) ∧ r (Q (G i v)) (Q (G i w)) from this.1
  induction i with
  | zero => exact ⟨h,j⟩
  | succ i ih =>
    have H : r (X (G i v)) (X (G i w)) := by rw [x,x]; exact lin _ _ _ _ ih.1 ih.2
    refine ⟨H,?_⟩
    simp only [G,y]
    exact lin _ _ _ _ ih.2 (lin _ _ _ _ H H)
theorem ed (i : Nat) (v : P) (h : cone v) :
    R (D (G i (E v))) (G i (G 2 v)) := by
  apply gap (fun x y => R (D x) y)
  · intro a b c d h j; rw [da]; exact ra h j
  all_goals simp only [cone,R,T,G,Q,X,E,D,A,B] at *; omega
theorem endD3 (i : Nat) (v : P) (h : cone v) :
    T 3 (G i (D v)) ≤ T 2 (G i (X v)) := by
  apply gap (fun x y => T 3 x ≤ T 2 y)
  · intro a b c d ha hb; simp only [T,add] at *; omega
  all_goals simp only [cone,T,Q,X,E,D,A,B] at *; omega
theorem endD4 (i : Nat) (v : P) (h : cone v) :
    T 4 (G i (D v)) ≤ T 3 (G i (X v)) := by
  apply gap (fun x y => T 4 x ≤ T 3 y)
  · intro a b c d ha hb; simp only [T,add] at *; omega
  all_goals simp only [cone,T,Q,X,E,D,A,B] at *; omega
theorem endE2 (i : Nat) (v : P) (h : cone v) :
    T 2 (G i (E v)) ≤ T 3 (G i (X v)) := by
  apply gap (fun x y => T 2 x ≤ T 3 y)
  · intro a b c d ha hb; simp only [T,add] at *; omega
  all_goals simp only [cone,T,Q,X,E,D,A,B] at *; omega
theorem endE3 (i : Nat) (v : P) (h : cone v) :
    T 3 (G i (E v)) ≤ T 2 (G i (D (D v))) := by
  apply gap (fun x y => T 3 x ≤ T 2 y)
  · intro a b c d ha hb; simp only [T,add] at *; omega
  all_goals simp only [cone,T,Q,X,E,D,A,B] at *; omega
theorem endE4 (i : Nat) (v : P) (h : cone v) :
    T 4 (G i (E v)) ≤ T 3 (G i (D (D v))) := by
  apply gap (fun x y => T 4 x ≤ T 3 y)
  · intro a b c d ha hb; simp only [T,add] at *; omega
  all_goals simp only [cone,T,Q,X,E,D,A,B] at *; omega
theorem qa (v w : P) : Q (add v w) = add (Q v) (Q w) := by
  simp only [Q,add]; apply Prod.ext <;> simp <;> omega
theorem four (i j k : Nat) (v : P) (h : cone v) :
    R (D (G k (D (G j (D (G i (D v))))))) (G k (G j (G i (G 3 v)))) := by
  apply gap (fun x y => R (D x) y)
  · intro a b c d ha hb; rw [da]; exact ra ha hb
  · refine gap (fun x y => R (D (D x)) y) ?_ j (D (G i (D v))) (G i (G 3 v)) ?_ ?_
    · intro a b c d ha hb; simp only [qa,da]; exact ra ha hb
    · refine gap (fun x y => R (D (D (D x))) y) ?_ i (D v) (G 3 v) ?_ ?_
      · intro a b c d ha hb; simp only [qa,da]; exact ra ha hb
      all_goals simp only [R,cone,T,Q,G,X,D,A,B] at *; omega
    · refine gap (fun x y => R (D (D (Q (D x)))) (Q y)) ?_ i (D v) (G 3 v) ?_ ?_
      · intro a b c d ha hb; simp only [qa,da]; exact ra ha hb
      all_goals simp only [R,cone,T,Q,G,X,D,A,B] at *; omega
  · refine gap (fun x y => R (D (Q (D x))) (Q y)) ?_ j (D (G i (D v))) (G i (G 3 v)) ?_ ?_
    · intro a b c d ha hb; simp only [qa,da]; exact ra ha hb
    · refine gap (fun x y => R (D (Q (D (D x)))) (Q y)) ?_ i (D v) (G 3 v) ?_ ?_
      · intro a b c d ha hb; simp only [qa,da]; exact ra ha hb
      all_goals simp only [R,cone,T,Q,G,X,D,A,B] at *; omega
    · refine gap (fun x y => R (D (Q (D (Q (D x))))) (Q (Q y))) ?_ i (D v) (G 3 v) ?_ ?_
      · intro a b c d ha hb; simp only [qa,da]; exact ra ha hb
      all_goals simp only [R,cone,T,Q,G,X,D,A,B] at *; omega
#print axioms four
end Trip.A488
