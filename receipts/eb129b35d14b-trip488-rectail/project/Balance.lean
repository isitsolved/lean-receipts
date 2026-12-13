import Normal
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Trip.A488
def lt (u v : P) := u.1 ≤ v.1 ∧ u.2 ≤ v.2 ∧ u.1+u.2 < v.1+v.2
theorem ld {u v : P} (h : lt u v) : lt (D u) (D v) := by
  simp only [lt,D,A,B] at *; omega
theorem lg (i : Nat) {u v : P} (h : lt u v) : lt (G i u) (G i v) := by
  induction i with
  | zero => exact h
  | succ i ih => change lt (X _) (X _); simp only [lt,X,A,B] at *; omega
theorem ltT {u v : P} (h : lt u v) : T 2 u < T 2 v := by
  simp only [T,lt] at *; omega
abbrev o : P := (1,1)
abbrev s : P := D o
theorem first (i : Nat) : lt (D (G (i+1) o)) (G (i+1) s) := by
  rw [G,G]
  refine gap (fun x y => lt (D (X x)) (X y)) ?_ i o s ?_ ?_
  · intro a b c d h j; simp only [lt,D,X,A,B,add] at *; omega
  all_goals unfold lt; decide
def L (a b : Nat) (v : P) := G b (D (G (a+1) v))
def U (a b : Nat) (v : P) := G (b+1) (D (G a v))
def Linear (F : P → Nat) := ∀ v w, F (add v w) = F v + F w
theorem tlin : Linear (T 2) := by intro v w; simp only [T,add]; omega
theorem tglin (c : Nat) : Linear (fun v => T 2 (G c (D v))) := by
  intro v w; simp only [da,ga,tlin _ _]
theorem balance (F : P → Nat) (hf : Linear F) (a b : Nat) (v : P) :
    F (L a b v) < F (U a b v) ↔
      F (L (a+1) (b+1) v) < F (U (a+1) (b+1) v) := by
  have id (w : P) : add (D (X w)) (X (X (D (X w)))) =
      add (X (D w)) (X (D (X (X w)))) := by
    simp only [add,D,X,A,B]; apply Prod.ext <;> simp <;> omega
  have hh := congrArg (fun z => F (G b z)) (id (G a v))
  simp only [ga,hf _ _,gx] at hh
  unfold L U
  simp only [G] at hh ⊢
  omega
theorem revbal (F : P → Nat) (hf : Linear F) (a b : Nat) (v : P) :
    F (U a b v) < F (L a b v) ↔
      F (U (a+1) (b+1) v) < F (L (a+1) (b+1) v) := by
  have id (w : P) : add (D (X w)) (X (X (D (X w)))) =
      add (X (D w)) (X (D (X (X w)))) := by
    simp only [add,D,X,A,B]; apply Prod.ext <;> simp <;> omega
  have hh := congrArg (fun z => F (G b z)) (id (G a v))
  simp only [ga,hf _ _,gx] at hh
  unfold L U
  simp only [G] at hh ⊢
  omega
theorem pos (a : Nat) (v : P) (h : 0 < v.2) : 0 < (G a v).2 := by
  induction a with
  | zero => exact h
  | succ a ih => simp only [G,X,A,B]; omega
theorem left2 (a b : Nat) (v : P) (h : 0 < v.2) (hab : b < a) :
    T 2 (L a b v) < T 2 (U a b v) := by
  induction b generalizing a with
  | zero =>
    cases a with
    | zero => omega
    | succ a =>
      have hh := pos a v h
      simp only [L,U,G,X,D,A,B,T]; omega
  | succ b ih =>
    cases a with
    | zero => omega
    | succ a => exact (balance _ tlin _ _ _).mp (ih a (by omega))
theorem right2 (a b : Nat) (v : P) (h : 0 < v.2) (hv : 3*v.2 ≤ 2*v.1)
    (hab : a < b) : T 2 (U a b v) < T 2 (L a b v) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => omega
    | succ b =>
      apply ltT
      unfold L U
      rw [← gx (b+1),← gx b,← gx b]
      apply lg
      simp only [G,lt,X,D,A,B]; omega
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b => exact (revbal _ tlin _ _ _).mp (ih b (by omega))
theorem rightEq (a : Nat) (v : P) (hv : 3*v.2 < 2*v.1) :
    T 2 (U a a v) < T 2 (L a a v) := by
  induction a with
  | zero => simp only [U,L,G,T,D,X,A,B]; omega
  | succ a ih => exact (revbal _ tlin _ _ _).mp ih
theorem left3 (a b c : Nat) (hab : b ≤ a) :
    T 2 (G c (D (L a b s))) < T 2 (G c (D (U a b s))) := by
  induction b generalizing a with
  | zero =>
    apply ltT; apply lg
    cases a with
    | zero => unfold lt; decide
    | succ a =>
      have h := pos a s (by decide)
      simp only [lt,L,U,G,D,X,A,B] at *; omega
  | succ b ih =>
    cases a with
    | zero => omega
    | succ a => exact (balance _ (tglin c) _ _ _).mp (ih a (by omega))
theorem right3 (a b c : Nat) (hab : a < b) :
    T 2 (G c (D (U a b s))) < T 2 (G c (D (L a b s))) := by
  induction a generalizing b with
  | zero =>
    apply ltT; apply lg; apply ld
    cases b with
    | zero => omega
    | succ b =>
      unfold U L
      rw [← gx (b+1),← gx b,← gx b]
      apply lg
      unfold lt; decide
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b => exact (revbal _ (tglin c) _ _ _).mp (ih b (by omega))
#print axioms right3
end Trip.A488
