import Balance
set_option autoImplicit false
namespace Trip.A488
def dot (u v : P) : Int :=
  (u.1:Int)*v.2 + (u.2:Int)*v.1 - (u.2:Int)*v.2
theorem symmDot (u v : P) : dot u v = dot v u := by unfold dot; grind
theorem dotD (u v : P) : dot (D u) v = dot u (D v) := by
  simp [dot,D,A,B]; grind
theorem dotX (u v : P) : dot (X u) v = dot u (X v) := by
  simp [dot,X,A,B]; grind
theorem dotG (a : Nat) (u v : P) : dot (G a u) v = dot u (G a v) := by
  induction a generalizing v with
  | zero => rfl
  | succ a ih => rw [G,dotX,ih,gx]
theorem dotT (v : P) : dot v s = (T 2 v : Int) := by simp [dot,s,T,D,A,B]; omega
def two (a b : Nat) := T 2 (G b (D (G a s)))
def three (a b c : Nat) := T 2 (G c (D (G b (D (G a s)))))
theorem sym2 (a b : Nat) : two a b = two b a := by
  apply Int.ofNat_inj.mp
  unfold two
  rw [← dotT, dotG,dotD,dotG,symmDot,dotT]
theorem sym3 (a b c : Nat) : three a b c = three c b a := by
  apply Int.ofNat_inj.mp
  unfold three
  rw [← dotT,dotG,dotD,dotG,dotD,dotG,symmDot,dotT]
theorem lose4 (i : Nat) : T 4 (G (i+1) o) < two 0 i := by
  rw [← gx]
  unfold two
  refine gap (fun x y => T 4 x < T 2 y) ?_ i (X o) (D (G 0 s)) ?_ ?_
  · intro a b c d h j; simp only [T,add] at *; omega
  all_goals decide
theorem lose3 (i : Nat) : T 3 (G (4+i) o) < three 0 1 (1+i) := by
  unfold three
  rw [← gg,← gg]
  refine gap (fun x y => T 3 x < T 2 y) ?_ i (G 4 o) (G 1 (D (G 1 (D (G 0 s))))) ?_ ?_
  · intro a b c d h j; simp only [T,add] at *; omega
  all_goals decide
def Top (n m : Nat) := ∀ {j}, Norm n o j → j ≤ m
theorem better {n m k j : Nat} (h : Top n m) (hk : Norm k o j) (e : n=k) (l : m<j) : False :=
  Nat.not_le.mpr l (h (e.symm ▸ hk))
theorem skew (a b : Nat) (h : Top (4*(0+a+b)+8) (two a b)) : a ≤ b+1 := by
  cases a with
  | zero => omega
  | succ a =>
    by_cases ha : b<a
    · exact False.elim (better h (.v 0 a (b+1) o) (by omega) (left2 a b s (by decide) ha))
    · omega
theorem skew3 (a b c : Nat) (h : Top (4*(0+a+b+c)+11) (three a b c)) :
    a ≤ b ∧ b ≤ a+1 := by
  constructor
  · cases a with
    | zero => omega
    | succ a =>
      by_cases ha : b ≤ a
      · exact False.elim (better h (.w 0 a (b+1) c o) (by omega) (left3 a b c ha))
      · omega
  · cases b with
    | zero => omega
    | succ b =>
      by_cases hb : a < b
      · exact False.elim (better h (.w 0 (a+1) b c o) (by omega) (right3 a b c hb))
      · omega
inductive Shape : Nat → Nat → Prop
 | z (i : Nat) : Shape (4*i+2) (T 2 (G i o))
 | u (i : Nat) : Shape (4*i+5) (T 2 (G i s))
 | v (i : Nat) : Shape (8*i+8) (two i i)
 | v' (i : Nat) : Shape (8*i+12) (two i (i+1))
 | w (i : Nat) : Shape (12*i+11) (three i i i)
 | w' (i : Nat) : Shape (12*i+15) (three i (i+1) i)
 | w'' (i : Nat) : Shape (12*i+19) (three i (i+1) (i+1))
theorem optimal {n m : Nat} (a : Norm n o m) (h : Top n m) (hn : 16 ≤ n) : Shape n m := by
  cases a with
  | z i t _ l u =>
    rcases (show t=2 ∨ t=3 ∨ t=4 by omega) with rfl|rfl|rfl
    · exact .z i
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ i by omega)
      exact False.elim (better h (.w 0 0 1 (1+k) o) (by omega) (lose3 k))
    · cases i with
      | zero => omega
      | succ i => exact False.elim (better h (.v 0 0 i o) (by omega) (lose4 i))
  | u i j =>
    cases i with
    | zero => rw [Nat.zero_add]; exact .u j
    | succ i =>
      have l := ltT (lg j (first i))
      rw [gg j (i+1)] at l
      exact False.elim (better h (.u 0 (i+1+j) o) (by omega) l)
  | v i j k =>
    cases i with
    | succ i =>
      have l := ltT (lg k (ld (lg j (first i))))
      rw [gg j (i+1)] at l
      exact False.elim (better h (.v 0 (i+1+j) k o) (by omega) l)
    | zero =>
      change Top _ (two j k) at h
      have l := skew j k h
      have r := skew k j (by rw [sym2 k j, show 4*(0+k+j)+8=4*(0+j+k)+8 by omega]; exact h)
      change Shape _ (two j k)
      rcases (show k=j ∨ k=j+1 ∨ j=k+1 by omega) with e|e|e
      · subst k; rw [show 4*(0+j+j)+8=8*j+8 by omega]; exact .v j
      · subst k; rw [show 4*(0+j+(j+1))+8=8*j+12 by omega]; exact .v' j
      · subst j; rw [sym2,show 4*(0+(k+1)+k)+8=8*k+12 by omega]; exact .v' k
  | w i j k l =>
    cases i with
    | succ i =>
      have b := ltT (lg l (ld (lg k (ld (lg j (first i))))))
      rw [gg j (i+1)] at b
      exact False.elim (better h (.w 0 (i+1+j) k l o) (by omega) b)
    | zero =>
      change Top _ (three j k l) at h
      have a := skew3 j k l h
      have b := skew3 l k j (by rw [sym3 l k j,show 4*(0+l+k+j)+11=4*(0+j+k+l)+11 by omega]; exact h)
      change Shape _ (three j k l)
      rcases (show (k=j ∧ l=j) ∨ (k=j+1 ∧ l=j) ∨ (k=j+1 ∧ l=j+1) ∨ (k=l+1 ∧ j=l+1)
        by omega) with ⟨d,e⟩|⟨d,e⟩|⟨d,e⟩|⟨d,e⟩
      · subst k; subst l; rw [show 4*(0+j+j+j)+11=12*j+11 by omega]; exact .w j
      · subst k; subst l; rw [show 4*(0+j+(j+1)+j)+11=12*j+15 by omega]; exact .w' j
      · subst k; subst l; rw [show 4*(0+j+(j+1)+(j+1))+11=12*j+19 by omega]; exact .w'' j
      · subst k; subst j; rw [sym3,show 4*(0+(l+1)+(l+1)+l)+11=12*l+19 by omega]; exact .w'' l
theorem shape (n : Nat) (hn : 16 ≤ n) : Shape n (M f n) := by
  apply optimal (normal n (by omega)) _ hn
  intro j hj
  rw [← HM]
  exact score_le (valid hj)
#print axioms shape
end Trip.A488
