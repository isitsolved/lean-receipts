import HobbsExact.Rows

/-! Signed affine expressions with an independently interpreted integer
semantics. Compilation into packed certificate rows preserves inequalities. -/
namespace Hobbs.Expressions
open HobbsExact.Certificate

inductive Expr where
  | var : Nat → Expr
  | num : Nat → Expr
  | plus : Expr → Expr → Expr
  | minus : Expr → Expr
  | scale : Nat → Expr → Expr
deriving Repr

instance : Add Expr := ⟨Expr.plus⟩
instance : Neg Expr := ⟨Expr.minus⟩
instance : Sub Expr := ⟨fun a b => a + -b⟩
instance (n : Nat) : OfNat Expr n := ⟨Expr.num n⟩

def Expr.eval (x : Nat → Int) : Expr → Int
  | .var i => x i
  | .num k => k
  | .plus a b => a.eval x + b.eval x
  | .minus a => -(a.eval x)
  | .scale k a => k * a.eval x

def Expr.sum : List Expr → Expr
  | [] => 0
  | a :: t => a + Expr.sum t

def Expr.row (n : Nat) : Expr → Row
  | .var i => ⟨if i < n then base^(n-1-i) else 0,0,0,0,1⟩
  | .num k => ⟨0,0,k,0,0⟩
  | .plus a b => axpy 1 (a.row n) (b.row n)
  | .minus a => let r := a.row n; ⟨r.neg,r.pos,r.b,r.a,r.width⟩
  | .scale k a => axpy k (a.row n) zeroRow

def UnitAt (i j : Nat) : Nat := if i = j then 1 else 0

theorem unit_pack (i n : Nat) : pack n (UnitAt i) = if i < n then base^(n-1-i) else 0 := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,ih]
    rcases (show i < n ∨ i = n ∨ n < i by omega) with h|h|h
    · rw [if_pos h,if_pos (by omega),show n+1-1-i=n-1-i+1 by omega,Nat.pow_succ]
      simp [UnitAt,(show i ≠ n by omega),Nat.mul_comm]
    · subst i
      simp [UnitAt]
    · simp [UnitAt,(show i ≠ n by omega),(show ¬ i < n by omega),(show ¬ i < n + 1 by omega)]

def Bounded (n : Nat) (x : Nat → Int) := ∀ i, n ≤ i → x i = 0

theorem unit_dot (i n : Nat) (x : Nat → Int) :
    dot n (UnitAt i) x = if i < n then x i else 0 := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [dot,ih]
    rcases (show i < n ∨ i = n ∨ n < i by omega) with h|h|h
    · simp [UnitAt,(show i ≠ n by omega),h,Nat.lt_succ_of_lt h]
    · subst i
      simp [UnitAt]
    · simp [UnitAt,(show i ≠ n by omega),(show ¬ i < n by omega),(show ¬ i < n + 1 by omega)]

def Represents (n : Nat) (x : Nat → Int) (r : Row) (v : Int) :=
  ∃ f g, pack n f = r.pos ∧ pack n g = r.neg ∧ Small n f r.width ∧ Small n g r.width ∧
    dot n f x + r.a - (dot n g x + r.b) = v

variable {n : Nat} {x : Nat → Int} {r s : Row} {u v : Int}

theorem Represents.add (k : Nat) (a : Represents n x r u) (b : Represents n x s v) :
    Represents n x (axpy k r s) (k*u+v) := by
  obtain ⟨f,g,fp,gn,fs,gs,h⟩ := a
  obtain ⟨p,q,pp,qn,ps,qs,t⟩ := b
  refine ⟨fun i => k*f i+p i,fun i => k*g i+q i,?_,?_,?_,?_,?_⟩
  · rw [pack_sum,fp,pp]; rfl
  · rw [pack_sum,gn,qn]; rfl
  · exact fun i hi => Nat.add_le_add (Nat.mul_le_mul_left k (fs i hi)) (ps i hi)
  · exact fun i hi => Nat.add_le_add (Nat.mul_le_mul_left k (gs i hi)) (qs i hi)
  · rw [← h,← t]
    simp only [dot_sum,axpy,Int.natCast_add,Int.natCast_mul,Int.mul_sub,Int.mul_add]
    omega

theorem Expr.rep (bd : Bounded n x) (e : Expr) : Represents n x (e.row n) (e.eval x) := by
  induction e with
  | var i =>
    refine ⟨UnitAt i,fun _ => 0,unit_pack ..,pack_zero n,?_,fun _ _ => Nat.zero_le _,?_⟩
    · intro j _
      simp only [UnitAt,row]
      split <;> omega
    · rw [unit_dot,dot_zero]
      simp only [row,eval,Int.natCast_zero,Int.add_zero,Int.sub_zero]
      split
      · rfl
      · exact (bd _ (by omega)).symm
  | num m =>
    exact ⟨fun _ => 0,fun _ => 0,pack_zero n,pack_zero n,fun _ _ => Nat.zero_le _,
      fun _ _ => Nat.zero_le _,by simp [row,eval,dot_zero]⟩
  | plus a b ha hb => simpa [row,eval] using Represents.add 1 ha hb
  | minus a ih =>
    obtain ⟨f,g,fp,gn,fs,gs,h⟩ := ih
    exact ⟨g,f,gn,fp,gs,fs,by simp only [row,eval,← h]; omega⟩
  | scale k a ih =>
    have z : Represents n x zeroRow 0 :=
      ⟨fun _ => 0,fun _ => 0,pack_zero n,pack_zero n,fun _ _ => Nat.zero_le _,
        fun _ _ => Nat.zero_le _,by simp [zeroRow,dot_zero]⟩
    simpa [row,eval] using Represents.add k ih z

theorem Expr.holds (bd : Bounded n x) {e : Expr} (h : e.eval x ≤ 0) :
    (e.row n).Holds n x := by
  obtain ⟨f,g,a,b,c,d,t⟩ := e.rep bd
  exact ⟨f,g,a,b,c,d,by omega⟩

end Hobbs.Expressions
