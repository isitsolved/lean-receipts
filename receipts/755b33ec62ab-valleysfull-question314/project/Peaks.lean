import Std
set_option autoImplicit false
namespace MW
/-- Each pair (a,b) is one peak U^(a+1) D^(b+1). -/
abbrev Path := List (Nat × Nat)
def up : Path → Nat
 | [] => 0
 | (a,_)::p => a+1+up p

/-- All valleys stay nonnegative. The prescribed end height is e. -/
def Walk (e : Nat) : Nat → Path → Prop
 | h, [] => h=e
 | h, (a,b)::p => b ≤ h+a ∧ Walk e (h+a-b) p

def Good (n : Nat) (p : Path) := p ≠ [] ∧ up p = n ∧ Walk 0 0 p
def units : Path → Nat
 | [] => 0
 | (a,b)::p => min a b + 1 + units p
def val (p : Path) := p.length - 1
def mu (p : Path) := units p - 1

/-- A new valley can be inserted by splitting a peak into two positive
    peaks whose total rise and fall are unchanged. -/
inductive Split (h : Nat) (a b : Nat) : Prop where
 | cut (u d v f : Nat) : 0 < u → 0 < d → 0 < v → 0 < f →
     u+v=a+1 → d+f=b+1 → d ≤ h+u → Split h a b

def Maximal : Nat → Path → Prop
 | _, [] => True
 | h, (a,b)::p => ¬ Split h a b ∧ Maximal (h+a-b) p

def Tight : Path → Prop
 | [] => True
 | (a,b)::p => (a=0 ∨ b=0) ∧ Tight p

theorem maximal_iff (p : Path) (h : Nat) : Maximal h p ↔ Tight p := by
  induction p generalizing h with
  | nil => simp [Maximal,Tight]
  | cons x p ih =>
    obtain ⟨a,b⟩ := x
    rw [Maximal,Tight,ih]
    apply and_congr_left
    intro _
    constructor
    · intro t
      by_cases s : a=0 ∨ b=0
      · exact s
      exact False.elim (t (.cut 1 1 a b (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)))
    · intro s u
      cases u
      omega

/-- A successive valley follows UD, including the first peak,
    provided there is a following peak. -/
def suc : Path → Nat
 | [] => 0
 | (a,b)::p => (if a=0 ∧ b=0 ∧ p≠[] then 1 else 0) + suc p

theorem bounds (p : Path) : p.length ≤ units p ∧ units p ≤ up p ∧ suc p ≤ val p := by
  induction p with
  | nil => simp [units,up,val,suc]
  | cons x p ih =>
    obtain ⟨a,b⟩ := x
    simp only [units,up,List.length_cons,suc,val] at *
    split
    · rename_i g
      have := List.length_pos_iff.mpr g.2.2
      omega
    · omega

/-- Expand and flag. One flag per eligible valley in left-to-right order. -/
def push (a b : Nat) (p : Path) (s : List Bool) :=
  if a=0 ∧ b=0 ∧ p≠[] then false::s else s

def expand : Path → Path
 | [] => []
 | (a+1,b+1)::p => (0,0)::expand ((a,b)::p)
 | (a,b)::p => (a,b)::expand p
termination_by p => up p
decreasing_by all_goals simp [up]; all_goals omega

def marks : Path → List Bool
 | [] => []
 | (a+1,b+1)::p => true::marks ((a,b)::p)
 | (a,b)::p => push a b p (marks p)
termination_by p => up p
decreasing_by all_goals simp [up]; all_goals omega

def inc : Path → Path
 | [] => []
 | (a,b)::p => (a+1,b+1)::p

def glue : Path → List Bool → Path
 | [], _ => []
 | (a,b)::q, s =>
   if a=0 ∧ b=0 ∧ q≠[] then
     if s.headD false then inc (glue q s.tail)
     else (0,0)::glue q s.tail
   else (a,b)::glue q s

def wt : List Bool → Nat
 | [] => 0
 | b::s => (if b then 1 else 0) + wt s

theorem wt_le (s : List Bool) : wt s ≤ s.length := by
  induction s with
  | nil => simp [wt]
  | cons b s ih => cases b <;> simp [wt] <;> omega
end MW
