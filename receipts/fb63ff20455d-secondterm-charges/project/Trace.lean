import Std
set_option autoImplicit false
namespace Ladder

-- A trace letter gives horizontal and vertical side.
abbrev Step := Bool × Bool
def allowed (a b : Step) : Bool := !(a.1 && !b.1 && (a.2 != b.2))
def alphabet : List Step := [(false,false),(false,true),(true,false),(true,true)]
def tails : Nat → Step → Nat
 | 0, _ => 1
 | n+1, a => ((alphabet.map (fun b => if allowed a b then tails n b else 0))).sum

def pop : Nat → Nat × Nat
 | 0 => (1,1)
 | n+1 => let (l,r) := pop n
          (2*l+2*r,l+2*r)

theorem states (n : Nat) (a : Step) :
    tails n a = if a.1 then (pop n).2 else (pop n).1 := by
  induction n generalizing a with
  | zero => cases a with | mk x y => cases x <;> rfl
  | succ n ih =>
    obtain ⟨x,y⟩ := a
    cases x <;> cases y <;>
      simp only [tails,alphabet,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        ih,allowed,pop] <;> simp <;> omega

theorem recurrence (n : Nat) :
    (pop (n+2)).1 + 2*(pop n).1 = 4*(pop (n+1)).1 := by
  simp only [pop]; omega

-- If (a,b) represents a+b sqrt(2), then jump n represents (2+sqrt(2))^n.
def jump : Nat → Nat × Nat
 | 0 => (1,0)
 | n+1 => let (a,b) := jump n
          (2*a+2*b,a+2*b)

theorem growth (n : Nat) :
    (pop n).1 = (jump n).1 + 2*(jump n).2 ∧
    (pop n).2 = (jump n).1 + (jump n).2 := by
  induction n with
  | zero => simp [pop,jump]
  | succ n h => simp only [pop,jump]; omega

def GoodGaps : List Nat → Prop
 | [] => True
 | [d] => d = 1 ∨ d = 2
 | d::e::l => (d = 1 ∨ d = 2) ∧ 3 ≤ d + e ∧ GoodGaps (e::l)

theorem delayed (d e : Nat) (l : List Nat) (h : GoodGaps (d::e::l)) :
    2 < (d::e::l).sum := by
  simp only [GoodGaps] at h
  simp only [List.sum_cons]
  omega

-- One release on every odd use of each vertical side.
def opportunities : List Bool → Bool → Bool → Nat
 | [],_,_ => 0
 | false::l,a,b => (if a then 1 else 0) + opportunities l (!a) b
 | true::l,a,b => (if b then 1 else 0) + opportunities l a (!b)

theorem budget (l : List Bool) (a b : Bool) :
    2*opportunities l a b + (if a then 0 else 1) + (if b then 0 else 1) ≥ l.length := by
  induction l generalizing a b with
  | nil => simp
  | cons s l ih =>
    cases s <;> cases a <;> cases b <;>
      simp [opportunities] <;>
      have t := ih false true <;> have t' := ih true false <;>
      have u := ih false false <;> have u' := ih true true <;>
      simp at t t' u u' <;> omega

-- The cost of the first letter in each nonempty filling run telescopes.
def prodFrom (a : Nat) : List Nat → Nat
 | [] => 1
 | j::l => a * prodFrom j l

theorem delimiter (a : Nat) (xs : List Nat) :
    prodFrom a xs * (xs.getLast?.getD a) = a * xs.prod := by
  induction xs generalizing a with
  | nil => simp [prodFrom]
  | cons j l ih =>
    have p := ih j
    cases l with
    | nil => simp [prodFrom]
    | cons k t =>
      have e : (k::t).getLast? ≠ none := by simp
      simp only [List.getLast?_cons_cons,List.prod_cons] at *
      obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp e
      rw [hz] at p
      rw [prodFrom, Nat.mul_assoc,hz]
      exact congrArg (a * ·) p
end Ladder
