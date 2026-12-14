import Std
set_option autoImplicit false
namespace Ladder

-- The growth denominator 1-4y+2y^2 also controls the
-- substitution x = y(1-2y)/(1-y).
theorem discriminant (v x : Rat) (h : (1-v)*x=v*(1-2*v)) :
    (1+x)^2-8*x=(1+x-4*v)^2 := by grind

-- Quadratic critical identity after clearing denominators, valid
-- symbolically for every rational v. No irrational root in Rat required.
theorem squareIdentity (v c : Rat) :
    (4*c-1)*(1-v)-v*(1-2*v) = 2*(v-c)^2-(1-4*c+2*c*c) := by grind

theorem pole (v w x : Rat) (h : (1-v)*x = v*(1-2*v)) :
    (w*w-4*w*v+2*v*v) =
      w*w - x + (1+x-4*w)*v := by grind

-- Deficits when children are merged, measured in vertical units.
inductive RankTree where
  | leaf
  | fork (loss : Nat) (low high : RankTree)
namespace RankTree
def slots : RankTree → List Nat
 | .leaf => []
 | .fork d a b => a.slots ++ d :: b.slots
def leaves : RankTree → Nat
 | .leaf => 1
 | .fork _ a b => a.leaves + b.leaves
def span : RankTree → Int
 | .leaf => 1
 | .fork d a b => a.span + b.span + 1 - d
def travel (l : List Nat) : Int := (l.map (fun (d : Nat) => (2 : Int) - d)).sum

theorem shape (t : RankTree) : t.slots.length + 1 = t.leaves := by
  induction t with
  | leaf => rfl
  | fork d a b ia ib => simp only [slots,List.length_append,List.length_cons,leaves]; omega

theorem displacement (t : RankTree) : travel t.slots = t.span - 1 := by
  induction t with
  | leaf => rfl
  | fork d a b ia ib =>
    simp only [travel,slots,List.map_append,List.map_cons,List.sum_append,List.sum_cons,span] at *
    omega

-- Absolute rows obtained by traversing the vertical slots.
def walk (start : Int) : List Nat → List Int
 | [] => [start]
 | d::l => start :: walk (start+2-d) l
def rows (start : Int) : RankTree → List Int
 | .leaf => [start]
 | .fork d a b => rows start a ++ rows (start + a.span + 1 - d) b

theorem cat (x : Int) (l : List Nat) (d : Nat) (r : List Nat) :
    walk x (l ++ d::r) = walk x l ++ walk (x+travel l+2-d) r := by
  induction l generalizing x with
  | nil => simp [walk,travel]
  | cons a l ih =>
    simp only [List.cons_append,walk,ih,travel,List.map_cons,List.sum_cons]
    congr 2
    <;> grind

theorem decode (x : Int) (t : RankTree) : walk x t.slots = rows x t := by
  induction t generalizing x with
  | leaf => rfl
  | fork d a b ia ib =>
    rw [slots,cat,ia,ib,rows,displacement]
    have e : x + (a.span - 1) + 2 - d = x + a.span + 1 - d := by omega
    rw [e]
end RankTree
end Ladder
