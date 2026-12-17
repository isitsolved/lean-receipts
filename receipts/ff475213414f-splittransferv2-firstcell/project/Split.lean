import Cells
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace SplitCells
open JointLift
universe u v w t
variable {X : Type u} {I : Type v} {J : Type w}
variable [Zero X] [Sub X]

def lhs (a b : I → J) (i : I × Bool) :=
  if i.2 then [a i.1,b i.1] else [a i.1]
def rhs (b s : I → J) (i : I × Bool) :=
  if i.2 then [s i.1,s i.1] else [b i.1]

def err (A : J → EndSub X) (a b s : I → J) (i : I × Bool) :=
  gap (word A (lhs a b i)) (word A (rhs b s i))

/-- Each ordered pair of split operators is listed in both orders.
The scalar with the desired square is the third label. -/
theorem transfer
    (xs : List X) (all : ∀ x, x∈xs)
    (diff : ∀ a b : X, a-b=0 ↔ a=b)
    (flip : ∀ a b : X, a-b=b-a)
    (sw : ∀ a b c d : X, (a-b)-(c-d)=(a-c)-(b-d))
    (A : J → EndSub X)
    (comm : ∀ i j x, (A i).act ((A j).act x) = (A j).act ((A i).act x))
    (a b s : I → J)
    (Y : Nat → Type t) [∀ j, Zero (Y j)] [∀ j, Sub (Y j)]
    (minus : ∀ j (y : Y j), y-0=y)
    (E : ∀ j, (I × Bool) → Y j → Y j)
    (zero : ∀ j i, E j i 0 = 0)
    (π : ∀ j, X → Y j)
    (map : ∀ j x y, π j (x-y) = π j x - π j y)
    (z : ∀ j, π j 0=0)
    (compat : ∀ j i x, π j (err A a b s i x)=E j i (π j x))
    (res : ∀ j, Y (j+1) → Y j)
    (rz : ∀ j, res j 0=0)
    (nat : ∀ j i v, res j (E (j+1) i v) = E j i (res j v))
    (start : ∀ y, ∃ x, π 0 x=y)
    (exactness : ∀ j v, res j v=0 → ∃ x, π (j+1) x=v)
    (N : Nat) (v : Y N) (nz : v≠0) (eigen : ∀ i, E N i v=0) :
    ∃ x : X, x≠0 ∧ ∀ i, (A (a i)).act x=(A (s i)).act x := by
  have add (i : I × Bool) (x y : X) :
      err A a b s i (x-y)=err A a b s i x-err A a b s i y := by
    unfold err gap
    rw [EndSub.sub,EndSub.sub,sw]
  have cc (i j : I × Bool) (x : X) :
      err A a b s i (err A a b s j x)=err A a b s j (err A a b s i x) :=
    commute_gap _ _ _ _ sw (commute A comm _ _) (commute A comm _ _)
      (commute A comm _ _) (commute A comm _ _) x
  obtain ⟨w,nw,hw⟩ := firstCell xs all (fun x => (diff x x).mpr rfl)
    (err A a b s) add cc Y minus E zero π map z compat res rz nat start exactness N v nz eigen
  apply simultaneous xs all diff flip sw (fun i => A (a i)) (fun i => A (s i))
    (fun _ _ => comm _ _) (fun _ _ => comm _ _) (fun _ _ => comm _ _)
  intro l
  refine ⟨w,nw,?_⟩
  intro i _
  exact Or.inr ⟨A (b i),(diff _ _).mp (hw (i,false)),(diff _ _).mp (hw (i,true))⟩
#print axioms transfer
end SplitCells
