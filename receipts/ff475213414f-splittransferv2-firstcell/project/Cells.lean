import Transfer
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace SplitCells
open JointLift
universe u v w t
variable {X : Type u} {I : Type v} {J : Type w}
variable [Zero X] [Sub X]

/-- Words represent products of ordinary commuting correspondences
and of scalar maps. They need only preserve subtraction. -/
def word (A : J → EndSub X) : List J → EndSub X
  | [] => ⟨id, fun _ _ => rfl⟩
  | i::l => ⟨fun x => (A i).act ((word A l).act x), by
               intro x y
               rw [EndSub.sub,EndSub.sub]⟩

omit [Zero X] in
theorem commute (A : J → EndSub X)
    (c : ∀ i j x, (A i).act ((A j).act x) = (A j).act ((A i).act x))
    (l m : List J) (x : X) :
    (word A l).act ((word A m).act x) = (word A m).act ((word A l).act x) := by
  have one (i : J) (s : List J) (a : X) :
      (A i).act ((word A s).act a) = (word A s).act ((A i).act a) := by
    induction s with
    | nil => rfl
    | cons j s ih =>
      change (A i).act ((A j).act ((word A s).act a)) =
        (A j).act ((word A s).act ((A i).act a))
      rw [c,ih]
  induction l with
  | nil => rfl
  | cons i l ih =>
    change (A i).act ((word A l).act ((word A m).act x)) =
      (word A m).act ((A i).act ((word A l).act x))
    rw [ih,one]

/-- Abstract exact-couple step. Y j is degree n on the j-skeleton,
X is total ordinary cohomology. The relative map projects to degree n-j.
No commutation on Y is assumed. The operator identities must commute
with restriction and the relative-to-absolute maps. -/
theorem firstCell
    (xs : List X) (all : ∀ x, x∈xs)
    (diag : ∀ x : X, x-x=0)
    (D : I → X → X) (add : ∀ i x y, D i (x-y)=D i x-D i y)
    (comm : ∀ i j x, D i (D j x)=D j (D i x))
    (Y : Nat → Type t) [∀ j, Zero (Y j)] [∀ j, Sub (Y j)]
    (minus : ∀ j (y : Y j), y-0=y)
    (E : ∀ j, I → Y j → Y j)
    (zero : ∀ j i, E j i 0 = 0)
    (π : ∀ j, X → Y j)
    (map : ∀ j x y, π j (x-y) = π j x - π j y)
    (z : ∀ j, π j 0=0)
    (compat : ∀ j i x, π j (D i x)=E j i (π j x))
    (res : ∀ j, Y (j+1) → Y j)
    (rz : ∀ j, res j 0=0)
    (nat : ∀ j i v, res j (E (j+1) i v) = E j i (res j v))
    (start : ∀ y, ∃ x, π 0 x=y)
    (exactness : ∀ j v, res j v=0 → ∃ x, π (j+1) x=v)
    (N : Nat) (v : Y N) (nz : v≠0) (eigen : ∀ i, E N i v=0) :
    ∃ x : X, x≠0 ∧ ∀ i, D i x=0 := by
  have atCell (j : Nat) (w : Y j) (ne : w≠0)
      (lift : ∃ x, π j x=w) (kill : ∀ i, E j i w=0) :
      ∃ x : X, x≠0 ∧ ∀ i, D i x=0 := by
    apply joint xs all diag (minus j) D add comm (π j) (map j) (z j) w ne lift
    intro i x h
    rw [compat]
    rcases h with g|g
    · rw [g,kill]
    · rw [g,zero]
  induction N with
  | zero => exact atCell 0 v nz (start v) eigen
  | succ j ih =>
    by_cases h : res j v=0
    · exact atCell _ v nz (exactness j v h) eigen
    · apply ih (res j v) h
      intro i
      rw [← nat,eigen]
      exact rz j
end SplitCells
