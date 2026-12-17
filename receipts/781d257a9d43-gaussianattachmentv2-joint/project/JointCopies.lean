import JointLift
set_option autoImplicit false
namespace JointLift
universe u v w t
variable {X : Type u} {Y : Type v} {I : Type w} {J : Type t}
variable [Zero X] [Sub X] [Zero Y] [Sub Y]
local instance : Zero (J → X) := ⟨fun _ => 0⟩
local instance : Sub (J → X) := ⟨fun a b j => a j-b j⟩

/-- Endomorphisms written only in terms of the subtraction they preserve. -/
structure EndSub (X : Type u) [Sub X] where
  act : X → X
  sub : ∀ a b, act (a-b)=act a-act b

def copies (T : EndSub X) (x : J → X) : J → X := fun j => T.act (x j)

/-- In an application S i and B i act by the same scalar upstairs and downstairs.
The chosen nonzero joint eigenvector need not have an eigenvector as preimage. -/
theorem descend_copies
    (xs : List (J → X)) (all : ∀ x, x∈xs)
    (diff : ∀ a b : X, a-b=0 ↔ a=b)
    (swap : ∀ a b c d : X, (a-b)-(c-d)=(a-c)-(b-d))
    (sy : ∀ y : Y, y-y=0) (zy : ∀ y : Y, y-0=y)
    (T S : I → EndSub X) (A B : I → EndSub Y)
    (tt : ∀ i j x, (T i).act ((T j).act x)=(T j).act ((T i).act x))
    (ts : ∀ i j x, (T i).act ((S j).act x)=(S j).act ((T i).act x))
    (ss : ∀ i j x, (S i).act ((S j).act x)=(S j).act ((S i).act x))
    (π : (J → X) → Y)
    (map : ∀ x y, π (x-y)=π x-π y) (z : π 0=0)
    (pt : ∀ i x, π (copies (T i) x)=(A i).act (π x))
    (ps : ∀ i x, π (copies (S i) x)=(B i).act (π x))
    (v : Y) (nz : v≠0) (lift : ∃ x, π x=v)
    (eigen : ∀ i, (A i).act v=(B i).act v) :
    ∃ x : X, x≠0 ∧ ∀ i, (T i).act x=(S i).act x := by
  let D (i : I) (x : J → X) := copies (T i) x - copies (S i) x
  have subself (x : J → X) : x-x=0 := by
    funext j
    exact (diff (x j) (x j)).mpr rfl
  have add (i : I) (x y : J → X) : D i (x-y)=D i x-D i y := by
    funext j
    change (T i).act (x j-y j)-(S i).act (x j-y j)=
      ((T i).act (x j)-(S i).act (x j))-((T i).act (y j)-(S i).act (y j))
    rw [EndSub.sub,EndSub.sub,swap]
  have commute (i j : I) (x : J → X) : D i (D j x)=D j (D i x) := by
    funext k
    change (T i).act ((T j).act (x k)-(S j).act (x k))-
      (S i).act ((T j).act (x k)-(S j).act (x k))=
      (T j).act ((T i).act (x k)-(S i).act (x k))-
      (S j).act ((T i).act (x k)-(S i).act (x k))
    simp only [EndSub.sub]
    rw [tt i j,ts i j,ts j i,ss i j,swap]
  have vanish (C : EndSub Y) : C.act 0=0 := by
    calc C.act 0 = C.act (0-0) := congrArg C.act (sy 0).symm
         _ = 0 := by rw [C.sub,sy]
  have target (i : I) (x : J → X) (h : π x=v ∨ π x=0) : π (D i x)=0 := by
    unfold D
    rw [map,pt,ps]
    rcases h with e|e
    · rw [e,eigen,sy]
    · rw [e,vanish,vanish,sy]
  obtain ⟨y,yn,ann⟩ := joint xs all subself zy D add commute π map z v nz lift target
  have existsj : ∃ j, y j≠0 := by
    apply Classical.byContradiction
    intro h
    apply yn
    funext j
    exact Classical.byContradiction (fun u => h ⟨j,u⟩)
  obtain ⟨j,hj⟩ := existsj
  exact ⟨y j,hj,fun i => (diff _ _).mp (congrFun (ann i) j)⟩
#print axioms descend_copies
end JointLift
