import JointCopies
set_option autoImplicit false
namespace JointLift
universe u v w t f
variable {X : Type u} {Y : Type v} {I : Type w} {J : Type t} {F : Type f}
variable [Zero X] [Sub X] [Zero Y] [Sub Y]
local instance : Zero (J → X) := ⟨fun _ => 0⟩
local instance : Sub (J → X) := ⟨fun a b j => a j-b j⟩

/-- Only need invariance of the line, so the isolator may be a combination
of several operators. D is the shifted isolator on the quotient. -/
theorem isolated_lift
    (xs : List (J → X)) (all : ∀ x, x∈xs)
    (diff : ∀ a b : X, a-b=0 ↔ a=b)
    (swap : ∀ a b c d : X, (a-b)-(c-d)=(a-c)-(b-d))
    (sy : ∀ y : Y, y-y=0) (zy : ∀ y : Y, y-0=y)
    (T : I → EndSub X) (A : I → EndSub Y)
    (S : F → EndSub X) (B : F → EndSub Y)
    (tt : ∀ i j x, (T i).act ((T j).act x)=(T j).act ((T i).act x))
    (ts : ∀ i a x, (T i).act ((S a).act x)=(S a).act ((T i).act x))
    (ss : ∀ a b x, (S a).act ((S b).act x)=(S b).act ((S a).act x))
    (π : (J → X) → Y)
    (map : ∀ x y, π (x-y)=π x-π y) (z : π 0=0)
    (pt : ∀ i x, π (copies (T i) x)=(A i).act (π x))
    (ps : ∀ a x, π (copies (S a) x)=(B a).act (π x))
    (v : Y) (nz : v≠0) (lift : ∃ x, π x=v)
    (D : Y → Y) (dv : D v=0)
    (line : ∀ y, D y=0 → ∃ a : F, y=(B a).act v)
    (comm : ∀ i y, D ((A i).act y)=(A i).act (D y)) :
    ∃ (e : I → F) (x : X), x≠0 ∧
      (∀ i, (A i).act v=(B (e i)).act v) ∧ (∀ i, (T i).act x=(S (e i)).act x) := by
  have eigen (i : I) : ∃ a : F, (A i).act v=(B a).act v := by
    apply line
    rw [comm,dv]
    calc (A i).act 0 = (A i).act (0-0) := congrArg (A i).act (sy 0).symm
         _ = 0 := by rw [EndSub.sub,sy]
  let e (i : I) := Classical.choose (eigen i)
  have he (i : I) : (A i).act v=(B (e i)).act v := Classical.choose_spec (eigen i)
  obtain ⟨x,hx,h⟩ := descend_copies xs all diff swap sy zy T (S ∘ e) A (B ∘ e)
    tt (fun i j => ts i (e j)) (fun i j => ss (e i) (e j))
    π map z pt (fun i => ps (e i)) v nz lift he
  exact ⟨e,x,hx,he,h⟩
#print axioms isolated_lift
end JointLift
