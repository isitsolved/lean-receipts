import VelocitySweep104
import B3Flip104
/- A finite correspondence sending generic unit contacts to unit
contacts must also have a split isometry. Differentiate twice on a
circle, eliminate the new radius, then test at the two roots of the
numerator; only the odd part of the cleared derivative survives. -/
namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c d : Pt F} {X Y T a b u v x y n : F}
open Chords.Jets.RowWeb
variable {D E M : Motion F} {l : List F} {z : F}
namespace Sweep
variable [IsCharP F 0] (s : Sweep k p c u)

def col (z t : F) := t*t*s.A.d z-s.B.d z
def jet (z t : F) := t*t*(t*t*s.A.d (s.A.d z)-s.B.d (s.A.d z)) +
  (t*t)*(2*t)*s.A.d z - (t*t*s.A.d (s.B.d z)-s.B.d (s.B.d z))
def jacSkew (x y t : F) := s.jet x t*s.col y t-s.jet y t*s.col x t
def check (x y t : F) :=
  let w := s.col x t*s.col y t
  s.jacSkew x y t*s.jacSkew x y t+((w+w)*(w+w))*w

theorem colD (m : (frame k p).mem z) : u*u*s.D.d (s.col z u) = s.jet z u := by
  have a := s.along (s.a.stable m)
  have b := s.along (s.b.stable m)
  unfold col jet
  rw [s.D.sub,s.D.mul,s.D.mul,s.du];grind

theorem scalarElim (r f g f' g' : F) (e : f+r*r*g=0)
    (drv : f'+2*r*f*g+r*r*g'=0) :
    let w := f*g
    (f'*g-g'*f)*(f'*g-g'*f)+((w+w)*(w+w))*w=0 := by
  have i : f'*g-g'*f=0-2*r*f*g*g := by grind
  dsimp;rw [i];grind

theorem checkZero (xq : (frame k p).mem q.1) (yq : (frame k p).mem q.2)
    (xd : (frame k c).mem d.1) (yd : (frame k c).mem d.2) (u' : Chords.on q d) :
    s.check q.1 q.2 u=0 := by
  have h := s.D.squared u'
  rw [s.d xd,s.d yd] at h
  let w := q.1-d.1
  have r : s.col q.1 u+w*w*s.col q.2 u=0 := by
    unfold col w
    rw [←s.along xq,←s.along yq];grind
  have t := congrArg s.D.d r
  rw [s.D.add,s.D.mul,s.D.mul,s.D.zero] at t
  have v : s.D.d w=s.D.d q.1 := by unfold w;rw [s.D.sub,s.d xd];grind
  apply scalarElim w _ _ _ _ r
  rw [←s.colD xq,←s.colD yq]
  have h₁ : s.col q.1 u=u*u*s.D.d q.1 := (s.along xq).symm
  clear h r
  grind
end Sweep
end UnitCircleNetwork.T4.QE.Velocity
namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c d : Pt F} {X Y T a b u v x y n : F}
open Chords.Jets.RowWeb
variable {D E M : Motion F} {l : List F} {z : F}
namespace Sweep
variable [IsCharP F 0] (s : Sweep k p c u)

omit [IsCharP F 0] in
theorem atJet (m : (frame k p).mem z) (r : (frame k p).mem a) :
    (Paired.axis s.tr r).At (s.col z u) (s.col z a) ∧
    (Paired.axis s.tr r).At (s.jet z u) (s.jet z a) := by
  let C := Paired.axis s.tr r
  have x : C.At u a := C.atPoly .x
  have t : C.At (2:F) 2 := by
    have v := C.atAdd (C.atCoeff (frame k p).one) (C.atCoeff (frame k p).one)
    rwa [show (1:F)+1=2 by grind] at v
  have d := C.atMul x x
  have j := s.a.stable m
  have l := s.b.stable m
  exact ⟨C.atSub (C.atMul d (C.atCoeff j)) (C.atCoeff l),
    C.atSub (C.atAdd
      (C.atMul d (C.atSub (C.atMul d (C.atCoeff (s.a.stable j))) (C.atCoeff (s.b.stable j))))
      (C.atMul (C.atMul d (C.atMul t x)) (C.atCoeff j)))
      (C.atSub (C.atMul d (C.atCoeff (s.a.stable l))) (C.atCoeff (s.b.stable l)))⟩

omit [IsCharP F 0] in
theorem atCheck (mx : (frame k p).mem x) (my : (frame k p).mem y)
    (a : F) (r : (frame k p).mem a) :
    (Paired.axis s.tr r).At (s.check x y u) (s.check x y a) := by
  let C := Paired.axis s.tr r
  obtain ⟨l,l'⟩ := s.atJet mx r
  obtain ⟨h,h'⟩ := s.atJet my r
  have t := C.atSub (C.atMul l' h) (C.atMul h' l)
  have j := C.atMul l h
  have v := C.atAdd j j
  exact C.atAdd (C.atMul t t) (C.atMul (C.atMul v v) j)

theorem parity (mx : (frame k p).mem x) (my : (frame k p).mem y)
    (jac : s.A.d x*s.B.d y≠s.B.d x*s.A.d y) (h : s.check x y u=0)
    (m : (frame k p).mem a) (n : a≠0) (r : s.col x a=0) : False := by
  obtain ⟨v,w⟩ := s.atBoth m (s.check x y) (s.atCheck mx my) h
  have i : s.col x (0-a)=0 := by unfold col at r ⊢; grind
  have q : s.jacSkew x y a=0 := by simp only [check,r] at v;grind
  have t : s.jacSkew x y (0-a)=0 := by simp only [check,i] at w;grind
  have l : s.jacSkew x y a-s.jacSkew x y (0-a)=
      4*a*a*a*(s.B.d x*s.A.d y-s.A.d x*s.B.d y) := by
    unfold jacSkew jet col;grind
  clear v w h
  grind

omit [IsCharP F 0] in
theorem inFrameSquare (m : (frame k p).mem (a*a)) : (frame k p).mem a := by
  apply frame.closed (k:=k) (q:=p) (frame k p).zero
  refine ⟨[0-a*a,0,1],?_,⟨1,by simp,by grind⟩,by simp only [horner];grind⟩
  intro z h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact .coeff ((frame k p).sub (frame k p).zero m)
  · exact .zero
  · exact .coeff (frame k p).one

theorem alt (cl : T3Fiber.Closed F) (mx : (frame k p).mem x) (my : (frame k p).mem y)
    (jac : s.A.d x*s.B.d y≠s.B.d x*s.A.d y) (h : s.check x y u=0) :
    s.A.d x=0 ∨ s.B.d x=0 := by
  by_cases t : s.A.d x=0
  · exact .inl t
  right;apply Classical.byContradiction;intro j
  obtain ⟨r,e⟩ := B3.sqrtExists cl (s.B.d x/s.A.d x)
  have m : (frame k p).mem (r*r) := by
    rw [e]
    exact ((frame k p).slice relativeInv).div (s.b.stable mx) (s.a.stable mx)
  exact s.parity mx my jac h (inFrameSquare m) (by grind) (by unfold col;grind)
end Sweep
end UnitCircleNetwork.T4.QE.Velocity
namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c d : Pt F} {X Y T a b u v x y n : F}
open Chords.Jets.RowWeb
variable {D E M : Motion F} {l : List F} {z : F}
namespace Sweep
variable [IsCharP F 0] (s : Sweep k p c u)

theorem weight (m : (frame k p).mem z) (r : (frame k p).mem a)
    (w : s.D.d z*u+z=a) : z=a ∧ s.A.d z=0 ∧ s.B.d z=0 := by
  let f := fun t => t*t*s.A.d z-s.B.d z+(z-a)*t
  have h : f u=0 := by have := s.along m;unfold f;grind
  have v : ∀ b, ∀ t : (frame k p).mem b, (Paired.axis s.tr t).At (f u) (f b) := by
    intro b t
    let C := Paired.axis s.tr t
    have l : C.At u b := C.atPoly .x
    exact C.atAdd (s.atJet m t).1 (C.atMul (C.atCoeff ((frame k p).sub m r)) l)
  obtain ⟨pp,qq⟩ := s.atBoth (frame k p).one f v h
  have o := (s.atBoth (frame k p).zero f v h).1
  unfold f at pp qq o; grind

theorem ratio (xq : (frame k p).mem q.1) (yq : (frame k p).mem q.2)
    (xd : (frame k c).mem d.1) (yd : (frame k c).mem d.2) (e : Chords.on q d)
    (jac : s.A.d q.1*s.B.d q.2≠s.B.d q.1*s.A.d q.2)
    (b : s.B.d q.1=0) (a : s.A.d q.2=0) :
    q.1-d.1=s.A.d q.1*u ∧ s.A.d q.1*s.B.d q.2=1 ∧
      s.A.d (s.A.d q.1)=0 ∧ s.B.d (s.A.d q.1)=0 := by
  let h := (q.1-d.1)/u
  have nz := s.ne
  have ru : h*u=q.1-d.1 := by unfold h;grind
  have nd : s.B.d q.2≠0 := by grind
  have i : s.D.d q.1=s.A.d q.1 := by have := s.along xq;grind
  have j : u*u*s.D.d q.2=0-s.B.d q.2 := by have := s.along yq;grind
  have l := s.D.squared e
  rw [s.d xd,s.d yd,i] at l
  have qh : h*h*s.B.d q.2=s.A.d q.1 := by
    rw [←show 0-(u*u*s.D.d q.2)=s.B.d q.2 by grind]
    have : h*h*(u*u*s.D.d q.2)=(q.1-d.1)^2*s.D.d q.2 := by grind
    grind
  have m : (frame k p).mem h := by
    apply inFrameSquare
    rw [show h*h=s.A.d q.1/s.B.d q.2 by grind]
    exact ((frame k p).slice relativeInv).div (s.a.stable xq) (s.b.stable yq)
  have w := congrArg s.D.d ru
  rw [s.D.mul,s.D.sub,s.d xd,s.du,i] at w
  obtain ⟨z,t,r⟩ := s.weight m (s.a.stable xq) (by grind)
  have nx : s.A.d q.1≠0 := by grind
  exact ⟨by grind,by grind,by rw [←z];exact t,by rw [←z];exact r⟩

theorem diagonal (xq : (frame k p).mem q.1) (yq : (frame k p).mem q.2)
    (xd : (frame k c).mem d.1) (yd : (frame k c).mem d.2) (e : Chords.on q d)
    (jac : s.A.d q.1*s.B.d q.2≠s.B.d q.1*s.A.d q.2)
    (b : s.B.d q.1=0) (a : s.A.d q.2=0) :
    ∃ h j x y : F, Dep k 0 h ∧ Dep k 0 j ∧ Dep k 0 x ∧ Dep k 0 y ∧
      h*j=1 ∧ d.1=x+h*c.1 ∧ d.2=y+j*c.2 := by
  obtain ⟨t,v,r,l⟩ := s.ratio xq yq xd yd e jac b a
  have hh := s.rigid (s.a.stable xq) r l
  have m := congrArg s.A.d v
  have n := congrArg s.B.d v
  rw [s.A.mul,r,s.A.one] at m
  rw [s.B.mul,l,s.B.one] at n
  have m₁ : s.A.d (s.B.d q.2)=0 := by grind
  have n₁ : s.B.d (s.B.d q.2)=0 := by grind
  have hj := s.rigid (s.b.stable yq) m₁ n₁
  have bx : s.B.d p.1=0 := s.b.dy
  have by' : s.B.d p.2=1 := s.b.dx
  have e₁ := s.rigid ((frame k p).sub xq ((frame k p).mul (s.a.stable xq) frame.fst))
    (by rw [s.A.sub,s.A.mul,r,s.a.dx];grind)
    (by rw [s.B.sub,s.B.mul,l,b,bx];grind)
  have e₂ := s.rigid ((frame k p).sub yq ((frame k p).mul (s.b.stable yq) frame.snd))
    (by rw [s.A.sub,s.A.mul,m₁,a,s.a.dy];grind)
    (by rw [s.B.sub,s.B.mul,n₁,by'];grind)
  have f := s.xeq
  have g := s.yeq
  unfold Chords.on at e
  have eq : q.2-d.2=s.B.d q.2*(p.2-c.2) := by grind
  exact ⟨_,_,_,_,hh,hj,e₁,e₂,v,by grind,by grind⟩

end Sweep
end UnitCircleNetwork.T4.QE.Velocity
namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c d : Pt F} {X Y T a b u v x y n : F}
open Chords.Jets.RowWeb
variable {D E M : Motion F} {l : List F} {z : F}
namespace Sweep
variable [IsCharP F 0] (s : Sweep k p c u)

include s in
theorem straight (cl : T3Fiber.Closed F)
    (f : PlaneFree k q) (xq : (frame k p).mem q.1) (yq : (frame k p).mem q.2)
    (xd : (frame k c).mem d.1) (yd : (frame k c).mem d.2) (e : Chords.on q d) :
    B3.Straight (closure k) c d := by
  have j := s.jac f xq yq
  have a := s.alt cl xq yq j (s.checkZero xq yq xd yd e)
  have t : Chords.on q.swap d.swap := by unfold Chords.on at *;grind
  have r : s.A.d q.2*s.B.d q.1 ≠ s.B.d q.2*s.A.d q.1 := by grind
  have g := s.alt cl yq xq r (s.checkZero (q:=q.swap) (d:=d.swap) yq xq yd xd t)
  rcases a with l|m
  · obtain ⟨h,i,x,y,o,w,v,b,n,z,u⟩ := s.diagonal (q:=q.swap) (d:=d.swap) yq xq yd xd t r
      (by grind) l
    exact ⟨⟨y,x,i,h,b,v,w,o,by grind,true⟩,Prod.ext u z⟩
  · obtain ⟨h,i,x,y,o,w,v,b,n,z,u⟩ := s.diagonal xq yq xd yd e j m (by grind)
    exact ⟨⟨x,y,h,i,v,b,o,w,n,false⟩,Prod.ext z u⟩

theorem rigidMap (cl : T3Fiber.Closed F) (fp : PlaneFree k p)
    (gu : ¬Dep (frame k p) 0 (p.1-c.1)) (ec : Chords.on p c)
    (f : PlaneFree k q) (xq : (frame k p).mem q.1) (yq : (frame k p).mem q.2)
    (xd : (frame k c).mem d.1) (yd : (frame k c).mem d.2) (e : Chords.on q d) :
    B3.Straight (closure k) c d := by
  obtain ⟨r⟩ := sweep fp gu ec rfl
  exact r.straight cl f xq yq xd yd e

end Sweep
end UnitCircleNetwork.T4.QE.Velocity
