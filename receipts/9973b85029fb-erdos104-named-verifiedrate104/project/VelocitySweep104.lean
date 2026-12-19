import Velocity104
namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c : Pt F} {X Y T a b u v x y n : F}

open Chords.Jets.RowWeb
variable {D E M : Motion F} {l : List F} {z : F}

structure Sweep (k : Chords.Base F) (p c : Pt F) (u : F) where
  A : Motion F
  B : Motion F
  D : Motion F
  a : Axis k (frame k p) p u A
  b : Axis k (frame k p) p.swap u B
  tr : Paired.Trans (coefficients (frame k p)) u
  ne : u≠0
  d : Kills (frame k c) D
  du : D.d u=1
  xeq : p.1-c.1=u
  yeq : u*(p.2-c.2)=1

theorem sweep [IsCharP F 0] (free : PlaneFree k p)
    (fre : ¬Dep (frame k p) 0 u) (h : Chords.on p c) (e : p.1-c.1=u) :
    Nonempty (Sweep k p c u) := by
  obtain ⟨A,a⟩ := Axis.ofFree (q:=p) frame.incl relativeInv frame.fst frame.snd free.2 fre
  obtain ⟨B,b⟩ := Axis.ofFree (q:=p.swap) frame.incl relativeInv frame.snd frame.fst free.1 fre
  obtain ⟨M,m,r⟩ := Extension.variation charZero _ _ fre
  have y : u*(p.2-c.2)=1 := e ▸ h
  have nz : u≠0 := by grind
  have hi := Field.mul_inv_cancel nz
  let D := reduce (plus A M) B (u⁻¹*u⁻¹)
  have j : Kills k (plus A M) := by
    intro z w
    simp only [plus,a.fix w,m (frame.incl w)]
    grind
  have d : Kills k D := reduce.kill j b.fix _
  have bx : B.d p.1=0 := b.dy
  have by' : B.d p.2=1 := b.dx
  have t : D.d u=1 := by simp only [D,reduce,plus,a.dn,b.dn,r];grind
  have x : D.d p.1=1 := by simp only [D,reduce,plus,a.dx,bx,m frame.fst];grind
  have v : D.d p.2=0-u⁻¹*u⁻¹ := by simp only [D,reduce,plus,a.dy,by',m frame.snd];grind
  have w := congrArg D.d e
  have s := congrArg D.d y
  rw [D.sub,x,t] at w
  rw [D.mul,D.sub,t,v,D.one] at s
  have l := congrArg (·*u⁻¹) s
  exact ⟨⟨A,B,D,a,b,transIff.mpr fre,nz,frame.kills d (by grind) (by grind) charZero,t,e,y⟩⟩

namespace Sweep
variable [IsCharP F 0] (s : Sweep k p c u)
include s

omit [IsCharP F 0] in
theorem fix : Kills k s.D := fun h => s.d (frame.incl h)

theorem chain (h : Kills k M) (m : (frame k p).mem z) :
    M.d z=M.d p.1*s.A.d z+M.d p.2*s.B.d z := by
  let L := reduce (reduce M s.A (M.d p.1)) s.B (M.d p.2)
  have f : Kills k L := reduce.kill (reduce.kill h s.a.fix _) s.b.fix _
  have x : s.B.d p.1=0 := s.b.dy
  have y : s.B.d p.2=1 := s.b.dx
  have a : L.d p.1=0 := by simp only [L,reduce,s.a.dx,x];grind
  have b : L.d p.2=0 := by simp only [L,reduce,s.a.dy,y];grind
  have w := frame.kills f a b charZero m
  simp only [L,reduce] at w
  grind

theorem rigid (m : (frame k p).mem z) (a : s.A.d z=0) (b : s.B.d z=0) :
    Dep k 0 z := by
  apply Classical.byContradiction
  intro g
  obtain ⟨M,h,t⟩ := Extension.variation charZero _ _ g
  have := s.chain h m
  grind

theorem along (m : (frame k p).mem z) :
    u*u*s.D.d z=u*u*s.A.d z-s.B.d z := by
  have x := congrArg s.D.d s.xeq
  have y := congrArg s.D.d s.yeq
  rw [s.D.sub,s.d frame.fst,s.du] at x
  rw [s.D.mul,s.D.sub,s.d frame.snd,s.du,s.D.one] at y
  have w := s.yeq
  have r := s.chain s.fix m
  have t : u*u*s.D.d p.2=0-1 := by grind
  grind

theorem jac (f : PlaneFree k q) (x : (frame k p).mem q.1) (y : (frame k p).mem q.2) :
    s.A.d q.1*s.B.d q.2≠s.B.d q.1*s.A.d q.2 := by
  obtain ⟨M,m,mx,my⟩ := RowWeb.axis charZero f.1
  obtain ⟨J,j,jy,jx⟩ := RowWeb.axis charZero f.2
  have a := s.chain m x
  have b := s.chain m y
  have e := s.chain j x
  have h := s.chain j y
  intro u
  have v : J.d q.1*M.d q.2-J.d q.2*M.d q.1=
      (J.d p.1*M.d p.2-J.d p.2*M.d p.1)*(s.A.d q.1*s.B.d q.2-s.B.d q.1*s.A.d q.2) := by
    rw [a,b,e,h]
    grind
  grind

theorem commute (m : (frame k p).mem z) :
    s.A.d (s.B.d z)=s.B.d (s.A.d z) := by
  have a : Kills k (bracket s.A s.B) := bracket.kill s.a.fix s.b.fix
  have bx : s.B.d p.1=0 := s.b.dy
  have by' : s.B.d p.2=1 := s.b.dx
  have l : (bracket s.A s.B).d p.1=0 := by
    simp only [bracket,bx,s.a.dx,s.A.zero,s.B.one];grind
  have v : (bracket s.A s.B).d p.2=0 := bracket.fixed s.a.dy by'
  have := frame.kills a l v charZero m
  simp only [bracket] at this
  grind

end Sweep


end UnitCircleNetwork.T4.QE.Velocity
namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c : Pt F} {X Y T a b u v x y n : F}

open Chords.Jets.RowWeb
variable {D E M : Motion F} {l : List F} {z : F}

namespace Sweep
variable (s : Sweep k p c u)
include s

theorem center :
    s.A.d c.1=1 ∧ s.A.d c.2=0 ∧ s.B.d c.1=0 ∧ s.B.d c.2=1 := by
  have x := congrArg s.A.d s.xeq
  have y := congrArg s.A.d s.yeq
  have r := congrArg s.B.d s.xeq
  have t := congrArg s.B.d s.yeq
  have l : s.B.d p.1=0 := s.b.dy
  have v : s.B.d p.2=1 := s.b.dx
  rw [s.A.sub,s.a.dx,s.a.dn] at x
  rw [s.A.mul,s.A.sub,s.a.dy,s.a.dn,s.A.one] at y
  rw [s.B.sub,l,s.b.dn] at r
  rw [s.B.mul,s.B.sub,v,s.b.dn,s.B.one] at t
  have := s.ne
  grind

theorem free [IsCharP F 0] : PlaneFree k c := by
  have := s.center
  exact twoFree s.a.fix s.b.fix (by grind)

theorem loose [IsCharP F 0] : ¬Dep (frame k c) 0 u := by
  intro h
  have := h.kill charZero s.d s.D.zero
  have := s.du
  grind

theorem atBoth (m : (frame k p).mem x) (f : F → F)
    (h : ∀ a, ∀ g : (frame k p).mem a, (Paired.axis s.tr g).At (f u) (f a))
    (e : f u=0) : f x=0 ∧ f (0-x)=0 := by
  have all : ∀ a, (frame k p).mem a → f a=0 := by
    intro a ma
    have r := h a ma
    rw [e] at r
    exact (Paired.axis s.tr ma).unique r ((Paired.axis s.tr ma).atCoeff (frame k p).zero)
  exact ⟨all x m,all _ ((frame k p).sub (frame k p).zero m)⟩

end Sweep


end UnitCircleNetwork.T4.QE.Velocity
