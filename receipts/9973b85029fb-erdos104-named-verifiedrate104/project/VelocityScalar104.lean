import VelocityCurve104
namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c : Pt F} {X Y T a b u v x y n : F}

open Chords.Jets.RowWeb
variable {D E M : Motion F} {l : List F} {z : F}


variable {r w f g j b₀ : Pt F} {V W : Rigid F} {t : F}
namespace Sweep
variable [IsCharP F 0] (s : Sweep k p c u)
include s

theorem scalar (m : overBase (frame k p) f)
    (h : Kills k D) (a : D.d p.1=0-u*u) (b : D.d p.2=1)
    (e : D.d f.1+u*u*D.d f.2=0) :
    ∃ t, Dep k 0 t ∧ overBase (closure k) (adjust t f p) := by
  have r := s.chain h m.1
  have l := s.chain h m.2
  rw [a,b] at r l
  let P := frame k p
  have zero : ∀ z, z∈[s.B.d f.1,0,s.B.d f.2-s.A.d f.1,0,0-s.A.d f.2] → z=0 := by
    intro z hz
    apply Classical.byContradiction
    intro ne
    apply transIff.mp s.tr
    refine ⟨_,?_,⟨z,hz,ne⟩,?_⟩
    · intro j l
      simp only [List.mem_cons,List.not_mem_nil,or_false] at l
      rcases l with rfl|rfl|rfl|rfl|rfl
      · exact .coeff (s.b.stable m.1)
      · exact .zero
      · exact .coeff (P.sub (s.b.stable m.2) (s.a.stable m.1))
      · exact .zero
      · exact .coeff (P.sub P.zero (s.a.stable m.2))
    · simp only [horner];grind
  have y := zero (s.B.d f.1) (by simp)
  have t := zero (s.B.d f.2-s.A.d f.1) (by simp)
  have x : s.A.d f.2=0 := by have := zero (0-s.A.d f.2) (by simp);grind
  have w : s.B.d f.2=s.A.d f.1 := by grind
  have da : s.A.d (s.A.d f.1)=0 := by rw [←w,s.commute m.2,x,s.B.zero]
  have db : s.B.d (s.A.d f.1)=0 := by rw [←s.commute m.1,y,s.A.zero]
  have bx : s.B.d p.1=0 := s.b.dy
  have by' : s.B.d p.2=1 := s.b.dx
  have i := s.a.stable m.1
  refine ⟨_,s.rigid i da db,?_,?_⟩
  · apply s.rigid (P.sub m.1 (P.mul i frame.fst))
    · rw [s.A.sub,s.A.mul,da,s.a.dx]; grind
    · rw [s.B.sub,s.B.mul,db,bx,y]; grind
  · apply s.rigid (P.sub m.2 (P.mul i frame.snd))
    · rw [s.A.sub,s.A.mul,da,s.a.dy,x]; grind
    · rw [s.B.sub,s.B.mul,db,by',w]; grind

end Sweep

theorem scalar [IsCharP F 0] (f₀ : PlaneFree k p)
    (n₀ : ¬Dep (frame k p) 0 u) (m : overBase (frame k p) f)
    (h : Kills k D) (a : D.d p.1=0-u*u) (b : D.d p.2=1)
    (e : D.d f.1+u*u*D.d f.2=0) :
    ∃ t, Dep k 0 t ∧ overBase (closure k) (adjust t f p) := by
  let c : Pt F := (p.1-u,p.2-u⁻¹)
  have nz : u≠0 := fun h => n₀ (h.symm ▸ Gen.zero.dep)
  have s : Chords.on p c := by
    change (p.1-(p.1-u))*(p.2-(p.2-u⁻¹))=1
    have := Field.mul_inv_cancel nz
    grind
  obtain ⟨w⟩ := sweep f₀ n₀ s (show p.1-(p.1-u)=u by grind)
  exact w.scalar m h a b e

theorem normalChange [IsCharP F 0] (f₀ : PlaneFree k p) (n₀ : ¬Dep (frame k p) 0 u) :
    ∃ D, Kills k D ∧ D.d u=0 ∧ D.d p.1=0-u*u ∧ D.d p.2=1 := by
  obtain ⟨A,a⟩ := Axis.ofFree (q:=p) frame.incl relativeInv frame.fst frame.snd f₀.2 n₀
  obtain ⟨B,b⟩ := Axis.ofFree (q:=p.swap) frame.incl relativeInv frame.snd frame.fst f₀.1 n₀
  have l : B.d p.1=0 := b.dy
  have v : B.d p.2=1 := b.dx
  refine ⟨reduce B A (u*u),reduce.kill b.fix a.fix _,?_,?_,?_⟩
  · simp only [reduce,b.dn,a.dn];grind
  · simp only [reduce,a.dx,l];grind
  · simp only [reduce,a.dy,v];grind


end UnitCircleNetwork.T4.QE.Velocity
namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c : Pt F} {X Y T a b u v x y n : F}

open Chords.Jets.RowWeb
variable {D E M : Motion F} {l : List F} {z : F}


variable {f g j : Pt F} {t : F} {A B : Motion F}

def numerator (u : F) (A B : Motion F) (f : Pt F) :=
  B.d f.1+u*u*(B.d f.2-A.d f.1)-u*u*u*u*A.d f.2

theorem numerator.expand (a : A.d u=0) (b : B.d u=0) :
    B.d (proj u f)-u*u*A.d (proj u f)=numerator u A B f := by
  simp only [proj,numerator,A.add,A.mul,B.add,B.mul,a,b];grind

theorem numerator.present (h : A.preserves K) (g : B.preserves K)
    (m : overBase K f) : Gen K (u*u) (numerator u A B f) := by
  have e : numerator u A B f=B.d f.1+u*u*(B.d f.2-A.d f.1)-
      (u*u)*(u*u)*A.d f.2 := by unfold numerator;grind
  rw [e]
  exact ((Gen.coeff (g m.1)).add (Gen.var.mul (.coeff (K.sub (g m.2) (h m.1))))).sub
    ((Gen.var.mul Gen.var).mul (.coeff (h m.2)))

theorem even (m : overBase K f) : Gen K (u*u) (proj u f) :=
  (Gen.coeff m.1).add (Gen.var.mul (.coeff m.2))

theorem oddZero [IsCharP F 0] (m : K.mem t) (h : ¬Dep K 0 u)
    (e : Gen K (u*u) (u*u*u*t)) : t=0 := by
  obtain ⟨P,r⟩ := present e
  have tr : Paired.Trans (coefficients K) u := transIff.mpr h
  have both : ∀ a, K.mem a → P.ev (a*a) 0=a*a*a*t := by
    intro a ma
    let C := Paired.axis tr ma
    have w : C.At u a := C.atPoly .x
    have s := carry (K:=K) (k:=K) (fun m => m) (C.atMul w w) P
    rw [r] at s
    exact C.unique s (C.atMul (C.atMul (C.atMul w w) w) (C.atCoeff m))
  have a := both 1 K.one
  have b := both (0-1) (K.sub K.zero K.one)
  have e : ((0:F)-1)*(0-1)=1*1 := by grind
  rw [e] at b
  grind

theorem oddDerivative [IsCharP F 0] (h : ¬Dep K 0 u)
    (ma : overBase K f) (mb : overBase K g)
    (a : A.preserves K) (b : B.preserves K) (an : A.d u=0) (bn : B.d u=0)
    (m : Kills K M) (mn : M.d u=1) (e : proj u f=z*proj u g) (nz : proj u g≠0)
    (l : u*u*M.d z=B.d z-u*u*A.d z) : M.d z=0 := by
  have d := congrArg M.d e
  have df : M.d (proj u f)=2*u*f.2 := by
    simp only [proj,M.add,M.mul,m ma.1,m ma.2,mn]; grind
  have dg : M.d (proj u g)=2*u*g.2 := by
    simp only [proj,M.add,M.mul,m mb.1,m mb.2,mn]; grind
  rw [df,M.mul,dg] at d
  have t : M.d z*(proj u g)*(proj u g)=u*(2*(f.2*g.1-g.2*f.1)) := by
    have t := congrArg (·*proj u g) d
    unfold proj at e t ⊢
    grind
  have x := numerator.expand (f:=f) an bn
  have y := numerator.expand (f:=g) an bn
  rw [e,B.mul,A.mul] at x
  have p : u*u*u*(2*(f.2*g.1-g.2*f.1))=
      numerator u A B f*proj u g-numerator u A B g*proj u f := by
    have h₁ : u*u*M.d z*proj u g=numerator u A B f-z*numerator u A B g := by grind
    have := congrArg (u*u*·) t
    have := congrArg (·*proj u g) h₁
    grind
  have k₂ : K.mem 2 := by rw [show (2:F)=1+1 by grind];exact K.add K.one K.one
  have st := oddZero (K.mul k₂ (K.sub (K.mul ma.2 mb.1) (K.mul mb.2 ma.1))) h
    (by rw [p];exact ((numerator.present a b ma).mul (even mb)).sub ((numerator.present a b mb).mul (even ma)))
  grind


end UnitCircleNetwork.T4.QE.Velocity
namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c : Pt F} {X Y T a b u v x y n : F}

open Chords.Jets.RowWeb
variable {D E M : Motion F} {l : List F} {z : F}


variable {f g j : Pt F} {t : F} {A B : Motion F}

theorem evenConstant [IsCharP F 0] (free : PlaneFree k p)
    (sub : InBase (frame k p) K) (inv : K.inverses)
    (d : ¬Dep K 0 u) (a : Chords.on p c) (e : p.1-c.1=u)
    (m : overBase K f) (n : overBase K g) (l : (frame k c).mem z)
    (r : proj u f=z*proj u g) (nz : proj u g≠0) : Dep k 0 z := by
  obtain ⟨s⟩ := sweep free (fun e => d (closure.mono sub e)) a e
  have i : InBase k K := incTrans frame.incl sub
  obtain ⟨A,ax⟩ := Axis.ofFree (q:=p) i inv (sub frame.fst) (sub frame.snd) free.2 d
  obtain ⟨B,bx⟩ := Axis.ofFree (q:=p.swap) i inv (sub frame.snd) (sub frame.fst) free.1 d
  obtain ⟨M,h,mu⟩ := Extension.variation charZero K u d
  have mm : Kills k M := fun m => h (i m)
  have mx : M.d c.1=0-1 := by
    have q := congrArg M.d e
    rw [M.sub,h (sub frame.fst),mu] at q
    grind
  have my : u*u*M.d c.2=1 := by
    have q := M.squared a
    rw [h (sub frame.fst),h (sub frame.snd),mx] at q
    grind
  have rel : u*u*M.d z=B.d z-u*u*A.d z := by
    let J := reduce (reduce B A (u*u)) M (u*u)
    have t : Kills k J := reduce.kill (reduce.kill bx.fix ax.fix _) mm _
    have b₁ : B.d p.1=0 := bx.dy
    have b₂ : B.d p.2=1 := bx.dx
    have x : J.d p.1=0-u*u := by
      simp only [J,reduce,ax.dx,b₁,h (sub frame.fst)];grind
    have y : J.d p.2=1 := by
      simp only [J,reduce,ax.dy,b₂,h (sub frame.snd)];grind
    have w : J.d u=0-u*u := by simp only [J,reduce,ax.dn,bx.dn,mu];grind
    have b := congrArg J.d e
    rw [J.sub,x,w] at b
    have k := J.squared a
    rw [x,y] at k
    have nn := s.ne
    have q := frame.kills (q:=c) t (by grind) (by grind) charZero l
    simp only [J,reduce] at q
    grind
  have mz := oddDerivative d m n ax.stable bx.stable ax.dn bx.dn h mu r nz rel
  obtain ⟨v⟩ := sweep s.free s.loose
    (c:=(c.1-u,c.2-u⁻¹)) (by
      change (c.1-(c.1-u))*(c.2-(c.2-u⁻¹))=1
      have := Field.mul_inv_cancel s.ne
      grind) (show c.1-(c.1-u)=u by grind)
  have w := v.chain mm l
  have eq : proj u (v.B.d z,0-v.A.d z)=proj u (0,0) := by
    have := congrArg (u*u*·) w
    unfold proj
    grind
  have out := separate s.loose
    (q:=(v.B.d z,0-v.A.d z)) (r:=(0,0))
    ⟨v.b.stable l,(frame k c).sub (frame k c).zero (v.a.stable l)⟩
    ⟨(frame k c).zero,(frame k c).zero⟩ eq
  exact v.rigid l (by grind) (by grind)


end UnitCircleNetwork.T4.QE.Velocity
