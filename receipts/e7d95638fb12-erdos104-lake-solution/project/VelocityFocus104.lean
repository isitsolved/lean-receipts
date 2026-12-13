import VelocitySweep104
/-! B2: an algebraic exclusion of rational pointed circles.
Specialization of a rationally presented point on a fixed curve
cannot be generic in the plane. -/
namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired
variable {F : Type} [Field F] {k K : Chords.Base F} {p q : Pt F} {X Y T a b c u v x y n : F}

theorem present (g : Gen k X y) :
    ∃ P : E104Plane.Poly (coefficients k), P.ev X 0=y := by
  induction g with
  | coeff a => exact ⟨.c _ a,rfl⟩
  | var => exact ⟨.x,rfl⟩
  | add _ _ i j =>
    obtain ⟨s,rfl⟩ := i
    obtain ⟨t,rfl⟩ := j
    exact ⟨.add s t,rfl⟩
  | mul _ _ i j =>
    obtain ⟨s,rfl⟩ := i
    obtain ⟨t,rfl⟩ := j
    exact ⟨.mul s t,rfl⟩

variable {C : E104Plane.Chart (coefficients K)}

theorem carry (i : InBase k K) (ex : C.At x y) (v : E104Plane.Poly (coefficients k)) :
    C.At (v.ev x 0) (v.ev y 0) := by
  induction v with
  | c _ a => exact C.atCoeff (i a)
  | x => exact ex
  | y => exact C.atCoeff K.zero
  | add _ _ j h => exact C.atAdd j h
  | sub _ _ j h => exact C.atSub j h
  | mul _ _ j h => exact C.atMul j h

theorem represent (w : E104Plane.Poly (coefficients k)) :
    Gen k X (w.ev X 0) := by
  obtain ⟨l,m,e⟩ := lineRep w X
  rw [←e]
  exact genOfOver X m

theorem carryList (i : InBase k K) (x : C.At p.1 q.1) (y : C.At p.2 q.2)
    (f : PlaneFree k q) {l : List F} (m : Jets.Coeff k p.1 l) :
    ∃ r, Jets.Coeff k q.1 r ∧ C.At (horner p.2 l) (horner q.2 r) ∧
      (Active l → Active r) := by
  induction l with
  | nil => exact ⟨[],by intro z e; contradiction,C.atCoeff K.zero,fun e => e⟩
  | cons z l ih =>
    obtain ⟨r,d,h,t⟩ := ih m.tail
    obtain ⟨P,e⟩ := present (m _ List.mem_cons_self)
    refine ⟨P.ev q.1 0::r,?_,?_,?_⟩
    · intro w b
      rcases List.mem_cons.mp b with rfl|b
      · exact represent P
      · exact d _ b
    · rw [horner,horner,←e]
      exact C.atAdd (carry i x P) (C.atMul y h)
    · intro g
      apply Active.cons_iff.mpr
      rcases Active.cons_iff.mp g with a|a
      · left
        have tr : Paired.Trans (coefficients k) q.1 :=
          transIff.mpr (fun z => f.2 (single_iff.mp (closure.mono hull.left z)))
        exact fun u => a (e.symm.trans (tr.line P u p.1))
      · exact .inr (t a)

theorem noCollapse (i : InBase k K) (x : C.At p.1 q.1) (y : C.At p.2 q.2)
    (f : PlaneFree k q) (d : Dep k p.1 p.2) : False := by
  obtain ⟨l,c,a,e⟩ := d
  obtain ⟨r,m,h,t⟩ := carryList i x y f c
  rw [e] at h
  exact f.1 ⟨r,m,t a,C.unique h (C.atCoeff K.zero)⟩

end UnitCircleNetwork.T4.QE.Velocity
namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired
variable {F : Type} [Field F] {k K : Chords.Base F} {p q : Pt F} {X Y T a b c u v x y n : F}

structure Focus (k K : Chords.Base F) (p q : Pt F) (n T : F) : Prop where
  sub : InBase k K
  /-- K will be the relative algebraic closure of k(q). -/
  kc : RelClosed (coefficients K)
  inv : K.inverses
  qx : K.mem q.1
  qy : K.mem q.2
  free : PlaneFree k q
  dep : Dep k p.1 p.2
  tr : Paired.Trans (coefficients K) n
  x : (p.1-q.1)*T=n*n
  y : (p.2-q.2)*(T+n)=0-1

theorem atZero {C : E104Plane.Chart (coefficients K)}
    (r : C.At a b) (s : C.At (x*a) 0) (nz : b≠0) : C.At x 0 := by
  have z : a≠0 := fun e => nz (C.unique (e ▸ r) (C.atCoeff K.zero))
  have h := C.atMul s (C.atInv r nz)
  rw [Field.div_eq_mul_inv,show x*a*(1*a⁻¹)=x by have := Field.mul_inv_cancel z;grind,
    show 0*(1/b)=0 by grind] at h
  exact h

theorem Focus.pole (g : Focus k K p q n T)
    {P Q : E104Plane.Poly (coefficients K)}
    (e : T*Q.ev n 0=P.ev n 0) (m : K.mem a)
    (z : Q.ev a 0=0) : P.ev a 0=0 := by
  let C := Paired.axis g.tr m
  have den : C.At (Q.ev n 0) 0 := by
    have hs : C.At (Q.ev n 0) (Q.ev a 0) := C.atPoly Q
    rwa [z] at hs
  have num : C.At (P.ev n 0) (P.ev a 0) := C.atPoly P
  have X : C.At n a := C.atPoly .x
  apply Classical.byContradiction
  intro ne
  have one := C.atMul (C.atMul X X) den
  rw [show n*n*Q.ev n 0=(p.1-q.1)*P.ev n 0 by rw [←e,←g.x];grind,
    show a*a*0=0 by grind] at one
  have two := C.atMul (C.atCoeff (K.sub K.zero K.one)) den
  rw [show (0-1)*Q.ev n 0=(p.2-q.2)*(P.ev n 0+n*Q.ev n 0) by
    rw [←e,←g.y];grind,show (0-1)*0=(0:F) by grind] at two
  have x := C.atAdd (C.atCoeff g.qx) (atZero num one ne)
  have y := C.atAdd (C.atCoeff g.qy) (atZero (C.atAdd num (C.atMul X den)) two (by grind))
  rw [show q.1+(p.1-q.1)=p.1 by grind,show q.1+0=q.1 by grind] at x
  rw [show q.2+(p.2-q.2)=p.2 by grind,show q.2+0=q.2 by grind] at y
  exact noCollapse g.sub x y g.free g.dep

theorem Focus.regular (g : Focus k K p q n T) (cl : T3Fiber.Closed F) (inf : Unbounded F)
    (h : (hull K [n]).mem T) : Gen K n T := by
  obtain ⟨d,u,w,z⟩ := (Extension.rational h).rational
  obtain ⟨P,v⟩ := present z
  obtain ⟨Q,t⟩ := present u
  have r : Q.ev n 0≠0 := by rw [t]; exact w
  have e : T*Q.ev n 0=P.ev n 0 := by rw [t,v];grind
  clear z w d t v u
  obtain ⟨j,b⟩ := Cut.horizontalOne Q 0
  induction j generalizing Q P with
  | zero =>
    have m : K.mem (Q.ev n 0) := by rw [show Q.ev n 0 = Q.ev 0 0 from b n 0]; exact Q.coeff K.zero K.zero
    obtain ⟨y,i,yq⟩ := g.inv m r
    rw [show T=P.ev n 0*y by grind]
    exact (represent P).mul (.coeff i)
  | succ j ih =>
    by_cases root : ∃ a, Q.ev a 0=0
    · obtain ⟨a,z⟩ := root
      have m := Cut.inGround g.kc r z
      obtain ⟨R,r'⟩ := Cut.divideX Q m
      obtain ⟨S,s'⟩ := Cut.divideX P m
      have qr := r' n 0
      have ps := s' n 0
      have nz := g.tr.ne m
      have zp := g.pole e m z
      exact ih (Q:=R) (P:=S) (by grind) (by grind)
        (Cut.quotientDeg inf b (Cut.horizontalOne R 0) (a:=a) (fun x => r' x 0))
    · have c := Cut.constantOfNoRoot cl ⟨_,b⟩ (fun x v => root ⟨x,v⟩) n
      have m : K.mem (Q.ev n 0) := by rw [c];exact Q.coeff K.zero K.zero
      obtain ⟨y,i,yq⟩ := g.inv m r
      rw [show T=P.ev n 0*y by grind]
      exact (represent P).mul (.coeff i)

end UnitCircleNetwork.T4.QE.Velocity
namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired
variable {F : Type} [Field F] {k K : Chords.Base F} {p q : Pt F} {X Y T a b c u v x y n : F}

theorem inverse {L : Chords.Base F} (i : L.inverses) (h : L.mem x) (v : x≠0) :
    L.mem x⁻¹ := by
  obtain ⟨y,w,e⟩ := i h v
  have := Field.mul_inv_cancel v
  rw [show x⁻¹=y by grind]
  exact w

theorem polySplit (g : Gen K n T) :
    ∃ a b, K.mem a ∧ Gen K n b ∧ T=a+n*b := by
  obtain ⟨l,o,h⟩ := genRep (B:=coefficients K) g
  cases l with
  | nil =>
    exact ⟨0,0,K.zero,.zero,by rw [←h,horner];grind⟩
  | cons a l =>
    exact ⟨a,horner n l,o a List.mem_cons_self,genOfOver n o.tail,h.symm⟩

theorem constantPoly (b : K.mem a) (m : Gen K n (a*n⁻¹))
    (t : Paired.Trans (coefficients K) n) : a=0 := by
  have nn := t.ne (show (coefficients K).mem 0 from K.zero)
  obtain ⟨Q,w⟩ := present m
  let C := Paired.axis t K.zero
  have h : C.At (n*Q.ev n 0) (0*Q.ev 0 0) := C.atMul (C.atPoly .x) (C.atPoly Q)
  rw [w,show n*(a*n⁻¹)=a by have := Field.mul_inv_cancel nn;grind] at h
  have := C.unique (C.atCoeff b) h
  grind

theorem doublePoly (tr : Paired.Trans (coefficients K) n)
    (g : Gen K n T) (f : Gen K n⁻¹ T) : K.mem T := by
  obtain ⟨l,o,e⟩ := genRep (B:=coefficients K) f
  rw [←e] at g ⊢
  clear f e
  have nn := tr.ne (show (coefficients K).mem 0 from K.zero)
  induction l with
  | nil => exact K.zero
  | cons a l ih =>
    have m : K.mem a := o _ List.mem_cons_self
    have v := g.sub (Gen.coeff m)
    rw [horner,show a+n⁻¹*horner n⁻¹ l-a=horner n⁻¹ l*n⁻¹ by grind] at v
    have r := Gen.var.mul v
    rw [show n*(horner n⁻¹ l*n⁻¹)=horner n⁻¹ l by
      have := Field.mul_inv_cancel nn;grind] at r
    have z := constantPoly (ih r o.tail) v tr
    rw [horner,z,show a+n⁻¹*0=a by grind]
    exact m

theorem atMostTwo (tr : Paired.Trans (coefficients K) n)
    (g : Gen K n T) (f : Gen K n⁻¹ (T*n⁻¹*n⁻¹)) :
    ∃ a b c, K.mem a ∧ K.mem b ∧ K.mem c ∧ T=a+b*n+c*n*n := by
  obtain ⟨a,v,k,p,e⟩ := polySplit g
  obtain ⟨b,c,u,q,r⟩ := polySplit p
  have ni := Field.mul_inv_cancel (tr.ne (show (coefficients K).mem 0 from K.zero))
  have z := f.sub (((Gen.coeff k).mul Gen.var).mul Gen.var)
  have w := z.sub ((Gen.coeff u).mul Gen.var)
  rw [show T*n⁻¹*n⁻¹-a*n⁻¹*n⁻¹-b*n⁻¹=c by grind] at w
  exact ⟨_,_,_,k,u,doublePoly tr q w,by grind⟩

def turnT (T n : F) := (0-T-n)*n⁻¹*n⁻¹

theorem Focus.ne (g : Focus k K p q n T) : n≠0 :=
  g.tr.ne K.zero

theorem Focus.flip (g : Focus k K p q n T) (d : Dep k p.2 p.1) :
    Focus k K p.swap q.swap n⁻¹ (turnT T n) := by
  have ni := Field.mul_inv_cancel g.ne
  have tr : Paired.Trans (coefficients K) n⁻¹ := by
    apply transIff.mpr
    intro e
    have u := e.inv (by grind)
    rw [Field.inv_inv] at u
    exact transIff.mp g.tr u
  have x := g.x
  have y := g.y
  refine ⟨g.sub,g.kc,g.inv,g.qy,g.qx,⟨g.free.2,g.free.1⟩,d,tr,?_,?_⟩
  · change (p.2-q.2)*_=_
    unfold turnT
    grind
  · change (p.1-q.1)*_=_
    unfold turnT
    grind

theorem Focus.small (g : Focus k K p q n T) (d : Dep k p.2 p.1)
    (cl : T3Fiber.Closed F) (inf : Unbounded F) (h : (hull K [n]).mem T) :
    ∃ a b c, K.mem a ∧ K.mem b ∧ K.mem c ∧ T=a+b*n+c*n*n := by
  have ni := Field.mul_inv_cancel g.ne
  let R := hull K [n⁻¹]
  have x : R.mem n⁻¹ := hull.head
  have y := inverse (L:=R) Jets.generated.inv x (by grind)
  rw [Field.inv_inv] at y
  have z : R.mem T := hull.inc hull.left Jets.generated.inv
    (fun _ e => (List.mem_singleton.mp e).symm ▸ y) h
  have r : R.mem (turnT T n) := R.mul (R.mul (R.sub (R.sub R.zero z) y) x) x
  have u := (g.flip d).regular cl inf r
  have w := (Gen.zero.sub u).sub (Gen.var)
  rw [show 0-turnT T n-n⁻¹=T*n⁻¹*n⁻¹ by unfold turnT;grind] at w
  exact atMostTwo g.tr (g.regular cl inf h) w

end UnitCircleNetwork.T4.QE.Velocity
namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired
variable {F : Type} [Field F] {k K : Chords.Base F} {p q : Pt F} {X Y T a b c u v x y n : F}

theorem determinant [IsCharP F 0] {D E : Motion F} (d : Dep k p.1 p.2)
    (s : Kills k D) (t : Kills k E) :
    E.d p.1 * D.d p.2 = D.d p.1 * E.d p.2 := by
  obtain ⟨c,_,r⟩ := d.slope charZero (S:=hull k (xy p)) hull.left
    Jets.generated.inv hull.head (hull.right (List.mem_cons_of_mem _ List.mem_cons_self))
  rw [r D s,r E t]
  grind

theorem Focus.linear (g : Focus k K p q n T) (D : Motion F) :
    D.d p.1 * (T*T) = D.d q.1*(T*T)+D.d n*(2*n*T)-n*n*D.d T ∧
    D.d p.2 * ((T+n)*(T+n)) = D.d q.2*((T+n)*(T+n))+D.d T+D.d n := by
  have x := g.x
  have y := g.y
  have f := congrArg D.d x
  have h := congrArg D.d y
  rw [D.mul,D.sub,D.mul] at f
  rw [D.mul,D.sub,D.add,D.sub,D.zero,D.one] at h
  constructor
  · have := congrArg (·*T) f
    have := congrArg (·*D.d T) x
    grind
  · have := congrArg (·*(T+n)) h
    have := congrArg (·*(D.d T+D.d n)) y
    grind

theorem Focus.eq [IsCharP F 0] (g : Focus k K p q n T) {D E : Motion F}
    (d : Kills K D) (td : D.d n=1)
    (e : Kills k E) (te : E.d n=0) (x : E.d q.1=1) (y : E.d q.2=0) :
    T*T*(1+D.d T) = n*(n+2*T)*E.d T := by
  have dd : Kills k D := fun w => d (g.sub w)
  have w := determinant (p:=p) g.dep dd e
  have l := g.linear D
  have r := g.linear E
  rw [d g.qx,d g.qy,td] at l
  rw [x,y,te] at r
  have cross : (E.d p.1*(T*T))*(D.d p.2*((T+n)*(T+n))) =
      (D.d p.1*(T*T))*(E.d p.2*((T+n)*(T+n))) := by
    rw [show (E.d p.1*(T*T))*(D.d p.2*((T+n)*(T+n))) =
        E.d p.1*D.d p.2*((T*T)*((T+n)*(T+n))) by grind,w]
    grind
  rw [l.1,l.2,r.1,r.2] at cross
  grind

theorem Focus.fields [IsCharP F 0] (g : Focus k K p q n T) :
    ∃ D E : Motion F, Kills K D ∧ D.d n=1 ∧ Kills k E ∧ E.preserves K ∧
       E.d n=0 ∧ E.d q.1=1 ∧ E.d q.2=0 := by
  have z : ¬Dep K 0 n := transIff.mp g.tr
  obtain ⟨D,d,f⟩ := Extension.variation charZero K n z
  have m : InBase (hull k [q.2]) K :=
    hull.inc g.sub g.inv (fun _ e => (List.mem_singleton.mp e).symm ▸ g.qy)
  obtain ⟨E,e,h,w,u⟩ := Extension.preserving charZero m g.inv g.qx
    (fun e => g.free.2 (single_iff.mp e)) z
  exact ⟨D,E,d,f,fun y => e (hull.left y),h,w,u,e hull.head⟩

end UnitCircleNetwork.T4.QE.Velocity
namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired
variable {F : Type} [Field F] {k K : Chords.Base F} {p q : Pt F} {X Y T a b c u v x y n : F}

theorem Focus.coeff [IsCharP F 0] (g : Focus k K p q n T)
    (ma : K.mem a) (mb : K.mem b) (mc : K.mem c) (e : T=a+b*n+c*n*n) :
    1+b=0 := by
  obtain ⟨D,E,d,h,r,s,f,v,w⟩ := g.fields
  have dd : D.d T = b+c*n+c*n := by
    rw [e]
    simp only [D.add,D.mul,d ma,d mb,d mc,h]
    grind
  have ee : E.d T = E.d a+E.d b*n+E.d c*n*n := by
    rw [e]
    simp only [E.add,E.mul,f]
    grind
  let C := Paired.axis g.tr K.zero
  have z : C.At n 0 := C.atPoly .x
  have one := C.atCoeff (show (coefficients K).mem 1 from K.one)
  have aa := C.atCoeff (show (coefficients K).mem a from ma)
  have bb := C.atCoeff (show (coefficients K).mem b from mb)
  have cc := C.atCoeff (show (coefficients K).mem c from mc)
  have u : C.At T a := by
    rw [e]
    have j := C.atAdd (C.atAdd aa (C.atMul bb z)) (C.atMul (C.atMul cc z) z)
    rwa [show a+b*0+c*0*0=a by grind] at j
  have t : C.At (1+D.d T) (1+b) := by
    rw [dd]
    have j := C.atAdd one (C.atAdd (C.atAdd bb (C.atMul cc z)) (C.atMul cc z))
    rwa [show b+c*0+c*0=b by grind] at j
  have y : C.At (E.d T) (E.d a) := by
    rw [ee]
    have j := C.atAdd (C.atAdd (C.atCoeff (s ma)) (C.atMul (C.atCoeff (s mb)) z))
      (C.atMul (C.atMul (C.atCoeff (s mc)) z) z)
    rwa [show E.d a+E.d b*0+E.d c*0*0=E.d a by grind] at j
  have eq := g.eq d h r f v w
  have two : C.At 2 2 := by
    rw [show (2:F)=1+1 by grind]
    exact C.atAdd one one
  by_cases az : a=0
  · have j : C.At (b+c*n) b := by
      have j := C.atAdd bb (C.atMul cc z)
      rwa [show b+c*0=b by grind] at j
    have hh := C.atMul (C.atMul j j) t
    have h2 := C.atMul (C.atAdd one (C.atMul two j)) y
    have nn := g.ne
    have val : (b+c*n)*(b+c*n)*(1+D.d T)=(1+2*(b+c*n))*E.d T := by
      have x : T=n*(b+c*n) := by grind
      rw [x] at eq
      have di := Field.mul_inv_cancel nn
      have := congrArg (·*n⁻¹*n⁻¹) eq
      grind
    rw [val] at hh
    have m := C.unique hh h2
    have ea : E.d a=0 := az ▸ E.zero
    by_cases bz : b=0
    · have h1 := g.linear D
      rw [d g.qx,d g.qy,h,dd] at h1
      have tn : T≠0 := by have := g.x;grind
      have dx : D.d p.1=0 := by
        have dj := Field.mul_inv_cancel tn
        have t2 : T=c*n*n := by grind
        have l := congrArg (·*T⁻¹*T⁻¹) h1.1
        grind
      have dy := g.dep.kill charZero (fun x => d (g.sub x)) dx
      have b0 : 1+D.d T=0 := by grind
      rw [b0] at t
      have := C.unique t (C.atCoeff K.zero)
      grind
    · grind
  · have hh := C.atMul (C.atMul u u) t
    have h2 := C.atMul (C.atMul z (C.atAdd z (C.atMul two u))) y
    rw [eq] at hh
    have := C.unique hh h2
    grind

theorem Focus.impossible [IsCharP F 0] (g : Focus k K p q n T)
    (d : Dep k p.2 p.1) (cl : T3Fiber.Closed F) (inf : Unbounded F)
    (h : (hull K [n]).mem T) : False := by
  obtain ⟨a,b,c,ma,mb,mc,e⟩ := g.small d cl inf h
  have h₁ := g.coeff ma mb mc e
  have ni := Field.mul_inv_cancel g.ne
  have h₂ := (g.flip d).coeff (K.sub K.zero mc) (K.sub (K.sub K.zero mb) K.one) (K.sub K.zero ma)
    (by unfold turnT; grind)
  grind


end UnitCircleNetwork.T4.QE.Velocity
namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired
variable {F : Type} [Field F] {k K : Chords.Base F} {p q : Pt F} {X Y T a b c u v x y n : F}

open Chords.Jets.RowWeb
variable {D E M : Motion F} {l : List F}

theorem hullKills (h : Kills k D) (t : ∀ z, z∈l → D.d z=0) :
    Kills (hull k l) D := fun g => hull.inc (B:=Jets.constants D) h (constantsInv D) t g

theorem hullPreserves (h : D.preserves k) (t : ∀ z, z∈l → D.d z=0) :
    D.preserves (hull k l) := by
  let L := hull k l
  have i : InBase L (diffSub L D) := by
    refine hull.inc (B:=diffSub L D) (fun m => ⟨hull.left m,hull.left (h m)⟩) (diffSubInv generated.inv) ?_
    intro z m
    exact ⟨hull.right m,show L.mem (D.d z) by rw [t z m];exact L.zero⟩
  intro z m
  exact (i m).2

theorem Axis.rat (s : Axis k K q n D) : D.preserves (hull K [n]) :=
  hullPreserves s.stable (fun _ e => (List.mem_singleton.mp e).symm ▸ s.dn)

theorem Axis.chain [IsCharP F 0] (s : Axis k K q n D) (t : Axis k K q.swap n E)
    (gen : InBase K (closure (hull k (xy q))))
    (m : Kills k M) (w : M.d n=0) (y : (hull K [n]).mem x) :
    M.d x=M.d q.1 * D.d x+M.d q.2*E.d x := by
  let L := reduce (reduce M D (M.d q.1)) E (M.d q.2)
  have a : Kills k L := reduce.kill (reduce.kill m s.fix _) t.fix _
  have u : E.d q.1=0 := t.dy
  have v : E.d q.2=1 := t.dx
  have b : Kills (hull k (xy q)) L := by
    apply hullKills a
    intro z k0
    rcases List.mem_cons.mp k0 with rfl|k0
    · simp only [L,reduce,s.dx,u]; grind
    · rw [List.mem_singleton.mp k0]
      simp only [L,reduce,s.dy,v]; grind
  have c : Kills K L := fun r => closureKilled b charZero (gen r)
  have d : Kills (hull K [n]) L := by
    apply hullKills c
    intro z k0
    rw [List.mem_singleton.mp k0]
    simp only [L,reduce,w,s.dn,t.dn]; grind
  have e := d y
  simp only [L,reduce] at e
  grind


end UnitCircleNetwork.T4.QE.Velocity
namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired
variable {F : Type} [Field F] {k K : Chords.Base F} {p q : Pt F} {X Y T a b c u v x y n : F}

open Chords.Jets.RowWeb
variable {tau : F} {D E M : Motion F}
structure Pencil (k K : Chords.Base F) (p q : Pt F) (u n : F) : Prop where
  sub : InBase k K
  kc : RelClosed (coefficients K)
  inv : K.inverses
  qx : K.mem q.1
  qy : K.mem q.2
  gen : InBase K (closure (hull k (xy q)))
  free : PlaneFree k q
  dep : Dep k p.1 p.2
  rev : Dep k p.2 p.1
  tr : ¬Dep K 0 n
  px : ¬Dep k n p.1
  ux : ¬Dep (hull k [p.1,n]) 0 u
  ne : u≠n
  x : p.1-q.1=u-n
  y : (p.2-q.2)*u*n=n-u

theorem Pencil.flow [IsCharP F 0] (g : Pencil k K p q u n) :
    ∃ M, Kills k M ∧ M.d p.1=0 ∧ M.d n=0 ∧ M.d u=1 ∧
      M.d q.1=0-1 ∧ u*u*M.d q.2=1 := by
  obtain ⟨M,m,h⟩ := Extension.variation charZero _ _ g.ux
  have a : Kills k M := fun e => m (hull.left e)
  have b := m hull.head
  have c : M.d n=0 := m (hull.right (List.mem_cons_of_mem _ List.mem_cons_self))
  have d := g.dep.kill charZero a b
  have x := congrArg M.d g.x
  have y := congrArg M.d g.y
  rw [M.sub,M.sub] at x
  rw [M.mul,M.mul,M.sub,M.sub] at y
  have t := g.y
  have z : n≠0 := fun e => g.tr (e.symm ▸ Gen.zero.dep)
  have j := Field.mul_inv_cancel z
  refine ⟨M,a,b,c,h,by grind,?_⟩
  have := congrArg (·*u*n⁻¹) y
  grind

theorem Pencil.contains [IsCharP F 0] (g : Pencil k K p q u n)
    (l : Dep k p.1 tau) (v : (hull K [n]).mem tau) (f : ¬Dep k 0 tau) :
    (hull K [n]).mem u := by
  obtain ⟨D,d⟩ := Axis.ofFree (q:=q) g.sub g.inv g.qx g.qy g.free.2 g.tr
  obtain ⟨E,e⟩ := Axis.ofFree (q:=q.swap) g.sub g.inv g.qy g.qx g.free.1 g.tr
  obtain ⟨M,m,a,b,c,h,j⟩ := g.flow
  have ratio : u*u*D.d tau=E.d tau := by
    have r := d.chain e g.gen m b v
    have z := l.kill charZero m a
    have := congrArg (u*u*·) r
    grind
  have nz : D.d tau≠0 := by
    intro zero
    obtain ⟨J,i,jn,jp⟩ := RowWeb.axis charZero g.px
    have r := d.chain e g.gen i jn v
    have t := (l.exchange f).kill charZero i (by grind)
    grind
  let R := hull K [n]
  have di := Field.mul_inv_cancel nz
  have u2 : R.mem (u*u) := by
    rw [show u*u=E.d tau*(D.d tau)⁻¹ by grind]
    exact R.mul (e.rat v) (inverse generated.inv (d.rat v) nz)
  have eq := d.chain e g.gen m b u2
  rw [M.mul,c] at eq
  have ne : 2*(u*u)≠0 := by grind
  have hi := Field.mul_inv_cancel ne
  have coeff : R.mem (2*(u*u)) := by
    rw [show (2:F)=1+1 by grind];exact R.mul (R.add R.one R.one) u2
  have w := congrArg (u*u*·) eq
  have val : u=(E.d (u*u)-u*u*D.d (u*u))*(2*(u*u))⁻¹ := by
    have q0 : 2*(u*u)*u=E.d (u*u)-u*u*D.d (u*u) := by grind
    rw [←q0]
    grind
  rw [val]
  exact R.mul (R.sub (e.rat u2) (R.mul u2 (d.rat u2))) (inverse generated.inv coeff ne)

theorem Pencil.constant [IsCharP F 0] (g : Pencil k K p q u n)
    (cl : T3Fiber.Closed F) (inf : Unbounded F)
    (l : Dep k p.1 tau) (v : (hull K [n]).mem tau) : Dep k 0 tau := by
  apply Classical.byContradiction
  intro f
  have mu := g.contains l v f
  let R := hull K [n]
  have mn : R.mem n := hull.head
  let T := n*n*(u-n)⁻¹
  have z : u-n≠0 := by have := g.ne;grind
  have m : R.mem T := R.mul (R.mul mn mn) (inverse generated.inv (R.sub mu mn) z)
  have iw := Field.mul_inv_cancel z
  have e : Focus k K p q n T := by
    refine ⟨g.sub,g.kc,g.inv,g.qx,g.qy,g.free,g.dep,transIff.mpr g.tr,?_,?_⟩
    · rw [g.x]
      unfold T
      grind
    · have y := g.y
      have t : T+n=n*u*(u-n)⁻¹ := by unfold T;grind
      rw [t]
      have := congrArg (·*(u-n)⁻¹) y
      grind
  exact e.impossible g.rev cl inf m


end UnitCircleNetwork.T4.QE.Velocity
namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired
variable {F : Type} [Field F] {k K : Chords.Base F} {p q : Pt F} {X Y T a b c u v x y n : F}

open Chords.Jets.RowWeb
variable {D E M : Motion F} {l : List F}

theorem pairIncl {l : List F} (i : InBase k K) (j : K.inverses) (a : K.mem x) (b : K.mem y)
    (c : ∀ t, t∈l → K.mem t) : InBase (hull k (x::y::l)) K := by
  apply hull.inc i j
  intro z e
  rcases List.mem_cons.mp e with rfl|e
  · exact a
  rcases List.mem_cons.mp e with rfl|e
  · exact b
  exact c z e

theorem insideOver (i : InBase k K) (a : Dep k x y) : Dep K x y :=
  single_iff.mp (closure.mono (hull.grow i) (single_iff.mpr a))

theorem pairOver (a : Dep k x y) (b : Dep k y x) :
    InBase (frame k (x,y)) (closure (hull k [y])) ∧
      InBase (frame k (x,y)) (closure (hull k [x])) :=
  ⟨closure.join (pairSimple (incTrans hull.left closure.incl) relativeInv
      (single_iff.mpr b) (closure.incl hull.head)),
   closure.join (pairSimple (incTrans hull.left closure.incl) relativeInv
      (closure.incl hull.head) (single_iff.mpr a))⟩

theorem unstack (g : ¬Dep k 0 n) (f : PlaneFree (hull k [n]) q) :
    ¬Dep (frame k q) 0 n := by
  intro e
  have d : Dep (hull k [q.2]) q.1 n := in_one (x:=q.1) (l:=[q.2]) e.flatten
  have nn : ¬Dep (hull k [q.2]) 0 n := by
    intro a
    have t := (single_iff.mp a).exchange g
    exact f.1 (single_iff.mp (closure.mono hull.left (single_iff.mpr t)))
  have h := (d.exchange nn).over (B:=hull k [q.2,n]) (hull.inc hull.left generated.inv
    (fun _ v => (List.mem_singleton.mp v).symm ▸ hull.head))
      (hull.right (List.mem_cons_of_mem _ List.mem_cons_self))
  exact f.2 (in_one h)

theorem turnExchange (i : ¬Dep k n p.1) (j : ¬Dep (hull k [p.1,n]) 0 u) :
    ¬Dep (hull k [u,n]) 0 p.1 :=
  fun d => j ((in_one d).exchange (fun z => i (single_iff.mp z)) |>.over
      (B:=hull k [p.1,n]) hull.tail hull.head)


end UnitCircleNetwork.T4.QE.Velocity
namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired
variable {F : Type} [Field F] {k K : Chords.Base F} {p q : Pt F} {X Y T a b c u v x y n : F}

open Chords.Jets.RowWeb

theorem realize [IsCharP F 0]
    (d : Dep k p.1 p.2) (e : Dep k p.2 p.1)
    (nn : ¬Dep k 0 n) (px : ¬Dep k n p.1) (ux : ¬Dep (hull k [p.1,n]) 0 u)
    (ne : u≠n) (a : p.1-q.1=u-n) (b : (p.2-q.2)*u*n=n-u) :
    Pencil k (frame k q) p q u n := by
  have nz : n≠0 := fun z => nn (z.symm ▸ Gen.zero.dep)
  have ni := Field.mul_inv_cancel nz
  obtain ⟨M,m,mu⟩ := Extension.variation charZero _ _ ux
  obtain ⟨J,j,jx⟩ := Extension.variation charZero _ _ (turnExchange (p:=p) px ux)
  have mm : Kills (hull k [n]) M := fun u => m (hull.tail u)
  have jj : Kills (hull k [n]) J := fun u => j (hull.tail u)
  have kM : Kills k M := fun z => mm (hull.left z)
  have kJ : Kills k J := fun z => jj (hull.left z)
  have mx := m hull.head
  have mn := mm hull.head
  have jn := jj hull.head
  have ju := j hull.head
  have my := d.kill charZero kM mx
  have jxy : M.d (J.d p.2)=0 := by
    have h := d.kill charZero (bracket.kill kM kJ)
      (bracket.fixed mx jx)
    simp only [bracket,my,J.zero] at h
    grind
  have f : PlaneFree (hull k [n]) q := by
    apply twoFree mm jj
    have mq := congrArg M.d a
    have jq := congrArg J.d a
    rw [M.sub,M.sub] at mq
    rw [J.sub,J.sub] at jq
    have s := congrArg M.d b
    have t := congrArg J.d b
    rw [M.mul,M.mul,M.sub,M.sub] at s
    rw [J.mul,J.mul,J.sub,J.sub] at t
    have y : u*u*M.d q.2=1 := by
      have := congrArg (·*u*n⁻¹) s
      grind
    have l : J.d q.2=J.d p.2 := by grind
    intro h
    have w : u*u*J.d p.2=0-1 := by grind
    have v := congrArg M.d w
    rw [M.mul,M.mul,M.sub,jxy,mu,M.zero,M.one] at v
    grind
  exact ⟨frame.incl,frame.closed,relativeInv,frame.fst,frame.snd,fun h => h,
    f.weaken (incTrans hull.left closure.incl),d,e,unstack nn f,px,ux,ne,a,b⟩

theorem radialRatio [IsCharP F 0] (cl : T3Fiber.Closed F) (inf : Unbounded F)
    (d : Dep k p.1 p.2) (e : Dep k p.2 p.1)
    (px : ¬Dep k 0 p.1) (fre : PlaneFree (frame k p) (u,n))
    (ne : u≠n) (a : p.1-q.1=u-n) (b : (p.2-q.2)*u*n=n-u)
    (h : Dep k p.1 x) (r : (hull (frame k q) [n]).mem x) : Dep k 0 x := by
  have nn : ¬Dep (frame k p) 0 n :=
    fun δ => fre.1 (single_iff.mp (closure.mono hull.left δ))
  have m : InBase (hull k [p.1]) (frame k p) :=
    hull.inc frame.incl relativeInv (fun _ i => (List.mem_singleton.mp i).symm ▸ frame.fst)
  have src := realize (q:=q) d e (n:=n) (u:=u)
    (fun t => nn (closure.mono frame.incl t))
    (unstackOne px (fun t => nn (closure.mono m (single_iff.mpr t))))
    (fun t => fre.2 (single_iff.mp (closure.mono
      (pairSimple (incTrans frame.incl hull.left) generated.inv
        (hull.left frame.fst) hull.head) t))) ne a b
  exact src.constant cl inf h r


end UnitCircleNetwork.T4.QE.Velocity
