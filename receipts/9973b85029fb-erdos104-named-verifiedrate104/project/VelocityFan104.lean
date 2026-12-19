import VelocityScalar104
namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c : Pt F} {X Y T a b u v x y n : F}

open Chords.Jets.RowWeb
variable {D E M : Motion F} {l : List F} {z : F}


variable {H L : Chords.Base F}

theorem frame.inc (h : InBase k K) (x : K.mem p.1) (y : K.mem p.2)
    (i : RelClosed (coefficients K)) : InBase (frame k p) K := by
  intro t m
  exact i K.zero (closure.mono (pairSimple h i.inv x y) m)

theorem liftPoint (h : InBase k K) (x : overBase k p) : overBase K p := ⟨h x.1,h x.2⟩

theorem frame.mono (i : InBase k K) : InBase (frame k p) (frame K p) :=
  closure.mono (hull.grow i)

theorem frame.weaken (v : PlaneFree K p) (i : InBase k K) : PlaneFree k p :=
  v.weaken (incTrans i closure.incl)

theorem frame.inside (v : overBase (frame k q) p) : InBase (frame k p) (frame k q) :=
  frame.inc frame.incl v.1 v.2 frame.closed

theorem inAxis (d : Dep k p.1 p.2) : InBase (frame k p) (Jets.relative k p.1) := by
  intro t m
  have l : InBase (hull k (xy p)) (Jets.relative k p.1) :=
    pairSimple (fun h => (Gen.coeff h).dep) relativeInv Gen.var.dep d
  exact Dep.flatten (closure.mono l m)

theorem fixedRank (g : PlaneFree k q) (a : Dep k z q.1) (b : Dep k z q.2) : False := by
  have t := a.exchange (independentCoord g)
  exact g.1 (Dep.flatten (b.over (fun h => (Gen.coeff h).dep) t))

theorem freePull (g : PlaneFree k q) (h : overBase (frame k p) q) : PlaneFree k p := by
  refine ⟨fun d => fixedRank g (inAxis (p:=p) d h.1) (inAxis (p:=p) d h.2),?_⟩
  intro d
  have t : InBase (frame k p) (frame k p.swap) := closure.mono pairSwap
  exact fixedRank g (inAxis (p:=p.swap) d (t h.1)) (inAxis (p:=p.swap) d (t h.2))

theorem restack (g : PlaneFree k q) (d : ¬Dep (frame k q) 0 z) :
    PlaneFree (hull k [z]) q := by
  constructor
  · intro w
    have m : Dep (hull k [q.1]) z q.2 := in_one (x:=z)
      (closure.mono pairSwap (w.over (B:=hull k [q.1,z]) hull.tail hull.head))
    have y := m.exchange (fun t => g.1 (single_iff.mp t))
    exact d (y.over (B:=frame k q)
      (hull.inc frame.incl relativeInv (fun _ e => (List.mem_singleton.mp e).symm ▸ frame.fst))
      frame.snd)
  · intro w
    have m : Dep (hull k [q.2]) z q.1 := in_one (x:=z)
      (closure.mono pairSwap (w.over (B:=hull k [q.2,z]) hull.tail hull.head))
    have y := m.exchange (fun t => g.2 (single_iff.mp t))
    exact d (y.over (B:=frame k q)
      (hull.inc frame.incl relativeInv (fun _ e => (List.mem_singleton.mp e).symm ▸ frame.snd))
      frame.fst)

theorem recover (g : PlaneFree k q) (h : overBase (frame k p) q) :
    overBase (frame k q) p := by
  constructor
  · apply Classical.byContradiction
    intro a
    have r := restack g (fun b => a b.flatten)
    have x : InBase (frame k p) (closure (hull k [p.2,p.1])) := closure.mono pairSwap
    exact fixedRank r (in_one (x h.1)) (in_one (x h.2))
  · apply Classical.byContradiction
    intro a
    have r := restack g (fun b => a b.flatten)
    exact fixedRank r (in_one h.1) (in_one h.2)

theorem joinAxis (f : ¬Dep k 0 a) (h : ¬Dep k a b) : PlaneFree k (a,b) :=
  ⟨h,unstackOne f h⟩

theorem axisOfPair (f : ¬Dep k 0 a) (h : ¬Dep (frame k (a,b)) 0 z) :
    PlaneFree k (a,z) :=
  joinAxis f (fun t => h (t.over frame.incl frame.fst))

theorem freshAfter (g : PlaneFree k q) (f : ¬Dep (frame k q) 0 z) :
    PlaneFree (Jets.relative k z) q := by
  apply (restack g f).weaken
  intro t h
  exact single_iff.mpr h

theorem motionInverse [IsCharP F 0] (h : Kills k D) (v : overBase (closure k) p) :
    D.d p.1=0 ∧ D.d p.2=0 := by
  exact ⟨closureKilled h charZero v.1,closureKilled h charZero v.2⟩


end UnitCircleNetwork.T4.QE.Velocity
namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c : Pt F} {X Y T a b u v x y n : F}

open Chords.Jets.RowWeb
variable {D E M : Motion F} {l : List F} {z : F}


structure Jet (F : Type) where
  x : Pt F
  v : Pt F
  w : Pt F

abbrev Jet.field (P : Jet F) (k : Chords.Base F) := frame (frame k P.x) P.v
abbrev Jet.whole (P : Jet F) (k : Chords.Base F) := frame (P.field k) P.w

structure Spoke (P C : Jet F) : Prop where
  hit : Chords.on P.x C.x
  one : proj (P.x.1-C.x.1) P.v=proj (P.x.1-C.x.1) C.v
  two : proj (P.x.1-C.x.1) P.w=proj (P.x.1-C.x.1) C.w

structure Pairing (k : Chords.Base F) (P C : Jet F) : Prop extends Spoke P C where
  determined : overBase (C.field k) C.w
  free : PlaneFree (P.whole k) (P.x.1-C.x.1,C.v.2)

variable {P Q R C : Jet F} {t : F}

theorem pointOn (h : Chords.on p c) (m : overBase K p) (e : K.mem (p.1-c.1))
    (i : K.inverses) : overBase K c := by
  unfold Chords.on at h
  have nz : p.1-c.1≠0 := by grind
  have h₁ := Field.mul_inv_cancel nz
  constructor
  · have w := K.sub m.1 e
    rwa [show p.1-(p.1-c.1)=c.1 by grind] at w
  · have w := K.sub m.2 (inverse i e nz)
    rwa [show p.2-(p.1-c.1)⁻¹=c.2 by grind] at w

theorem backOn (h : Chords.on p c) (m : overBase K c) (e : K.mem (p.1-c.1))
    (i : K.inverses) : overBase K p := by
  have w := K.sub K.zero e
  rw [show 0-(p.1-c.1)=c.1-p.1 by grind] at w
  exact pointOn (Chords.symm h) m w i

theorem overProj (h : proj u p=proj u c) (m : overBase K p)
    (e : K.mem u) (v : K.mem c.2) : overBase K c := by
  have w := K.sub (K.add m.1 (K.mul (K.mul e e) m.2)) (K.mul (K.mul e e) v)
  unfold proj at h
  rw [show p.1+u*u*p.2-u*u*c.2=c.1 by grind] at w
  exact ⟨w,v⟩

theorem Jet.incl : InBase k (P.field k) := incTrans frame.incl frame.incl
theorem Jet.inc : InBase k (P.whole k) := incTrans Jet.incl frame.incl
theorem Jet.atX : overBase (P.field k) P.x :=
  ⟨frame.incl frame.fst,frame.incl frame.snd⟩
theorem Jet.atV : overBase (P.field k) P.v := ⟨frame.fst,frame.snd⟩

theorem Spoke.center (g : Spoke P C)
    (sub : InBase (P.field k) K) (cl : RelClosed (coefficients K))
    (a : K.mem (P.x.1-C.x.1)) (b : K.mem C.v.2) : InBase (C.field k) K := by
  have x := pointOn g.hit (liftPoint sub Jet.atX) a cl.inv
  have v := overProj g.one (liftPoint sub Jet.atV) a b
  intro _ m
  exact frame.inc (frame.inc (incTrans Jet.incl sub) x.1 x.2 cl) v.1 v.2 cl m

theorem Pairing.ofFree (h : Spoke P C) (d : overBase (C.field k) C.w)
    (q : overBase (C.field k) p) (f : PlaneFree (P.whole k) p) : Pairing k P C := by
  let L := frame (P.whole k) (P.x.1-C.x.1,C.v.2)
  have i : InBase (C.field k) L := h.center (k:=k) (K:=L) (incTrans frame.incl frame.incl)
    frame.closed frame.fst frame.snd
  exact ⟨h,d,freePull f (liftPoint i q)⟩

theorem projectDiff (m : D.d u=0) :
    D.d (proj u p)=proj u (D.atPt p) := by
  simp only [proj,D.add,D.mul,m,Motion.atPt];grind

theorem diffOn (g : Chords.on p c) (m : D.d p.1=0) (n : D.d p.2=0)
    (u : D.d (p.1-c.1)=0) : D.d c.1=0 ∧ D.d c.2=0 := by
  rw [D.sub,m] at u
  have t := D.squared g
  unfold Chords.on at g
  grind

theorem diffProj (g : proj u p=proj u q) (m : D.d u=0)
    (a : D.d p.1=0) (b : D.d p.2=0) (c : D.d q.2=0) : D.d q.1=0 := by
  have t := congrArg D.d g
  simp only [proj,D.add,D.mul,m,a,b,c] at t
  grind

theorem Spoke.freeze [IsCharP F 0] (g : Spoke P C)
    (a : Kills (P.field k) D) (b : D.d (P.x.1-C.x.1)=0) (h : D.d C.v.2=0) :
    Kills (C.field k) D := by
  obtain ⟨x,y⟩ := diffOn g.hit (a Jet.atX.1) (a Jet.atX.2) b
  have q := diffProj g.one b (a Jet.atV.1) (a Jet.atV.2) h
  intro _ w
  exact frame.kills (frame.kills (fun m => a (Jet.incl m)) x y charZero) q h charZero w


end UnitCircleNetwork.T4.QE.Velocity
namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c : Pt F} {X Y T a b u v x y n : F}

open Chords.Jets.RowWeb
variable {D E M : Motion F} {l : List F} {z : F}


variable {P Q R C : Jet F} {t : F}

theorem adjustFree [IsCharP F 0] (h : ¬Dep k u t) (d : Kills K D)
    (i : InBase K k) :
    ∃ E, Kills K E ∧ E.d t=0 ∧ E.d u=D.d u ∧ ∀ x, k.mem x → E.d x=D.d x := by
  obtain ⟨J,j,v,r⟩ := RowWeb.axis charZero h
  have a : Kills K J := fun w => j (i w)
  exact ⟨clearAt D J t,clearAt.kill d a _,clearAt.zero D (by grind),
    clearAt.same v D _,fun x m => clearAt.same (j m) D _⟩

theorem freeExtend [IsCharP F 0] (h : PlaneFree k p) (d : Kills K D)
    (i : InBase K k) :
    ∃ E, Kills K E ∧ E.d p.1=0 ∧ E.d p.2=0 ∧ ∀ x, k.mem x → E.d x=D.d x := by
  obtain ⟨J,j,a⟩ := Extension.variation charZero k _ (independentCoord h)
  let M := clearAt D J p.1
  have m : Kills K M := clearAt.kill d (fun w => j (i w)) _
  obtain ⟨E,e,b,g,r⟩ := adjustFree h.1 m i
  exact ⟨E,e,g.trans (clearAt.zero _ (by grind)),b,
    fun x v => (r x v).trans (clearAt.same (j v) D _)⟩

theorem projectRule (e : proj u p=proj u q) (d : D.d u=0) :
    proj u (D.atPt p)=proj u (D.atPt q) := by
  rw [←projectDiff d,←projectDiff d,e]

theorem atPoint (w : ∀ t, K.mem t → D.d t=M.d t) (v : overBase K p) :
    D.atPt p=M.atPt p := Prod.ext (w _ v.1) (w _ v.2)

theorem known (d : Kills K M) (v : overBase K p) :
    M.atPt p=(0,0) := Prod.ext (d v.1) (d v.2)

theorem moves [IsCharP F 0] (i : InBase k K) (inv : K.inverses) (f : ¬Dep K 0 u)
    (m : overBase K p) (n : ¬ overBase (closure k) p) :
    ∃ D, Kills k D ∧ D.preserves K ∧ D.d u=0 ∧ proj u (D.atPt p)≠0 := by
  have ex : ∃ z, K.mem z ∧ ¬Dep k 0 z ∧ (z=p.1 ∨ z=p.2) := by
    by_cases a : Dep k 0 p.1
    · exact ⟨p.2,m.2,fun t => n ⟨a,t⟩,.inr rfl⟩
    · exact ⟨p.1,m.1,a,.inl rfl⟩
  obtain ⟨z,mz,tr,t⟩ := ex
  obtain ⟨J,j,st,du,dz⟩ := Extension.preserving charZero i inv mz tr f
  refine ⟨J,j,st,du,?_⟩
  intro e
  have v : J.atPt p=(0,0) := separate f ⟨st m.1,st m.2⟩ ⟨K.zero,K.zero⟩
    (e.trans (by simp only [proj];grind))
  simp only [Motion.atPt] at v
  grind

namespace Pairing
variable [IsCharP F 0] (h : Pairing k P C)
include h

theorem current : overBase (P.field k) P.w := by
  apply Classical.byContradiction
  intro e
  have mn : ¬overBase (closure (P.field k)) P.w :=
    fun v => e ⟨Dep.flatten v.1,Dep.flatten v.2⟩
  obtain ⟨D,d,_,_,w⟩ := moves frame.incl relativeInv (independentCoord h.free)
    (p:=P.w) (k:=P.field k) ⟨frame.fst,frame.snd⟩ mn
  obtain ⟨E,f,x,y,r⟩ := freeExtend h.free d frame.incl
  have c : Kills (C.field k) E := h.toSpoke.freeze f x y
  have a := projectRule h.two x
  have v : overBase (P.whole k) P.w := ⟨frame.fst,frame.snd⟩
  rw [atPoint r v,known c h.determined] at a
  exact w (a.trans (by simp only [proj];grind))

omit [IsCharP F 0] in
theorem wide : PlaneFree (P.field k) (P.x.1-C.x.1,C.v.2) :=
  frame.weaken h.free frame.incl

theorem curved (v : PlaneFree (frame k P.x) P.v) :
    ∃ t, (frame k P.x).mem t ∧ overBase (frame k P.x) (adjust t P.w P.v) := by
  obtain ⟨D,d,du,dx,dy⟩ := normalChange v (independentCoord h.wide)
  obtain ⟨M,m,q,r,g⟩ := adjustFree h.wide.1 d frame.incl
  have mx := (g _ Jet.atV.1).trans dx
  have my := (g _ Jet.atV.2).trans dy
  have u0 := r.trans du
  have p := diffOn h.hit (m frame.fst) (m frame.snd) u0
  have z := projectRule h.one u0
  simp only [proj,Motion.atPt] at z
  have w : M.d C.v.1=0 := by grind
  have cc : Kills (C.field k) M := frame.kills
    (frame.kills (fun x => m (frame.incl x)) p.1 p.2 charZero) w q charZero
  have a := projectRule h.two u0
  rw [known cc h.determined] at a
  simp only [proj,Motion.atPt] at a
  obtain ⟨t,f,n⟩ := scalar v (independentCoord h.wide) h.current m mx my (by grind)
  exact ⟨t,f.flatten,n.1.flatten,n.2.flatten⟩

end Pairing


end UnitCircleNetwork.T4.QE.Velocity
namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c : Pt F} {X Y T a b u v x y n : F}

open Chords.Jets.RowWeb
variable {D E M : Motion F} {l : List F} {z : F}


variable {P Q R C : Jet F} {t : F}

theorem baseCircle (h : Chords.on p c) :
    overBase (Jets.relative (frame k p) (p.1-c.1)) c :=
  pointOn h ⟨(Gen.coeff frame.fst).dep,(Gen.coeff frame.snd).dep⟩ Gen.var.dep relativeInv

theorem relClosed : RelClosed (coefficients (Jets.relative k u)) :=
  fun m e => Dep.flatten (e.over (B:=Jets.relative k u) (fun z => z) m)

theorem inputCircle (h : Chords.on p c) :
    InBase (frame k c) (Jets.relative (frame k p) (p.1-c.1)) :=
  frame.inc (fun a => (Gen.coeff (frame.incl a)).dep)
    (baseCircle h).1 (baseCircle h).2 relClosed

theorem outputCircle (h : Chords.on p c) :
    InBase (frame k p) (Jets.relative (frame k c) (p.1-c.1)) := by
  have m : overBase (Jets.relative (frame k c) (p.1-c.1)) p :=
    backOn h ⟨(Gen.coeff frame.fst).dep,(Gen.coeff frame.snd).dep⟩ Gen.var.dep relativeInv
  intro _ v
  exact frame.inc (fun a => (Gen.coeff (frame.incl a)).dep) m.1 m.2 relClosed v

theorem transSide (h : PlaneFree K p) (u : Chords.on p c) (e : overBase K c) :
    False := by
  have t := backOn u
    (K:=Jets.relative K (p.1-c.1)) ⟨(Gen.coeff e.1).dep,(Gen.coeff e.2).dep⟩
    Gen.var.dep relativeInv
  exact fixedRank h t.1 t.2

theorem normalRule (e : proj u p=proj u q) (d : D.d u=0)
    (m : D.d p.1=0) (n : D.d p.2=0) (a : D.d q.2=1) : D.d q.1=0-u*u := by
  have t := projectRule e d
  simp only [proj,Motion.atPt,m,n,a] at t
  grind

namespace Pairing
variable [IsCharP F 0] (h : Pairing k P C)
include h

theorem shiftT :
    ∃ J : Motion F, Kills (P.field k) J ∧ J.d (P.x.1-C.x.1)=0 ∧ J.d C.v.2=1 ∧
      Kills (frame k C.x) J ∧ J.d C.v.1=0-(P.x.1-C.x.1)*(P.x.1-C.x.1) ∧
        J.d C.w.1+(P.x.1-C.x.1)*(P.x.1-C.x.1)*J.d C.w.2=0 := by
  obtain ⟨J,j,r,v⟩ := RowWeb.axis charZero h.wide.1
  have m := diffOn h.hit (j Jet.atX.1) (j Jet.atX.2) r
  have i := projectRule h.two r
  rw [known j h.current] at i
  simp only [proj,Motion.atPt] at i
  exact ⟨J,j,r,v,frame.kills (fun e => j (Jet.incl e)) m.1 m.2 charZero,
    normalRule h.one r (j Jet.atV.1) (j Jet.atV.2) v,by grind⟩

theorem varying (v : ¬overBase (frame k P.x) P.v) :
    ∃ D : Motion F, Kills (frame k P.x) D ∧ D.preserves (P.field k) ∧
      D.d (P.x.1-C.x.1)=0 ∧ proj (P.x.1-C.x.1) (D.atPt P.v)≠0 := by
  exact moves frame.incl relativeInv (independentCoord h.wide) Jet.atV
    (fun e => v ⟨Dep.flatten e.1,Dep.flatten e.2⟩)

theorem full (v : ¬overBase (frame k P.x) P.v) :
    PlaneFree (Jets.relative (frame k P.x) (P.x.1-C.x.1)) C.v := by
  obtain ⟨J,j,ju,jv,_,jx,_⟩ := h.shiftT
  obtain ⟨D,d,_,du,dp⟩ := h.varying v
  have i := projectRule h.one du
  rw [i] at dp
  simp only [proj,Motion.atPt] at dp
  apply twoFree (D:=D) (E:=J)
  · exact fun t => Dep.kill t charZero d du
  · exact fun t => Dep.kill t charZero (fun p => j (frame.incl p)) ju
  · grind

end Pairing


end UnitCircleNetwork.T4.QE.Velocity
namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c : Pt F} {X Y T a b u v x y n : F}

open Chords.Jets.RowWeb
variable {D E M : Motion F} {l : List F} {z : F}


variable {P Q R C : Jet F} {t : F}
namespace Pairing
variable [IsCharP F 0] (h : Pairing k P C)
include h

theorem flat (fp : PlaneFree k P.x) (v : ¬overBase (frame k P.x) P.v) :
    ∃ t, Dep k 0 t ∧ overBase (frame k C.x) (adjust t C.w C.v) := by
  let u := P.x.1-C.x.1
  have fm := h.full v
  have i : InBase (hull (frame k C.x) [u]) (Jets.relative (frame k P.x) u) :=
    hull.inc (inputCircle h.hit) relativeInv
      (fun _ e => (List.mem_singleton.mp e).symm ▸ Gen.var.dep)
  have fn := frame.weaken fm i
  have fv := frame.weaken fn hull.left
  have u₀ : ¬Dep (frame k P.x) 0 u :=
    fun r => independentCoord h.wide (closure.mono frame.incl r)
  obtain ⟨s⟩ := sweep fp u₀ h.hit rfl
  have uu : ¬Dep (C.field k) 0 u := unstack s.loose fn
  obtain ⟨J,_,_,jv,f,jx,jw⟩ := h.shiftT
  obtain ⟨t,q,n⟩ := scalar fv uu h.determined f jx jv jw
  have r : (frame k C.x).mem t := q.flatten
  have a : overBase (frame k C.x) (adjust t C.w C.v) := ⟨Dep.flatten n.1,Dep.flatten n.2⟩
  refine ⟨t,?_,a⟩
  obtain ⟨D,d,h₁,du,dp⟩ := h.varying v
  have z := diffOn h.hit (d frame.fst) (d frame.snd) du
  have g : Kills (frame k C.x) D := frame.kills (fun m => d (frame.incl m)) z.1 z.2 charZero
  have e := projectRule h.two du
  have y := projectRule h.one du
  have m := g a.1
  have l := g a.2
  simp only [adjust,D.sub,D.mul,g r] at m l
  have x : proj u (D.atPt P.w)=t*proj u (D.atPt P.v) := by
    change proj (P.x.1-C.x.1) (D.atPt P.w)=t*proj (P.x.1-C.x.1) (D.atPt P.v)
    rw [e,y]
    simp only [proj,Motion.atPt]
    grind
  exact evenConstant fp frame.incl relativeInv (independentCoord h.wide) h.hit rfl
    (f:=D.atPt P.w) (g:=D.atPt P.v)
    ⟨h₁ h.current.1,h₁ h.current.2⟩ ⟨h₁ Jet.atV.1,h₁ Jet.atV.2⟩ r x dp

end Pairing


end UnitCircleNetwork.T4.QE.Velocity
namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c : Pt F} {X Y T a b u v x y n : F}

open Chords.Jets.RowWeb
variable {D E M : Motion F} {l : List F} {z : F}


variable {P Q R C : Jet F} {t : F} {r w : Pt F}

theorem commuteFrame (f : PlaneFree k p) (g : PlaneFree (frame k p) q) :
    PlaneFree (frame k q) p := by
  have h := independentCoord g
  have i : InBase (hull k [q.1]) (Jets.relative (frame k p) q.1) :=
    hull.inc (fun m => (Gen.coeff (frame.incl m)).dep) relativeInv
      (fun _ e => (List.mem_singleton.mp e).symm ▸ Gen.var.dep)
  have j : InBase (frame (hull k [q.1]) p) (Jets.relative (frame k p) q.1) :=
    frame.inc i (Gen.coeff frame.fst).dep (Gen.coeff frame.snd).dep relClosed
  have b : ¬Dep (frame (hull k [q.1]) p) 0 q.2 :=
    fun m => g.1 (Dep.flatten (closure.mono j m))
  have r := restack (restack f h) b
  have y : InBase (frame k q) (closure (hull (hull k [q.1]) [q.2])) := by
    apply closure.mono
    exact pairSimple (incTrans hull.left hull.left) generated.inv (hull.left hull.head) hull.head
  exact r.weaken y

theorem solveProj (i : K.inverses) (a : K.mem u) (b : K.mem n)
    (m : overBase K p) (v : overBase K q) (e : proj u p=proj u w)
    (f : proj n q=proj n w) (ne : u*u≠n*n) : overBase K w := by
  have h : u*u-n*n≠0 := by grind
  have y := K.mul (K.sub (K.add m.1 (K.mul (K.mul a a) m.2))
    (K.add v.1 (K.mul (K.mul b b) v.2))) (inverse i (K.sub (K.mul a a) (K.mul b b)) h)
  change K.mem ((proj u p-proj n q)*(u*u-n*n)⁻¹) at y
  have z : (proj u p-proj n q)*(u*u-n*n)⁻¹=w.2 := by
    rw [e,f]
    unfold proj
    have := Field.mul_inv_cancel h
    grind
  rw [z] at y
  exact overProj e m a y

theorem solveIntersection (f : PlaneFree k p) (g : Dep k p.1 t) (h : Dep k p.2 t) :
    Dep k 0 t := by
  apply Classical.byContradiction
  intro n
  exact fixedRank f (g.exchange n) (h.exchange n)

theorem radial (g : Spoke P C) (t : F) :
    proj (P.x.1-C.x.1) (adjust t P.w P.v) =
      proj (P.x.1-C.x.1) (adjust t C.w C.v) := by rw [adjust.proj,adjust.proj,g.one,g.two]

structure Controlled (k : Chords.Base F) (P Q C : Jet F) : Prop extends Spoke Q C where
  oneRule : overBase (frame k Q.x) Q.v
  twoRule : overBase (frame k Q.x) Q.w
  rich : PlaneFree (P.whole k) Q.x
  transv : (P.x.1-C.x.1)*(P.x.1-C.x.1)≠(Q.x.1-C.x.1)*(Q.x.1-C.x.1)

theorem Controlled.expand (v : Controlled k P Q C) (a : InBase k K)
    (cl : RelClosed (coefficients K)) (c : overBase K C.x) (x : K.mem (Q.x.1-C.x.1)) :
    InBase (frame k Q.x) K := by
  have t := backOn v.hit c x cl.inv
  intro z m
  exact frame.inc a t.1 t.2 cl m

theorem Controlled.adjusted (v : Controlled k P Q C) (a : InBase k K)
    (cl : RelClosed (coefficients K)) (c : overBase K C.x)
    (x : K.mem (Q.x.1-C.x.1)) (b : K.mem t) :
    overBase K (adjust t Q.w Q.v) :=
  adjust.mem b (liftPoint (v.expand a cl c x) v.twoRule)
    (liftPoint (v.expand a cl c x) v.oneRule)

theorem Controlled.distinct (v : Controlled k P Q C) : P.x≠Q.x :=
  fun e => v.transv (by rw [e])

theorem Controlled.flat [IsCharP F 0] (v : Controlled k P Q C) (a : Spoke P C)
    (f : PlaneFree k P.x) (b : Dep k 0 t) (w : overBase (frame k C.x) (adjust t C.w C.v)) :
    ∃ V : Rigid F, V.over (closure k) ∧ adjust t Q.w Q.v=V.vel Q.x ∧
      adjust t C.w C.v=V.vel C.x := by
  have i : InBase (frame k P.x) (P.whole k) := incTrans frame.incl frame.incl
  have q := frame.weaken v.rich i
  have r := commuteFrame f q
  have fresh : ¬Dep (frame k Q.x) 0 (Q.x.1-C.x.1) := by
    intro g
    have l := pointOn v.hit ⟨frame.fst,frame.snd⟩ g.flatten relativeInv
    exact transSide r a.hit l
  obtain ⟨s⟩ := sweep (frame.weaken q frame.incl) fresh v.hit rfl
  exact s.join (adjust.mem (overFrame b) v.twoRule v.oneRule) w (radial v.toSpoke t)


end UnitCircleNetwork.T4.QE.Velocity
namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c : Pt F} {X Y T a b u v x y n : F}

open Chords.Jets.RowWeb
variable {D E M : Motion F} {l : List F} {z : F}


variable {P Q R C : Jet F} {t : F} {r w : Pt F}

structure Fan (k : Chords.Base F) (P Q R C : Jet F) : Prop extends Pairing k P C where
  left : Controlled k P Q C
  right : Controlled k P R C
  transv : (Q.x.1-C.x.1)*(Q.x.1-C.x.1)≠(R.x.1-C.x.1)*(R.x.1-C.x.1)
  rank : ∀ t : F, ∀ V : Rigid F,
    adjust t P.w P.v=V.vel P.x → adjust t Q.w Q.v=V.vel Q.x →
      adjust t R.w R.v=V.vel R.x → False

theorem Controlled.oneDim (g : Controlled k P Q C) (s : Spoke P C)
    (u : (frame k C.x).mem (P.x.1-C.x.1)) (m : (frame k C.x).mem t)
    (h : overBase (frame k C.x) (adjust t P.w P.v)) :
    overBase (Jets.relative (frame k C.x) (Q.x.1-C.x.1)) (adjust t C.w C.v) := by
  let L := Jets.relative (frame k C.x) (Q.x.1-C.x.1)
  have i : InBase (frame k C.x) L := fun y => (Gen.coeff y).dep
  have v := g.adjusted (incTrans frame.incl i) relClosed (liftPoint i ⟨frame.fst,frame.snd⟩)
    Gen.var.dep (i m)
  exact solveProj relativeInv (i u) Gen.var.dep (liftPoint i h) v (radial s t) (radial g.toSpoke t) g.transv

namespace Fan
variable (s : Fan k P Q R C)
include s

theorem recover :
    overBase (frame (frame k C.x) (Q.x.1-C.x.1,R.x.1-C.x.1)) C.v := by
  let K := frame (frame k C.x) (Q.x.1-C.x.1,R.x.1-C.x.1)
  have i : InBase k K := incTrans frame.incl frame.incl
  have c : overBase K C.x := ⟨frame.incl frame.fst,frame.incl frame.snd⟩
  have l : InBase (frame k Q.x) K := s.left.expand i frame.closed c frame.fst
  have r : InBase (frame k R.x) K := s.right.expand i frame.closed c frame.snd
  exact solveProj relativeInv frame.fst frame.snd (liftPoint l s.left.oneRule)
    (liftPoint r s.right.oneRule) s.left.one s.right.one s.transv

theorem fresh : ¬Dep (frame k P.x) 0 (P.x.1-C.x.1) :=
  fun m => independentCoord s.free (closure.mono (incTrans frame.incl frame.incl) m)

theorem flat [IsCharP F 0] (f : PlaneFree k P.x) : overBase (frame k P.x) P.v := by
  apply Classical.byContradiction
  intro n
  obtain ⟨t,b,w⟩ := s.toPairing.flat f n
  obtain ⟨V,i,h,e⟩ := s.left.flat s.toSpoke f b w
  obtain ⟨W,j,l,d⟩ := s.right.flat s.toSpoke f b w
  have eq := shared (liftField overFrame i) (liftField overFrame j) (e.symm.trans d) s.fresh
  subst W
  apply s.rank t V _ h l
  have z := radial s.toSpoke t
  rw [e,←projected s.hit (V.radial P.x C.x)] at z
  have k₀ : InBase (closure k) (P.whole k) := incTrans overFrame (incTrans frame.incl frame.incl)
  exact separate (independentCoord s.free)
    (adjust.mem (k₀ b) ⟨frame.fst,frame.snd⟩ (liftPoint frame.incl Jet.atV))
    (evaluated (liftPoint frame.incl Jet.atX) (liftField k₀ i)) z

theorem curved [IsCharP F 0] (cl : T3Fiber.Closed F) (inf : Unbounded F)
    (m : Mark k P.x C.x) : ¬ PlaneFree (frame k P.x) P.v := by
  intro a
  have notv : ¬overBase (frame k P.x) P.v :=
    fun g => independentCoord a (Gen.coeff g.1).dep
  obtain ⟨t,mt,h⟩ := s.toPairing.curved a
  have i : InBase (frame k P.x) (frame k C.x) := pinned m.first s.hit s.fresh
  have u : (frame k C.x).mem (P.x.1-C.x.1) := (frame k C.x).sub (i frame.fst) frame.fst
  have both := frame.weaken (s.toPairing.full notv) (inputCircle s.hit)
  have g : PlaneFree (frame k C.x) (Q.x.1-C.x.1,R.x.1-C.x.1) := freePull both s.recover
  have l := s.left.oneDim s.toSpoke u (i mt) (liftPoint i h)
  have r := s.right.oneDim s.toSpoke u (i mt) (liftPoint i h)
  have e : overBase (frame k C.x) (adjust t C.w C.v) :=
    ⟨(solveIntersection g l.1 r.1).flatten,(solveIntersection g l.2 r.2).flatten⟩
  have lm : Dep k P.x.1 t := inAxis (p:=P.x) m.first mt
  have y : PlaneFree (frame k P.x) (P.x.1-C.x.1,Q.x.1-C.x.1) :=
    joinAxis s.fresh (fun d => independentCoord g (d.over i u))
  have z : PlaneFree (frame k P.x) (P.x.1-C.x.1,R.x.1-C.x.1) :=
    joinAxis s.fresh (fun d => g.1 (single_iff.mp (closure.mono hull.left (d.over i u))))
  obtain ⟨V,p,q,r⟩ := m.both cl inf s.left.hit s.left.distinct s.right.hit s.right.distinct
    y z lm s.left.twoRule s.left.oneRule s.right.twoRule s.right.oneRule e h
    (radial s.toSpoke t) (radial s.left.toSpoke t) (radial s.right.toSpoke t)
  exact s.rank t V p q r

end Fan


end UnitCircleNetwork.T4.QE.Velocity
