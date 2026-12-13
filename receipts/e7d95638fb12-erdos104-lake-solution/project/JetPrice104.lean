import JetAxes104
namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c : Pt F} {T a b v x y n : F}

open Chords.Jets.RowWeb
variable {D E M : Motion F} {l : List F} {z : F}


open Packets T4.Atoms
variable {P Q R C : Jet F} {I A J : Type} {i : I}
  {S : Algebra A F} {T₀ : Algebra J F} {d : A → I} {π : J → A}
  {G : I → Jet F → Prop} {f : A → F}

inductive Mode where
  | base
  | one
  | two

def code : Mode → Jet F → Pt F
  | .base, P => P.x
  | .one, P => (P.x.1,P.v.1)
  | .two, P => (P.x.1,P.v.2)

def clear (G : I → Jet F → Prop) (i : I) (p : Pt F) :=
  ¬vert G i p.1 ∧ ¬horiz G i p.2 ∧ ¬extra G i p.1

def select (G : I → Jet F → Prop) (i : I) : Mode → Jet F → Prop
  | .base, P => G i P ∧ ¬live G i P.x
  | .one, P => G i P ∧ clear G i P.x ∧ live G i P.x ∧ ¬familyV G i P.x P.v.1
  | .two, P => G i P ∧ clear G i P.x ∧ live G i P.x ∧ familyV G i P.x P.v.1

omit [Field F] in
theorem split (a : G i P) (h : clear G i P.x) :
    select G i .base P ∨ select G i .one P ∨ select G i .two P := by
  by_cases v : live G i P.x
  · by_cases t : familyV G i P.x P.v.1
    · exact .inr (.inr ⟨a,h,v,t⟩)
    · exact .inr (.inl ⟨a,h,v,t⟩)
  · exact .inl ⟨a,v⟩

omit [Field F] in
theorem select.active {m : Mode} (h : select G i m P) : G i P := by
  cases m <;> exact h.1

omit [Field F] in
theorem select.live {m : Mode} (h : select G i m P) (n : m≠.base) :
    clear G i P.x ∧ Velocity.live G i P.x := by
  cases m
  · contradiction
  · exact ⟨h.2.1,h.2.2.1⟩
  · exact ⟨h.2.1,h.2.2.1⟩

omit [Field F] in
theorem code.fst (m : Mode) (P : Jet F) : (code m P).1=P.x.1 := by cases m <;>rfl

omit [Field F] in
theorem others (e : clear G i p) (a : live G i p) : ¬heavyV G i p :=
  fun w => e.2.2 ⟨p.2,w,e.1,e.2.1,a⟩

namespace UniformJet
variable (g : UniformJet G) (cl : T3Fiber.Closed F) (big : Large F) [IsCharP F 0]
  (geo : Limited G)
include g cl big

omit [IsCharP F 0] in
theorem drops (i : I) (p : Pt F) (h : ¬heavyV G i p) : Small (familyV G i p) := by
  obtain ⟨m,n,M,N⟩ := g.sectionSizes cl big.infinite
  refine smallFromCof big.infinite (N i p) ?_
  intro e
  apply h
  apply e.sub
  intro x a
  exact mt (cofinite_iff big.infinite (M i p x)).mpr a

omit [Field F] [IsCharP F 0] g cl big in
theorem location (i : I) (m : Mode) (q : Pt F) :
    Small (fun p => ∃ P, select G i m P ∧ code m P=q ∧ P.x=p) := by
  by_cases b : m=.base
  · subst m
    refine ⟨1,⟨fun _ => 0,?_⟩⟩
    rintro ⟨p,P,s,j,t⟩ ⟨r,R,s',j',t'⟩ _
    exact Subtype.ext (t.symm.trans ((show P.x=R.x from j.trans j'.symm).trans t'))
  by_cases h : vert G i q.1
  · have empty : ∀ p, ¬∃ P, select G i m P ∧ code m P=q ∧ P.x=p := by
      rintro _ ⟨P,j,rfl,rfl⟩
      rw [code.fst] at h
      exact (select.live j b).1.1 h
    exact ⟨0,⟨fun t => False.elim (empty _ t.property),fun t => False.elim (empty _ t.property)⟩⟩
  apply (thin.image (smallOfNot h) (fun y => (q.1,y))).sub
  rintro _ ⟨P,j,rfl,rfl⟩
  rw [code.fst]
  exact ⟨P.x.2,(select.live j b).2,rfl⟩

omit [IsCharP F 0] in
theorem velocityOne (i : I) (m : Mode) (q p : Pt F) :
    Small (fun v => ∃ P, select G i m P ∧ code m P=q ∧ P.x=p ∧ P.v=v) := by
  let W := fun v => ∃ P, select G i m P ∧ code m P=q ∧ P.x=p ∧ P.v=v
  by_cases h : ∃ v, W v
  · obtain ⟨v,P,a,rfl,rfl,rfl⟩ := h
    cases m with
    | base =>
      apply (smallOfNot a.2).sub
      rintro _ ⟨Q,j,_,e,rfl⟩
      rw [←e]
      exact ⟨Q.w,j.1⟩
    | one =>
      apply (thin.image (smallOfNot a.2.2.2) (fun y => (P.v.1,y))).sub
      rintro _ ⟨Q,j,c,e,rfl⟩
      change (Q.x.1,Q.v.1)=(P.x.1,P.v.1) at c
      have n : P.v.1=Q.v.1 := by grind
      rw [←e,n]
      exact ⟨Q.v.2,⟨Q.w,j.1⟩,rfl⟩
    | two =>
      have v := g.drops cl big i _ (others a.2.1 a.2.2.1)
      apply (thin.image v (fun x => (x,P.v.2))).sub
      rintro _ ⟨Q,j,c,e,rfl⟩
      change (Q.x.1,Q.v.2)=(P.x.1,P.v.2) at c
      have n : P.v.2=Q.v.2 := by grind
      rw [←e,n]
      exact ⟨Q.v.1,j.2.2.2,rfl⟩
  · exact ⟨0,⟨fun t => False.elim (h ⟨_,t.property⟩),fun t => False.elim (h ⟨_,t.property⟩)⟩⟩

include geo in
theorem finiteCodes (i : I) (m : Mode) (q : Pt F) :
    Small (fun P => select G i m P ∧ code m P=q) := by
  apply smallPull (location i m q) Jet.x (fun P a => ⟨P,a.1,a.2,rfl⟩)
  intro p _
  apply smallPull (g.velocityOne cl big i m q p) Jet.v
    (fun P a => ⟨P,a.1.1,a.1.2,a.2,rfl⟩)
  intro v _
  apply (thin.image (g.velocity cl big geo i p v) (fun w => Jet.mk p v w)).sub
  rintro P ⟨⟨⟨j,_⟩,rfl⟩,rfl⟩
  exact ⟨P.w,select.active j,rfl⟩

end UniformJet

end UnitCircleNetwork.T4.QE.Velocity
namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c : Pt F} {T a b v x y n : F}

open Chords.Jets.RowWeb
variable {D E M : Motion F} {l : List F} {z : F}


open Packets T4.Atoms
variable {P Q R C : Jet F} {I A J : Type} {i : I}
  {S : Algebra A F} {T₀ : Algebra J F} {d : A → I} {π : J → A}
  {G : I → Jet F → Prop} {f : A → F}

abbrev Script (I F : Type) := I → Jet F → Pt F → Pt F → Prop

structure ClearJet (S : Algebra A F) (p : A → Jet F) : Prop where
  x : Point S (fun a => (p a).x)
  v : Point S (fun a => (p a).v)
  w : Point S (fun a => (p a).w)

def Legal (R : Script I F) :=
  ∀ (A : Type) (S : Algebra A F) (d : A → I), Tags S d →
    ∀ ⦃P q r⦄, ClearJet S P → Point S q → Point S r →
      Formula S (fun a => R (d a) (P a) (q a) (r a))

def coded (G : I → Jet F → Prop) (W : Script I F) (m : Mode) (i : I) : Link F :=
  fun a q r => ∃ P, select G i m P ∧ code m P=a ∧ W i P q r

variable {P₀ : A → Jet F} {α β : A → Pt F} {W : Script I F}

theorem ClearJet.comp (h : ClearJet S P₀) (e : Map S T₀ π) :
    ClearJet T₀ (fun j => P₀ (π j)) :=
  ⟨h.x.comp e,h.v.comp e,h.w.comp e⟩

theorem existsJet (cl : T3Fiber.Closed F) (inf : Unbounded F)
    {G : A → Jet F → Prop}
    (h : ∀ (B : Type) (T : Algebra B F) (π : B → A), Map S T π →
      ∀ z, ClearJet T z → Formula T (fun b => G (π b) (z b))) :
    Formula S (fun a => ∃ P, G a P) := by
  let X := fun a x => ∃ v w, G a ⟨x,v,w⟩
  have v : Fiber S X := by
    intro B T π g x j
    apply existsPoint cl inf (R:=fun b v => ∃ w, G (π b) ⟨x b,v,w⟩)
    intro L U f m r d
    apply existsPoint cl inf (R:=fun l w => G (π (f l)) ⟨x (f l),r l,w⟩)
    intro K Y t e w l
    exact h _ _ (fun k => π (f (t k))) (fun _ a => e (m (g a)))
      (fun k => ⟨x (f (t k)),r (t k),w k⟩) ⟨(j.comp m).comp e,d.comp e,l⟩
  apply (existsPoint cl inf v).congr
  intro a
  exact ⟨fun ⟨x,y,z,w⟩ => ⟨⟨x,y,z⟩,w⟩,fun ⟨p,w⟩ => ⟨p.x,p.v,p.w,w⟩⟩

theorem equal (x : S.mem f) {g : A → F} (y : S.mem g) :
    Formula S (fun j => f j=g j) :=
  (Formula.zero (Algebra.sub x y)).congr (by intro a;grind)

theorem pairEq (a : Point S α) (b : Point S β) :
    Formula S (fun j => α j=β j) :=
  ((equal a.1 b.1).both (equal a.2 b.2)).congr (fun _ =>
    ⟨fun ⟨x,y⟩ => Prod.ext x y,fun e => by rw [e];exact ⟨rfl,rfl⟩⟩)

theorem ClearJet.encoded (a : ClearJet S P₀) (m : Mode) :
    Point S (fun j => code m (P₀ j)) := by
  cases m
  · exact a.x
  · exact ⟨a.x.1,a.v.1⟩
  · exact ⟨a.x.1,a.v.2⟩

namespace UniformJet
variable (u : UniformJet G) (cl : T3Fiber.Closed F) (inf : Unbounded F)
include u cl inf

theorem eligible (m : Mode) (t : Tags S d) (p : ClearJet S P₀) :
    Formula S (fun j => select G (d j) m (P₀ j)) := by
  have w : Formula S (fun j => G (d j) (P₀ j)) := u _ _ _ t p.x p.v p.w
  have y := u.firstLive cl inf t p.x
  have x := (u.front cl inf t p.x.1).neg.both ((u.back cl inf t p.x.2).neg.both
    (u.exc cl inf t p.x.1).neg)
  have z := u.sectionV cl inf t p.x p.v.1
  cases m
  · exact w.both y.neg
  · exact w.both (x.both (y.both z.neg))
  · exact w.both (x.both (y.both z))

theorem define (w : Legal W) (m : Mode) : Uniform (coded G W m) := by
  intro A S d t a q r p y z
  apply existsJet cl inf (G:=fun j P => select G (d j) m P ∧ code m P=a j ∧ W (d j) P (q j) (r j))
  intro B T π e P j
  have tt : Tags S d := t
  exact (u.eligible cl inf m (tt.comp e) j).both ((pairEq (j.encoded m) (p.comp e)).both
    (w _ _ _ (tt.comp e) j (y.comp e) (z.comp e)))

theorem marked (w : ∀ i P q r, W i P q r → ∃ c, Triple P.x q r c) (m : Mode) :
    Bind (fun i B => Marker B (coded G W m i)) := by
  apply (u.axes cl inf).imp
  rintro i B t a b q r ⟨P,h,rfl,v⟩ f
  obtain ⟨c,s⟩ := w i P q r v
  refine ⟨P.x,c,s,?_⟩
  by_cases e : m=.base
  · subst m
    exact ⟨Marked.pairOver,projection f⟩
  obtain ⟨j,l⟩ := select.live h e
  obtain ⟨x,y⟩ := t P.x l
  have k := projection f
  rw [Varies,code.fst] at k
  have v₀ : (hull B (xy (code m P))).mem P.x.1 := by rw [←code.fst m P];exact hull.head
  refine ⟨⟨closure.incl v₀,(x j.1).over hull.left v₀⟩,k.1,?_⟩
  intro z
  exact k.1 (Dep.flatten ((y j.2.1).over (incTrans hull.left closure.incl) z))

end UniformJet


end UnitCircleNetwork.T4.QE.Velocity
namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c : Pt F} {T a b v x y n : F}

open Chords.Jets.RowWeb
variable {D E M : Motion F} {l : List F} {z : F}


open Packets T4.Atoms
variable {P Q R C : Jet F} {I A J : Type} {i : I}
  {S : Algebra A F} {T₀ : Algebra J F} {d : A → I} {π : J → A}
  {G : I → Jet F → Prop} {f : A → F}

theorem joinSmall {X Y : Type} {A : X → Prop} {B : X → Y → Prop}
    (m : Small A) (b : ∀ x, A x → Small (B x)) : Small (fun y => ∃ x, A x ∧ B x y) := by
  let P := fun a : X×Y => A a.1 ∧ B a.1 a.2
  have s : Small P := by
    apply smallPull m Prod.fst (fun z t => t.1)
    intro x e
    apply (thin.image (b x e) (fun y => (x,y))).sub
    rintro ⟨t,y⟩ ⟨h,rfl⟩
    exact ⟨y,h.2,rfl⟩
  apply (thin.image s Prod.snd).sub
  rintro y ⟨x,e,h⟩
  exact ⟨(x,y),⟨e,h⟩,rfl⟩

variable {W : Script I F}

theorem UniformJet.price [IsCharP F 0] (g : UniformJet G)
    {sl : RealSlice F} (s : Grid.Split sl) (big : Large F) (geo : Limited G)
    (w : Legal W) (tri : ∀ i P q r, W i P q r → ∃ c, Triple P.x q r c)
    (f : ∀ i P q, Small (W i P q)) (r : ∀ i P b, Small (fun q => W i P q b)) (m : Mode) :
    ∃ a b : Nat, 0<a ∧ ∀ (i : I) {X Y Z : Type} {H : X → Y → Z → Prop}
      {R : Realization F H} {aux : X → Pt F} {n : Nat},
      Table R sl n → Function.Injective aux →
      (∀ x y z, H x y z → coded G W m i (aux x) (R.q y) (R.r z)) → Cost H n a b := by
  apply (g.define s.closed big.infinite w m).price s big
    (g.marked s.closed big.infinite tri m)
  · intro i a q
    apply (joinSmall (g.finiteCodes s.closed big geo i m a) (B:=fun P => W i P q)
      (fun P _ => f i P q)).sub
    rintro z ⟨P,j,h,v⟩
    exact ⟨P,⟨j,h⟩,v⟩
  · intro i a b
    apply (joinSmall (g.finiteCodes s.closed big geo i m a) (B:=fun P q => W i P q b)
      (fun P _ => r i P b)).sub
    rintro z ⟨P,j,h,v⟩
    exact ⟨P,⟨j,h⟩,v⟩


end UnitCircleNetwork.T4.QE.Velocity
