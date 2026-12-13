import VelocityFan104
namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired Packets T4.Atoms
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c : Pt F}
variable {P Q R C : Jet F} {I A J : Type} {i : I}
  {S : Algebra A F} {T₀ : Algebra J F} {d : A → I} {π : J → A}
  {G : I → Jet F → Prop} {f : A → F}

def Tags (S : Algebra A F) (d : A → I) :=
  ∀ z : I → F, S.mem (fun a => z (d a))

theorem Tags.comp (t : Tags S d) (e : Map S T₀ π) :
    Tags T₀ (fun j => d (π j)) := fun z => e (t z)

theorem each (d : A → I) : Tags (allCoeff A F) d := fun _ => trivial

def UniformJet (G : I → Jet F → Prop) :=
  ∀ (A : Type) (S : Algebra A F) (d : A → I), Tags S d →
    ∀ ⦃x v w⦄, Point S x → Point S v → Point S w →
      Formula S (fun a => G (d a) ⟨x a,v a,w a⟩)

def Classed (k : Chords.Base F) (P : Jet F) :=
  overBase (P.field k) P.w ∧
  (PlaneFree k P.x → overBase (frame k P.x) P.v) ∧
  (¬Dep k 0 P.x.1 → Dep k P.x.2 P.x.1 → ¬PlaneFree (frame k P.x) P.v)

def Limited (G : I → Jet F → Prop) :=
  Bind (fun i k => Plenty k → ∀ P, G i P → Classed k P)

theorem Fan.classify [IsCharP F 0] (cl : T3Fiber.Closed F) (inf : Unbounded F)
    (s : Fan k P Q R C) : Classed k P :=
  ⟨s.toPairing.current,s.flat,fun u b => s.curved cl inf ⟨b.exchange u,b,u,s.hit⟩⟩

theorem ample (h : Plenty k) : Plenty (frame k p) := by
  intro l
  obtain ⟨x,g⟩ := h (xy p ++ l)
  have incl : InBase (frame k p) (span k (xy p ++ l)) :=
    span.sub (fun _ e => List.mem_append.mpr (.inl e))
  exact ⟨x,fun m => g (span.inc incl
    (fun _ z => span.arg _ (List.mem_append.mpr (.inr z))) m)⟩

theorem genericPair [IsCharP F 0] {W : Pt F → Prop}
    (h : Plenty k) (u : Broad W) : ∃ x, W x ∧ PlaneFree k x := by
  obtain ⟨x,e,t⟩ := u.full h (Fresh.full (l:=[]) trivial)
  exact ⟨x,e,(fullPlane t).weaken span.base⟩

theorem smallOfNot {X : Type} {P : X → Prop} (h : ¬ T4.unlimited P) : Small P :=
  (splitSize P).resolve_right h

omit [Field F] in
theorem smallFromCof (inf : Unbounded F) {P : F → Prop} {m : Nat}
    (r : EitherSize P m) (z : ¬Cofinite P) : Small P :=
  smallOfNot (mt (cofinite_iff inf r).mpr z)

theorem smallPull {X Y : Type} {P : X → Prop} {Q : Y → Prop}
    (a : Small Q) (f : X → Y) (hit : ∀ x, P x → Q (f x))
    (fiber : ∀ y, Q y → Small (fun x => P x ∧ f x=y)) : Small P := by
  obtain ⟨n,b,u⟩ := a
  let A (i : Fin n) (x : X) := ∃ y : {z // Q z}, b y=i ∧ P x ∧ f x=y.val
  have w : ∀ i, Small (A i) := by
    intro i
    by_cases h : ∃ y, b y=i
    · obtain ⟨y,rfl⟩ := h
      apply (fiber y.val y.property).sub
      rintro x ⟨z,e,v⟩
      exact (u e) ▸ v
    · exact ⟨0,emptyBound (by rintro x ⟨z,e,_⟩; exact h ⟨z,e⟩)⟩
  exact (Small.each w).sub (fun x t => ⟨_,⟨f x,hit x t⟩,rfl,t,rfl⟩)

def jetV (G : I → Jet F → Prop) (i : I) (p v : Pt F) := ∃ w, G i ⟨p,v,w⟩
def live (G : I → Jet F → Prop) (i : I) (p : Pt F) := T4.unlimited (jetV G i p)
def vert (G : I → Jet F → Prop) (i : I) (x : F) := T4.unlimited (fun y => live G i (x,y))
def horiz (G : I → Jet F → Prop) (i : I) (y : F) := T4.unlimited (fun x => live G i (x,y))
def familyV (G : I → Jet F → Prop) (i : I) (p : Pt F) (x : F) :=
  T4.unlimited (fun y => jetV G i p (x,y))
def heavyV (G : I → Jet F → Prop) (i : I) (p : Pt F) := Broad (jetV G i p)
def extra (G : I → Jet F → Prop) (i : I) (x : F) :=
  ∃ y, heavyV G i (x,y) ∧ ¬vert G i x ∧ ¬horiz G i y ∧ live G i (x,y)

namespace UniformJet
variable (g : UniformJet G) (cl : T3Fiber.Closed F) (inf : Unbounded F)
  {α β : A → Pt F}
include g cl inf

omit cl inf in
theorem output (t : Tags S d) (p : Point S α) (v : Point S β) :
    Fiber S (fun a w => G (d a) ⟨α a,β a,w⟩) :=
  fun _ _ _ m _ e => g _ _ _ (t.comp m) (p.comp m) (v.comp m) e

theorem projectedJet (t : Tags S d) (p : Point S α) :
    Fiber S (fun a => jetV G (d a) (α a)) := by
  intro B T φ m v h
  apply existsPoint cl inf
  exact g.output (t.comp m) (p.comp m) h

theorem firstLive (t : Tags S d) (p : Point S α) :
    Formula S (fun a => live G (d a) (α a)) :=
  (g.projectedJet cl inf t p).infinite cl inf

theorem front (t : Tags S d) (v : S.mem f) :
    Formula S (fun a => vert G (d a) (f a)) := by
  apply Formula.unlimited inf (P:=fun a : A × F => live G (d a.1) (f a.1,a.2))
  exact g.firstLive cl inf (t.comp (T₀:=S.more) (π:=Prod.fst) (fun _ u => Algebra.pull u))
    (α:=fun a => (f a.1,a.2)) ⟨Algebra.pull v,S.last⟩

theorem back (t : Tags S d) (v : S.mem f) :
    Formula S (fun a => horiz G (d a) (f a)) := by
  apply Formula.unlimited inf (P:=fun a : A × F => live G (d a.1) (a.2,f a.1))
  exact g.firstLive cl inf (t.comp (T₀:=S.more) (π:=Prod.fst) (fun _ u => Algebra.pull u))
    (α:=fun a => (a.2,f a.1)) ⟨S.last,Algebra.pull v⟩

theorem sectionV (t : Tags S d) (p : Point S α) (v : S.mem f) :
    Formula S (fun a => familyV G (d a) (α a) (f a)) := by
  apply Formula.unlimited inf (P:=fun a : A × F => jetV G (d a.1) (α a.1) (f a.1,a.2))
  exact g.projectedJet cl inf t p _ S.more Prod.fst (fun _ u => Algebra.pull u)
    (fun a => (f a.1,a.2)) ⟨Algebra.pull v,S.last⟩

theorem exc (t : Tags S d) (v : S.mem f) :
    Formula S (fun a => extra G (d a) (f a)) := by
  apply T4.QE.eliminate cl inf (R:=fun a : A × F =>
    heavyV G (d a.1) (f a.1,a.2) ∧ ¬vert G (d a.1) (f a.1) ∧
    ¬horiz G (d a.1) a.2 ∧ live G (d a.1) (f a.1,a.2))
  have u : Tags S.more (fun a : A × F => d a.1) :=
    t.comp (π:=Prod.fst) (fun _ h => Algebra.pull h)
  have b : Point S.more (fun a : A × F => (f a.1,a.2)) := ⟨Algebra.pull v,S.last⟩
  exact ((g.projectedJet cl inf u b).broad inf).both
    ((g.front cl inf u (Algebra.pull v)).neg.both
      ((g.back cl inf u S.last).neg.both (g.firstLive cl inf u b)))

end UniformJet
end UnitCircleNetwork.T4.QE.Velocity
