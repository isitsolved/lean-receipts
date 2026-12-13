import JetPrice104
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

abbrev Rule (I F : Type) := I → Pt F → Pt F → Prop

structure Law (I F : Type) [Field F] where
  rel : Rule I F
  legal : ∀ (A : Type) (S : Algebra A F) (d : A → I), Tags S d →
    ∀ ⦃x v⦄, Point S x → Point S v → Formula S (fun j => rel (d j) (x j) (v j))
  finite : ∀ i x, Small (rel i x)

structure Laws (I F : Type) [Field F] where
  one : Law I F
  two : Law I F

def Radial (p c v w : Pt F) := proj (p.1-c.1) v=proj (p.1-c.1) w

def Law.fits (A : Law I F) (i : I) (c w p : Pt F) :=
  Chords.on p c ∧ ∃ v, A.rel i p v ∧ Radial p c v w

def Clean (A : Law I F) (i : I) (c w : Pt F) := ¬ T4.unlimited (A.fits i c w)

def Delim (A : Law I F) (i : I) (B : Chords.Base F) :=
  (∀ p v, A.rel i p v → overBase (frame B p) v) ∧
  ∀ c w p, Clean A i c w → A.fits i c w p → overBase (frame (frame B c) w) p

def Valid (A : Laws I F) (i : I) (B : Chords.Base F) :=
  Delim A.one i B ∧ Delim A.two i B

def Transverse (p q c : Pt F) :=
  (p.1-c.1)*(p.1-c.1)≠(q.1-c.1)*(q.1-c.1)

def fullSpeed (P Q R : Jet F) :=
  ∀ t : F, ∀ V : Rigid F, adjust t P.w P.v=V.vel P.x →
    adjust t Q.w Q.v=V.vel Q.x → adjust t R.w R.v=V.vel R.x → False

structure Side (A : Laws I F) (i : I) (P Q C : Jet F) : Prop extends Spoke Q C where
  first : A.one.rel i Q.x Q.v
  second : A.two.rel i Q.x Q.w
  clean : Clean A.one i C.x C.v
  near : Transverse P.x Q.x C.x

structure Edge (L R' : Laws I F) (i : I) (P Q R C : Jet F) : Prop extends Spoke P C where
  left : Side L i P Q C
  right : Side R' i P R C
  far : Transverse Q.x R.x C.x
  rank : fullSpeed P Q R

def graph (L R' : Laws I F) (i : I) (P : Jet F) (q r : Pt F) :=
  ∃ Q R C : Jet F, Edge L R' i P Q R C ∧ Q.x=q ∧ R.x=r

def useful (L R' : Laws I F) (i : I) (P : Jet F) :=
  Broad (fun q => ∃ r, graph L R' i P q r)

variable {L R' : Laws I F} {U : Law I F}

theorem transDiff (h : Transverse p q c) : p≠q := fun e => h (by rw [e])

theorem Side.decoded (a : Side L i P Q C) (valid : Valid L i k) :
    overBase (C.field k) Q.x := valid.1.2 _ _ _ a.clean ⟨a.hit,Q.v,a.first,a.one⟩

theorem Side.hits (a : Side L i P Q C) (valid : Valid L i k) :
    overBase (frame k Q.x) Q.v ∧ overBase (frame k Q.x) Q.w :=
  ⟨valid.1.1 _ _ a.first,valid.2.1 _ _ a.second⟩

theorem Side.recovers (s : Side L i P Q C) (valid : Valid L i k)
    (a : Spoke P C) : InBase (C.field k) (frame (P.whole k) Q.x) := by
  let K := frame (P.whole k) Q.x
  have i₀ : InBase (P.field k) K := incTrans frame.incl frame.incl
  have i₁ : InBase (frame k Q.x) K := frame.mono Jet.inc
  have h : overBase K P.x := liftPoint i₀ Jet.atX
  have g : overBase K Q.x := ⟨frame.fst,frame.snd⟩
  have o := Jets.Over.center (A:=K) (p:=P.x) (q:=Q.x) (c:=C.x)
    ⟨closure.incl h.1,closure.incl h.2⟩ ⟨closure.incl g.1,closure.incl g.2⟩
    ⟨transDiff s.near,a.hit,s.hit⟩
  have c₁ : K.mem C.x.1 := o.1.flatten
  have c₂ : K.mem C.x.2 := o.2.flatten
  have v := solveProj relativeInv (K.sub h.1 c₁) (K.sub g.1 c₁) (liftPoint i₀ Jet.atV)
    (liftPoint i₁ (s.hits valid).1) a.one s.one s.near
  intro _ e
  exact frame.inc (frame.inc (incTrans Jet.incl i₀) c₁ c₂ frame.closed)
    v.1 v.2 frame.closed e

theorem Edge.tri (s : Edge L R' i P Q R C) : Triple P.x Q.x R.x C.x :=
  ⟨s.hit,s.left.hit,s.right.hit,transDiff s.left.near,transDiff s.far,transDiff s.right.near⟩

theorem Edge.fan (s : Edge L R' i P Q R C)
    (a : Valid L i k) (b : Valid R' i k) (f : PlaneFree (P.whole k) Q.x) :
    Fan k P Q R C := by
  let B := C.field k
  have q := s.left.decoded a
  have r := s.right.decoded b
  have i₁ : InBase (frame k Q.x) B := frame.inc Jet.incl q.1 q.2 frame.closed
  have i₂ : InBase (frame k R.x) B := frame.inc Jet.incl r.1 r.2 frame.closed
  have h : overBase B C.w := solveProj relativeInv (B.sub q.1 Jet.atX.1)
    (B.sub r.1 Jet.atX.1) (liftPoint i₁ (s.left.hits a).2)
    (liftPoint i₂ (s.right.hits b).2) s.left.two s.right.two s.far
  have t := freePull (p:=R.x) f (liftPoint (s.right.recovers b s.toSpoke) q)
  exact ⟨Pairing.ofFree s.toSpoke h q f,
    ⟨s.left.toSpoke,(s.left.hits a).1,(s.left.hits a).2,f,s.left.near⟩,
    ⟨s.right.toSpoke,(s.right.hits b).1,(s.right.hits b).2,t,s.right.near⟩,
    s.far,s.rank⟩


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

variable {L R' : Laws I F} {U : Law I F} {P₀ Q₀ R₀ C₀ : A → Jet F}
  {α β δ γ : A → Pt F} {g : A → F}

theorem projectedMem (h : S.mem f) (p : Point S α) :
    S.mem (fun a => proj (f a) (α a)) :=
  S.add p.1 (S.mul (S.mul h h) p.2)

theorem radialForm (p : Point S α) (c : Point S β) (v : Point S δ) (w : Point S γ) :
    Formula S (fun a => Radial (α a) (β a) (δ a) (γ a)) :=
  equal (projectedMem (Algebra.sub p.1 c.1) v) (projectedMem (Algebra.sub p.1 c.1) w)

theorem spokeForm (p : ClearJet S P₀) (c : ClearJet S C₀) :
    Formula S (fun a => Spoke (P₀ a) (C₀ a)) :=
  ((circle p.x c.x).both ((radialForm p.x c.x p.v c.v).both (radialForm p.x c.x p.w c.w))).congr
    fun _ => ⟨fun ⟨x,y,z⟩ => ⟨x,y,z⟩,fun w => ⟨w.hit,w.one,w.two⟩⟩

theorem transForm (p : Point S α) (q : Point S β) (c : Point S δ) :
    Formula S (fun a => Transverse (α a) (β a) (δ a)) :=
  (equal (S.mul (Algebra.sub p.1 c.1) (Algebra.sub p.1 c.1))
    (S.mul (Algebra.sub q.1 c.1) (Algebra.sub q.1 c.1))).neg

theorem Law.form (L : Law I F) (cl : T3Fiber.Closed F) (inf : Unbounded F)
    (t : Tags S d) (c : Point S β) (w : Point S γ) (p : Point S α) :
    Formula S (fun a => L.fits (d a) (β a) (γ a) (α a)) := by
  apply (circle p c).both
  apply existsPoint cl inf (R:=fun a v => L.rel (d a) (α a) v ∧ Radial (α a) (β a) v (γ a))
  intro B T π e v h
  exact (L.legal _ _ _ (t.comp e) (p.comp e) h).both
    (radialForm (p.comp e) (c.comp e) h (w.comp e))

theorem Law.support (L : Law I F) (cl : T3Fiber.Closed F) (inf : Unbounded F)
    (t : Tags S d) (c : Point S β) (w : Point S γ) :
    Fiber S (fun a => L.fits (d a) (β a) (γ a)) :=
  fun _ _ _ h _ p => L.form cl inf (t.comp h) (c.comp h) (w.comp h) p

theorem Law.delim (L : Law I F) (cl : T3Fiber.Closed F) (inf : Unbounded F) :
    Bind (fun i B => Delim L i B) := by
  let d := fun i : I×Pt F => i.1
  let v := fun i : I×Pt F => xy i.2
  let T := inventory d v
  have p : Point T Prod.snd := input (fun _ _ h => h)
  have f : Fiber T (fun x => L.rel x.1 x.2) :=
    fun _ _ _ e _ h => L.legal _ _ _ (Tags.comp (d:=d) (S:=T) (params d v) e) (p.comp e) h
  let j := fun a : I×Pair F => a.1
  let r := fun a : I×Pair F => xy a.2.1 ++ xy a.2.2
  let W := inventory j r
  have y : Point W (fun a => a.2.1) := input (fun _ _ h => List.mem_append.mpr (.inl h))
  have z : Point W (fun a => a.2.2) := input (fun _ _ h => List.mem_append.mpr (.inr h))
  have s := L.support cl inf (d:=j) (params j r) y z

  have a : Bind (fun i B => ∀ x v, L.rel i x v → overBase (frame B x) v) := by
    apply (f.algebraic cl inf).freeze
    intro i B m x v h
    exact m (i,x) rfl _ hull.left (fun _ t => hull.right t) (L.finite i x) v h
  have b : Bind (fun i B => ∀ c w p, Clean L i c w → L.fits i c w p →
      overBase (frame (frame B c) w) p) := by
    apply (s.algebraic cl inf).freeze
    intro i B m c w p h g
    have l : inside (hull (frame B c) (xy w)) (r (i,c,w)) :=
      fun _ u => (List.mem_append.mp u).elim (fun v => hull.left (closure.incl (hull.right v)))
        (fun v => hull.right v)
    exact m (i,c,w) rfl _ (incTrans frame.incl hull.left) l (smallOfNot h) p g
  exact a.join b

theorem Laws.valid (L : Laws I F) (cl : T3Fiber.Closed F) (inf : Unbounded F) :
    Bind (fun i B => Valid L i B) :=
  (L.one.delim cl inf).join (L.two.delim cl inf)

theorem sideForm (L : Laws I F) (cl : T3Fiber.Closed F) (inf : Unbounded F)
    (t : Tags S d) (p : ClearJet S P₀) (q : ClearJet S Q₀) (c : ClearJet S C₀) :
    Formula S (fun a => Side L (d a) (P₀ a) (Q₀ a) (C₀ a)) := by
  have a := (L.one.support cl inf t c.x c.v).infinite cl inf
  have v := L.one.legal _ _ _ t q.x q.v
  have w := L.two.legal _ _ _ t q.x q.w
  apply ((spokeForm q c).both (v.both (w.both (a.neg.both (transForm p.x q.x c.x))))).congr
  exact fun _ => ⟨fun ⟨x,y,z,u,v⟩ => ⟨x,y,z,u,v⟩,
    fun k => ⟨k.toSpoke,k.first,k.second,k.clean,k.near⟩⟩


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

variable {L R' : Laws I F} {U : Law I F} {P₀ Q₀ R₀ C₀ : A → Jet F}
  {α β δ γ : A → Pt F} {g : A → F}

theorem adjusted (p : ClearJet S P₀) (h : S.mem f) :
    Point S (fun a => adjust (f a) (P₀ a).w (P₀ a).v) :=
  ⟨Algebra.sub p.w.1 (S.mul h p.v.1),Algebra.sub p.w.2 (S.mul h p.v.2)⟩

theorem affineForm (p : ClearJet S P₀) (h : S.mem f) (b : Point S β) (m : S.mem g) :
    Formula S (fun a => adjust (f a) (P₀ a).w (P₀ a).v =
      (Rigid.mk (β a).1 (β a).2 (g a)).vel (P₀ a).x) :=
  pairEq (adjusted p h) ⟨S.add b.1 (S.mul m p.x.1),Algebra.sub b.2 (S.mul m p.x.2)⟩

theorem fullForm (cl : T3Fiber.Closed F) (inf : Unbounded F)
    (p : ClearJet S P₀) (q : ClearJet S Q₀) (r : ClearJet S R₀) :
    Formula S (fun a => fullSpeed (P₀ a) (Q₀ a) (R₀ a)) := by
  let U := fun a (x y : Pt F) => ∀V : Rigid F, V=⟨x.1,x.2,y.2⟩ →
    adjust y.1 (P₀ a).w (P₀ a).v=V.vel (P₀ a).x ∧
    adjust y.1 (Q₀ a).w (Q₀ a).v=V.vel (Q₀ a).x ∧
    adjust y.1 (R₀ a).w (R₀ a).v=V.vel (R₀ a).x
  have h : Formula S (fun a => ∃ x y, U a x y) := by
    apply existsPoint cl inf
    intro B T π e x m
    apply existsPoint cl inf (R:=fun b y => U (π b) (x b) y)
    intro J L τ t y n
    have a := affineForm ((p.comp e).comp t) n.1 (m.comp t) n.2
    have b := affineForm ((q.comp e).comp t) n.1 (m.comp t) n.2
    have c := affineForm ((r.comp e).comp t) n.1 (m.comp t) n.2
    apply (a.both (b.both c)).congr
    intro i
    exact ⟨fun h V v => v.symm ▸ h,fun w => w _ rfl⟩
  apply h.neg.congr
  intro a
  constructor
  · intro bad t V x y z
    exact bad ⟨(V.a,V.b),(t,V.l),fun W e => e.symm ▸ ⟨x,y,z⟩⟩
  · rintro f ⟨x,y,w⟩
    obtain ⟨a,b,c⟩ := w _ rfl
    exact f y.1 ⟨x.1,x.2,y.2⟩ a b c

theorem edgeForm (L R' : Laws I F) (cl : T3Fiber.Closed F) (inf : Unbounded F)
    (t : Tags S d) (p : ClearJet S P₀) (q : ClearJet S Q₀) (r : ClearJet S R₀)
    (c : ClearJet S C₀) :
    Formula S (fun a => Edge L R' (d a) (P₀ a) (Q₀ a) (R₀ a) (C₀ a)) := by
  have a := sideForm L cl inf t p q c
  have b := sideForm R' cl inf t p r c
  apply ((spokeForm p c).both (a.both (b.both ((transForm q.x r.x c.x).both
    (fullForm cl inf p q r))))).congr
  exact fun _ => ⟨fun ⟨x,y,z,u,v⟩ => ⟨x,y,z,u,v⟩,fun k =>
    ⟨k.toSpoke,k.left,k.right,k.far,k.rank⟩⟩

theorem graph.legal (L R' : Laws I F) (cl : T3Fiber.Closed F) (inf : Unbounded F) :
    Legal (graph L R') := by
  intro A S d t P q r a b c
  apply existsJet cl inf (G:=fun j Q => ∃ R C, Edge L R' (d j) (P j) Q R C ∧ Q.x=q j ∧ R.x=r j)
  intro B T π m Q e
  apply existsJet cl inf (G:=fun j R => ∃ C, Edge L R' (d (π j)) (P (π j)) (Q j) R C ∧
    (Q j).x=q (π j) ∧ R.x=r (π j))
  intro Y U τ n R g
  apply existsJet cl inf (G:=fun j C => Edge L R' (d (π (τ j))) (P (π (τ j))) (Q (τ j)) (R j) C ∧
    (Q (τ j)).x=q (π (τ j)) ∧ (R j).x=r (π (τ j)))
  intro X V χ h C f
  have z := edgeForm L R' cl inf (((t.comp m).comp n).comp h)
    (((a.comp m).comp n).comp h) ((e.comp n).comp h) (g.comp h) f
  exact z.both ((pairEq ((e.x.comp n).comp h) (((b.comp m).comp n).comp h)).both
    (pairEq (g.x.comp h) (((c.comp m).comp n).comp h)))

theorem useful.form (L R' : Laws I F) (cl : T3Fiber.Closed F) (inf : Unbounded F) :
    UniformJet (useful L R') := by
  intro A S d t x v w a b c
  have e : Tags S d := t
  let P := fun j => Jet.mk (x j) (v j) (w j)
  have p : ClearJet S P := ⟨a,b,c⟩
  have h : Fiber S (fun j q => ∃ r, graph L R' (d j) (P j) q r) := by
    intro Y U π m q n
    apply existsPoint cl inf
    intro B T τ g r f
    exact graph.legal L R' cl inf _ _ _ ((e.comp m).comp g) ((p.comp m).comp g) (n.comp g) f
  exact h.broad inf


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

variable {L R' : Laws I F} {U : Law I F} {P₀ Q₀ R₀ C₀ : A → Jet F}
  {α β δ γ : A → Pt F} {g : A → F}

theorem ampleJet (P : Jet F) (h : Plenty k) : Plenty (P.whole k) :=
  ample (ample (ample h))

theorem useful.limited [IsCharP F 0] (L R' : Laws I F) (cl : T3Fiber.Closed F) (inf : Unbounded F) :
    Limited (useful L R') := by
  apply ((L.valid cl inf).join (R'.valid cl inf)).imp
  intro i B g b P u
  obtain ⟨q,⟨r,Q,R,C,e,rfl,rfl⟩,f⟩ := genericPair (ampleJet P b) u
  exact (e.fan g.1 g.2 f).classify cl inf

theorem graph.triple (L R' : Laws I F) :
    ∀ i P q r, graph L R' i P q r → ∃ c, Triple P.x q r c := by
  rintro _ _ _ _ ⟨Q,R,C,g,rfl,rfl⟩
  exact ⟨C.x,g.tri⟩

theorem graph.bound [IsCharP F 0] (L R' : Laws I F) (cl : T3Fiber.Closed F) (big : Large F) :
    (∀ i P q, Small (graph L R' i P q)) ∧
    (∀ i P r, Small (fun q => graph L R' i P q r)) := by
  let Y := I × Jet F × Pt F
  let U := allCoeff Y F
  have v : ClearJet U (fun a => a.2.1) := ⟨⟨trivial,trivial⟩,⟨trivial,trivial⟩,⟨trivial,trivial⟩⟩
  have t : Tags U Prod.fst := each _
  have q : Point U (fun a => a.2.2) := ⟨trivial,trivial⟩
  have l : Fiber U (fun a => graph L R' a.1 a.2.1 a.2.2) :=
    fun _ _ _ e _ g => graph.legal L R' cl big.infinite _ _ _ (t.comp e) (v.comp e) (q.comp e) g
  have r : Fiber U (fun a q => graph L R' a.1 a.2.1 q a.2.2) :=
    fun _ _ _ e _ g => graph.legal L R' cl big.infinite _ _ _ (t.comp e) (v.comp e) g (q.comp e)
  have m := (L.valid cl big.infinite).join (R'.valid cl big.infinite)
  constructor
  · intro i P q
    obtain ⟨k,h,a,b⟩ := m.enough big i
    apply l.bound cl big.infinite (i,P,q) ((ampleJet P h).extend (xy q))
    rintro _ ⟨Q,R,C,j,u,w⟩
    change Q.x=q at u
    subst q
    subst_vars
    exact liftPoint (j.left.recovers a j.toSpoke) (j.right.decoded b)
  · intro i P q
    obtain ⟨k,h,a,b⟩ := m.enough big i
    apply r.bound cl big.infinite (i,P,q) ((ampleJet P h).extend (xy q))
    rintro _ ⟨Q,R,C,j,u,w⟩
    change R.x=q at w
    subst q
    subst_vars
    exact liftPoint (j.right.recovers b j.toSpoke) (j.left.decoded a)

theorem graph.strong [IsCharP F 0] (L R' : Laws I F) {sl : RealSlice F}
    (s : Grid.Split sl) (big : Large F) (m : Mode) :
    ∃ a b : Nat, 0<a ∧ ∀ (i : I) {X Y Z : Type} {H : X → Y → Z → Prop}
      {R : Realization F H} {aux : X → Pt F} {n : Nat},
      Table R sl n → Function.Injective aux →
      (∀ x y z, H x y z → coded (useful L R') (graph L R') m i (aux x) (R.q y) (R.r z)) →
      Cost H n a b :=
  (useful.form L R' s.closed big.infinite).price s big (useful.limited L R' s.closed big.infinite)
    (graph.legal L R' s.closed big.infinite) (graph.triple L R')
    (graph.bound L R' s.closed big).1 (graph.bound L R' s.closed big).2 m


end UnitCircleNetwork.T4.QE.Velocity
