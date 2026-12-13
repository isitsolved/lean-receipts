import JetBill104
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

open Cutting
variable {L R' : Laws I F} {U : Law I F} {sl : RealSlice F}
  {X Y Z : Type} {H H₁ H₂ : X → Y → Z → Prop} {J₀ : Realization F H}
  {m b n e t u v₀ : Nat}


/-- A finite law can contain only boundedly many mutually separating
solutions on a generic scalar, or on a generic pair. -/
structure Typical (X : Type) where
  top : (X → Prop) → Prop
  all : top (fun _ => True)
  inf : ∀ {P Q}, top P → top Q → top (fun x => P x ∧ Q x)
  mono : ∀ {P Q}, top P → (∀ x, P x → Q x) → top Q
  nonempty : ∀ {P}, top P → ∃ x, P x

theorem cofAll : Cofinite (fun _ : X => True) :=
  ⟨0,⟨fun x => False.elim (x.property trivial),
    fun x _ _ => False.elim (x.property trivial)⟩⟩

def axisTypical (inf : Unbounded X) : Typical X where
  top := Cofinite
  all := cofAll
  inf := fun a b => cofAnd.mpr ⟨a,b⟩
  mono := fun a b => Small.sub a (fun x h e => h (b x e))
  nonempty := by
    rintro P ⟨k,b⟩
    exact Classical.byContradiction fun e => inf k (b.weaken fun x _ h => e ⟨x,h⟩)

def planeTypical (inf : Unbounded F) : Typical (Pt F) where
  top := Broad
  all := (axisTypical inf).mono cofAll (fun _ _ => cofAll)
  inf := Broad.meet
  mono := fun a b => (axisTypical inf).mono a
    (fun x h => (axisTypical inf).mono h (fun y => b (x,y)))
  nonempty := fun a => Broad.get a inf

theorem Typical.many (T : Typical X) (l : List Y) (g : Y → X → Prop)
    (a : ∀ y, y ∈ l → T.top (g y)) : T.top (fun x => ∀ y, y ∈ l → g y x) := by
  induction l with
  | nil => exact T.mono T.all (fun _ _ _ e => False.elim (List.not_mem_nil e))
  | cons b l ih =>
    apply T.mono (T.inf (a b List.mem_cons_self)
      (ih (fun y h => a y (List.mem_cons_of_mem _ h))))
    intro x h y e
    rcases List.mem_cons.mp e with rfl|z
    · exact h.1
    · exact h.2 _ z

theorem Typical.separate (T : Typical X) (H : Y → Prop)
    (Hit : X → Y → Z → Prop) (Vals : X → Z → Prop)
    (bound : ∀ x, AtMost (Vals x) m)
    (cover : ∀ y, H y → T.top (fun x => ∃ z, Vals x z ∧ Hit x y z))
    (sep : ∀ y y', H y → H y' → y≠y' →
      T.top (fun x => ∀ z, Hit x y z → Hit x y' z → False)) :
    AtMost H m := by
  apply AtMost.of_list
  intro l nl sub
  have a := T.many l _ (fun y h => cover y (sub y h))
  let R := fun y y' x => ∀ z, Hit x y z → Hit x y' z → y=y'
  have b : ∀ y y', H y → H y' → T.top (R y y') := by
    intro y y' h h'
    by_cases e : y=y'
    · exact T.mono T.all (fun _ _ _ _ _ => e)
    · exact T.mono (sep y y' h h' e) (fun _ v z p q => False.elim (v z p q))
  have c := T.many l (fun y x => ∀ y', y' ∈ l → R y y' x)
    (fun y h => T.many l (R y) (fun y' h' => b y y' (sub _ h) (sub _ h')))
  obtain ⟨x,s,g⟩ := T.nonempty (T.inf a c)
  obtain ⟨u,v⟩ := bound x
  let f := fun y : {y // y ∈ l} =>
    u ⟨(s y.val y.property).choose,(s y.val y.property).choose_spec.1⟩
  have e : AtMost (fun y => y ∈ l) m := by
    refine ⟨f,?_⟩
    intro y y' eq
    have E := congrArg Subtype.val (v eq)
    refine Subtype.ext (g y.val y.property y'.val y'.property _
      (s _ y.property).choose_spec.2 ?_)
    change (s _ y.property).choose=(s _ y'.property).choose at E
    rw [E]
    exact (s _ y'.property).choose_spec.2
  exact e.list l nl (fun _ h => h)

theorem along {p q c : Pt F} (h : Chords.on p c) (g : Chords.on q c)
    (e : p.1=q.1) : p=q := by
  unfold Chords.on at *
  apply Prod.ext e
  grind

theorem crossProj {v w : Pt F} (h : v≠w) (b : F) :
    AtMost (fun x => proj (x-b) v=proj (x-b) w) 2 := by
  apply AtMost.two
  intro a x y g r s ax ay
  have f : v.2≠w.2 := by
    intro e
    apply h
    unfold proj at g
    exact Prod.ext (by grind) e
  have eq : ∀ x, proj (x-b) v=proj (x-b) w → a≠x → a+x=b+b := by
    intro x p ne
    unfold proj at g p
    have t : (a-x)*((a+x)-(b+b))*(v.2-w.2)=0 := by grind
    grind
  exact (by have := eq x r ax; have := eq y s ay; grind)

theorem rigidCancel {V W : Rigid F} (h : V≠W) :
    AtMost (fun x => ∃ y, V.vel (x,y)=W.vel (x,y)) 2 := by
  apply AtMost.two
  rintro x u v ⟨y,e⟩ ⟨z,f⟩ _ ne _
  have l : V.l=W.l := by
    have a := congrArg Prod.fst e
    have b := congrArg Prod.fst f
    simp only [Rigid.vel] at a b
    have c : (V.l-W.l)*(x-u)=0 := by grind
    grind
  apply False.elim
  apply h
  cases V; cases W
  simp [Rigid.vel] at l e ⊢
  grind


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

open Cutting
variable {L R' : Laws I F} {U : Law I F} {sl : RealSlice F}
  {X Y Z : Type} {H H₁ H₂ : X → Y → Z → Prop} {J₀ : Realization F H}
  {m b n e t u v₀ : Nat}


def prime (L : Law I F) (i : I) (c w : Pt F) :=
  T4.unlimited (L.fits i c w)

def tag (L : Law I F) (i : I) (V : Rigid F) :=
  Broad (fun p => L.rel i p (V.vel p))

theorem Law.cap (L : Law I F) (cl : T3Fiber.Closed F) (inf : Unbounded F) :
    ∃ m, ∀ i p, AtMost (L.rel i p) m := by
  let A := I×Pt F
  let S := allCoeff A F
  have p : Point S Prod.snd := ⟨trivial,trivial⟩
  have w : Fiber S (fun j => L.rel j.1 j.2) :=
    fun _ _ _ m _ h => L.legal _ _ _ (Tags.comp (each Prod.fst) m) (p.comp m) h
  obtain ⟨m,b⟩ := w.cap cl inf
  exact ⟨m,fun i p => b (i,p) (fun u => (L.finite i p).elim (fun _ et => u _ et))⟩

theorem tag.cap (L : Law I F) (cl : T3Fiber.Closed F) (inf : Unbounded F) :
    ∃ m, ∀ i, AtMost (tag L i) m := by
  obtain ⟨m,b⟩ := L.cap cl inf
  refine ⟨m,?_⟩
  intro i
  apply (planeTypical inf).separate _ (fun x V z => V.vel x=z) (L.rel i) (b i)
  · exact fun y w => (planeTypical inf).mono (P:=fun x => L.rel i x (y.vel x)) w (fun p h => ⟨_,h,rfl⟩)
  · intro V W _ _ ne
    have c : Cofinite (fun x => ¬ ∃ y, V.vel (x,y)=W.vel (x,y)) :=
      ⟨2,(rigidCancel ne).weaken fun _ z => Classical.byContradiction z⟩
    exact (axisTypical inf).mono c (fun x h => (axisTypical inf).mono cofAll
      (fun y _ _ a b => h ⟨y,a.trans b.symm⟩))

theorem prime.wide (L : Law I F) (cl : T3Fiber.Closed F) (inf : Unbounded F)
    {c w : Pt F} (z : prime L i c w) : Cofinite (fun x => ∃ y, L.fits i c w (x,y)) := by
  let S := allCoeff Unit F
  have m := L.support cl inf (each (fun _ : Unit => i))
    (β:=fun _ => c) (γ:=fun _ => w) ⟨trivial,trivial⟩ ⟨trivial,trivial⟩
  obtain ⟨j,e⟩ := (m.first cl inf).dichotomy
  apply (cofinite_iff inf (e ())).mpr
  intro a b
  exact z _ (pullOn b Prod.fst (fun p g => ⟨p.2,g⟩) (fun _ _ g h => along g.1 h.1))

theorem prime.cap (L : Law I F) (cl : T3Fiber.Closed F) (inf : Unbounded F) :
    ∃ m, ∀ i c, AtMost (prime L i c) m := by
  obtain ⟨m,b⟩ := L.cap cl inf
  refine ⟨m,?_⟩
  intro i c
  let V := fun x v => ∃ y, Chords.on (x,y) c ∧ L.rel i (x,y) v
  have z : ∀ x, AtMost (V x) m := by
    intro x
    by_cases e : ∃ y, Chords.on (x,y) c
    · obtain ⟨y,e⟩ := e
      apply (b i (x,y)).weaken
      rintro v ⟨a,h,g⟩
      rw [along e h rfl]
      exact g
    · exact (b i c).weaken (fun _ ⟨a,h,_⟩ => False.elim (e ⟨a,h⟩))
  apply (axisTypical inf).separate _ (fun x w v => proj (x-c.1) v=proj (x-c.1) w) V z
  · intro w q
    apply (axisTypical inf).mono (prime.wide L cl inf q)
    rintro x ⟨y,a,v,h,g⟩
    exact ⟨v,⟨y,a,h⟩,g⟩
  · intro v w _ _ ne
    exact ⟨2,(crossProj ne c.1).weaken fun _ e => Classical.byContradiction
      (fun d => e (fun _ g h => d (g.symm.trans h)))⟩

theorem prime.bind (L : Law I F) (cl : T3Fiber.Closed F) (inf : Unbounded F) :
    Packets.Bind (fun i B => ∀ c w, prime L i c w → overBase (frame B c) w) := by
  let d := fun j : I × Pt F => j.1
  let r := fun j : I × Pt F => xy j.2
  let T := inventory d r
  have p : Point T Prod.snd := input (fun _ _ h => h)
  have f : Fiber T (fun j => prime L j.1 j.2) :=
    fun _ _ _ e _ h => (L.support cl inf (Tags.comp (d:=d) (S:=T)
      (params d r) e) (p.comp e) h).infinite cl inf
  obtain ⟨m,t⟩ := prime.cap L cl inf
  apply (f.algebraic cl inf).freeze
  intro j B v c w h
  exact v (j,c) rfl _ hull.left (fun _ a => hull.right a) ⟨m,t j c⟩ w h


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

open Cutting
variable {L R' : Laws I F} {U : Law I F} {sl : RealSlice F}
  {X Y Z : Type} {H H₁ H₂ : X → Y → Z → Prop} {J₀ : Realization F H}
  {m b n e t u v₀ : Nat}


/-- A pair independent over all the parameters of a family lies in it
only if two successive scalar fibers are cofinite. -/
theorem interior {l : A → List F} {Z : A → Pt F → Prop}
    (inf : Unbounded F) (h : Fiber (inventory d l) Z) :
    Uses d l (fun j B => ∀ p, Z j p → PlaneFree B p → Broad (Z j)) := by
  let T := inventory d l
  have f : Formula T.more.more (fun a => Z a.1.1 (a.1.2,a.2)) :=
    h _ T.more.more (fun i => i.1.1) (fun {_} m => Algebra.pull (Algebra.pull m))
      _ ⟨Algebra.pull T.last,T.more.last⟩
  obtain ⟨s,a⟩ := f.dichotomy
  have y : Formula T.more (fun j => Cofinite (fun x => Z j.1 (j.2,x))) :=
    (f.unlimited inf).congr (fun j => (cofinite_iff inf (a j)).symm)
  let e := fun i : A × F => d i.1
  let v := fun i : A × F => i.2 :: l i.1
  let S := inventory e v
  have t : Map T S Prod.fst := by
    rintro u ⟨m,g⟩
    exact ⟨m,fun j B r s => g j.1 B r (fun _ w => s _ (List.mem_cons_of_mem _ w))⟩
  have q : S.mem Prod.snd := ⟨[],fun i B _ n => n _ List.mem_cons_self⟩
  have r : Formula S.more (fun a => Z a.1.1 (a.1.2,a.2)) :=
    h _ S.more (fun i => i.1.1) (fun {_} m => Algebra.pull (t m))
      _ ⟨Algebra.pull q,S.last⟩
  obtain ⟨m,g⟩ := Packets.generic inf y
  obtain ⟨n,w⟩ := Packets.generic inf r
  refine ⟨m++n,?_⟩
  intro j B h u p z free
  apply (g j B (fun _ o => h _ (List.mem_append.mpr (.inl o)))
    u p.1 (by exact fun b => free.2 (single_iff.mp (closure.mono hull.left b)))).mp
  have incl : inside (hull B [p.1]) (v (j,p.1)) := by
    intro x m
    rcases List.mem_cons.mp m with rfl|t
    · exact hull.right List.mem_cons_self
    · exact hull.left (u _ t)
  exact (w (j,p.1) (hull B [p.1])
    (fun _ o => hull.left (h _ (List.mem_append.mpr (.inr o)))) incl p.2
    (fun a => free.1 (single_iff.mp a))).mp z

def ClearRigid (S : Algebra A F) (V : A → Rigid F) :=
  S.mem (fun a => (V a).a) ∧ S.mem (fun a => (V a).b) ∧ S.mem (fun a => (V a).l)

theorem velMem {V : A → Rigid F} {p : A → Pt F} (v : ClearRigid S V) (w : Point S p) :
    Point S (fun a => (V a).vel (p a)) :=
  ⟨S.add v.1 (S.mul v.2.2 w.1),Algebra.sub v.2.1 (S.mul v.2.2 w.2)⟩

theorem velFiber (L : Law I F) {V : A → Rigid F} (t : Tags S d) (v : ClearRigid S V) :
    Fiber S (fun j p => L.rel (d j) p ((V j).vel p)) := by
  intro Y U π m q n
  have w : ClearRigid U (fun a => V (π a)) := ⟨m v.1,m v.2.1,m v.2.2⟩
  exact L.legal _ _ _ (t.comp m) n (velMem w n)

theorem tag.bind (L : Law I F) (inf : Unbounded F) :
    Packets.Bind (fun i B => ∀ V : Rigid F, V.over (closure B) →
      ∀ p, L.rel i p (V.vel p) → PlaneFree B p → tag L i V) := by
  let d := fun j : I × Rigid F => j.1
  let l := fun j : I × Rigid F => [j.2.a,j.2.b,j.2.l]
  let T := inventory d l
  have w : ClearRigid T Prod.snd :=
    ⟨⟨[],fun _ _ _ h => h _ List.mem_cons_self⟩,
     ⟨[],fun _ _ _ h => h _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩,
     ⟨[],fun _ _ _ h => h _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))⟩⟩
  apply (interior inf (velFiber L (d:=d) (params d l) w)).freeze
  intro i B h V over p e g
  have u : inside (closure B) (l (i,V)) := by
    intro x z
    simp [l] at z
    rcases z with rfl|rfl|rfl
    · exact over.1
    · exact over.2.1
    · exact over.2.2
  apply h (i,V) rfl _ closure.incl u p e
  have u : ∀ x, InBase (closure B) (Jets.relative B x) :=
    fun x {_} h => (closure.mono (B:=Jets.relative B x) (fun a => (Gen.coeff a).dep) h).flatten
  exact ⟨fun z => g.1 (Dep.flatten (z.over (u _) Gen.var.dep)),
    fun z => g.2 (Dep.flatten (z.over (u _) Gen.var.dep))⟩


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

open Cutting
variable {L R' : Laws I F} {U : Law I F} {sl : RealSlice F}
  {X Y Z : Type} {H H₁ H₂ : X → Y → Z → Prop} {J₀ : Realization F H}
  {m b n e t u v₀ : Nat}


def dark (L : Law I F) (i : I) (c : Pt F) :=
  ∃ w, prime L i c w ∧ ¬∃ V, tag L i V ∧ w=V.vel c

theorem tag.form (L : Law I F) (cl : T3Fiber.Closed F) (inf : Unbounded F)
    {p w : A → Pt F} (t : Tags S d) (a : Point S p) (b : Point S w) :
    Formula S (fun j => ∃ V, tag L (d j) V ∧ w j=V.vel (p j)) := by
  let V := fun (x y : Pt F) => Rigid.mk x.1 x.2 y.1
  have g : Formula S (fun j => ∃ x y, tag L (d j) (V x y) ∧
      w j=(V x y).vel (p j)) := by
    apply existsPoint cl inf
    intro B T π m x h
    apply existsPoint cl inf (R:=fun j y => tag L (d (π j)) (V (x j) y) ∧
      w (π j)=(V (x j) y).vel (p (π j)))
    intro U M τ n y o
    have h : ClearRigid M (fun j => V (x (τ j)) (y j)) :=
      ⟨n h.1,n h.2,o.1⟩
    exact ((velFiber L ((t.comp m).comp n) h).broad inf).both
      (pairEq ((b.comp m).comp n) (velMem h ((a.comp m).comp n)))
  apply g.congr
  intro j
  exact ⟨fun ⟨x,y,z⟩ => ⟨_,z⟩,fun ⟨V,h⟩ => ⟨(V.a,V.b),(V.l,0),h⟩⟩

theorem dark.form (L : Law I F) (cl : T3Fiber.Closed F) (inf : Unbounded F) :
    Fiber (allCoeff I F) (dark L) := by
  intro X T π m p a
  have t : Tags T π := fun f => m (f:=f) trivial
  apply existsPoint cl inf
  intro Y U τ n w b
  exact ((L.support cl inf (t.comp n) (a.comp n) b).infinite cl inf).both
    (tag.form L cl inf (t.comp n) (a.comp n) b).neg

theorem radialTangent {p c v w : Pt F} (b : Chords.on p c) (h : Radial p c v w) :
    Chords.tangent c p w v := by
  unfold Radial proj at h
  unfold Chords.on at b
  unfold Chords.tangent
  have e : (p.1-c.1)*(
      (c.2-p.2)*(w.1-v.1)+(c.1-p.1)*(w.2-v.2))=0 := by
    grind
  grind

theorem dark.within [IsCharP F 0] (L : Law I F) (cl : T3Fiber.Closed F) (big : Large F) :
    ∃ d, ∀ i, Within (dark L i) d := by
  let inf := big.infinite
  obtain ⟨d,e⟩ := (dark.form L cl inf).within inf
  refine ⟨d,?_⟩
  intro i
  apply e
  intro a
  obtain ⟨k,g,⟨m,u⟩,t⟩ := (((L.delim cl inf).join (prime.bind L cl inf)).join
    (tag.bind L inf)).enough big i
  obtain ⟨c,⟨w,h,no⟩,fr⟩ := genericPair g a
  have o := u _ _ h
  obtain ⟨x,⟨y,s,v,r,j⟩,fx⟩ := (ample (p:=c) g).choose (prime.wide L cl inf h)
  have fre : ¬Dep (frame k c) 0 (c.1-x) := by
    intro b
    have l := (Gen.coeff (x:=0) (frame.fst (k:=k) (q:=c))).dep.sub b
    rw [show c.1-(c.1-x)=x by grind] at l
    exact fx l
  have p : PlaneFree k (x,y) := (Classical.choice (sweep fr fre (Chords.symm s) rfl)).free
  obtain ⟨V,b,c,a⟩ := velocityRigidity fr fre (Chords.symm s) o (m.1 _ _ r) (radialTangent s j)
  rw [a] at r
  exact no ⟨V,t V b _ r p,c⟩


end UnitCircleNetwork.T4.QE.Velocity

