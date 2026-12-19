import JetLive104
import PacketMenu104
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


omit [Field F] in
theorem pullOn {X Y : Type} {P : X → Prop} {Q : Y → Prop}
    (a : AtMost Q m) (f : X → Y) (hit : ∀ x, P x → Q (f x))
    (inj : ∀ x y, P x → P y → f x=f y → x=y) : AtMost P m := by
  obtain ⟨g,z⟩ := a
  refine ⟨fun x => g ⟨f x.val,hit x.val x.property⟩,?_⟩
  intro x y w
  exact Subtype.ext (inj x.val y.val x.property y.property (congrArg Subtype.val (z w)))

theorem rowCap (lat : Latin H) {x : X} {Q : Y → Prop}
    (a : AtMost Q m) (hit : ∀ y z, H x y z → Q y) :
    AtMost (fun t : Y × Z => H x t.1 t.2) m := by
  apply pullOn a Prod.fst (fun t => hit t.1 t.2)
  rintro ⟨y,z⟩ ⟨u,v⟩ h g e
  change y=u at e
  subst u
  exact Prod.ext rfl (lat.z h g)

theorem thinRows (lat : Latin H) (s : Labels Y n) {A : X → Prop} (a : AtMost A m)
    (sub : ∀ x y z, H x y z → A x) : AtMost (entries H) (m*n) := by
  have lim : AtMost (fun _ : Y => True) n :=
    AtMost.byCode s.f (fun _ _ _ _ e => s.inj e)
  let W := fun (x : X) (t : X × Y × Z) => t.1=x ∧ entries H t
  have cap : ∀ x, A x → AtMost (W x) n := by
    intro x _
    apply pullOn (rowCap lat (x:=x) lim (fun _ _ _ => trivial)) Prod.snd
    · rintro ⟨a,c⟩ ⟨e,g⟩
      change a=x at e
      subst a
      exact g
    · exact fun _ _ h g w => Prod.ext (h.1.trans g.1.symm) w
  exact (a.proj cap).weaken fun t h => ⟨t.1,sub _ _ _ h,rfl,h⟩

theorem linear (h : AtMost (entries H) (m*n)) : Cost H n 1 m := by
  refine ⟨_,h,?_⟩
  rw [Nat.pow_one,Nat.pow_one,Nat.pow_one,Nat.pow_two,Nat.mul_assoc]
  exact Nat.le_refl _

theorem combine (hn : 0<n) (pe : 0<e) (pt : 0<t)
    (w : ∀ x y z, H x y z → H₁ x y z ∨ H₂ x y z)
    (a : Cost H₁ n e u) (b : Cost H₂ n t v₀) :
    Cost H n (e+t) (2*(u+v₀)) := by
  obtain ⟨j,x,h⟩ := a
  obtain ⟨k,y,g⟩ := b
  rw [←Nat.mul_pow] at h g
  exact ⟨_,(x.union y).weaken (fun r => w r.1 r.2.1 r.2.2),
    addPower (weakenPower hn pe (Nat.le_add_right e t) h)
      (weakenPower hn pt (Nat.le_add_left t e) g)⟩

def Bill (sl : RealSlice F) (W : Script I F) :=
  ∃ s M : Nat, 0<s ∧ ∀ (i : I) {X Y Z : Type} {H : X → Y → Z → Prop}
    {R : Realization F H} (P : X → Jet F) {n : Nat}, Table R sl n →
    (∀ x, (P x).x=R.p x) →
    (∀ x y z, H x y z → W i (P x) (R.q y) (R.r z)) → Cost H n s M

theorem Bill.union {W V : Script I F} (a : Bill sl W) (b : Bill sl V) :
    Bill sl (fun i P q r => W i P q r ∨ V i P q r) := by
  obtain ⟨e,u,pe,c⟩ := a
  obtain ⟨t,v,pt,d⟩ := b
  refine ⟨e+t,2*(u+v),by omega,?_⟩
  intro i X Y Z H R P n h same hit
  let H₁ := fun x y z => H x y z ∧ W i (P x) (R.q y) (R.r z)
  let H₂ := fun x y z => H x y z ∧ V i (P x) (R.q y) (R.r z)
  apply combine (H₁:=H₁) (H₂:=H₂) h.pos pe pt
  · intro x y z w
    exact (hit _ _ _ w).imp (And.intro w) (And.intro w)
  · exact c i P (h.sub fun _ _ _ w => w.1) same (fun _ _ _ w => w.2)
  · exact d i P (h.sub fun _ _ _ w => w.1) same (fun _ _ _ w => w.2)

theorem Bill.weaken {W V : Script I F} (a : Bill sl W)
    (h : ∀ i P q r, V i P q r → W i P q r) : Bill sl V := by
  obtain ⟨e,u,pe,c⟩ := a
  exact ⟨e,u,pe,fun i {_ _ _ _ _} P {_} t f g => c i P t f fun x y z w => h _ _ _ _ (g x y z w)⟩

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


theorem graph.unif (L R' : Laws I F) (cl : T3Fiber.Closed F) (inf : Unbounded F) :
    Uniform (fun (i : I × Jet F) _ => graph L R' i.1 i.2) := by
  intro A S d t _ _ _ _ q r
  exact graph.legal L R' cl inf _ _ (fun j => (d j).1)
    (fun f => t (fun i => f i.1)) (P:=fun j => (d j).2)
    ⟨⟨t (fun i => i.2.x.1),t (fun i => i.2.x.2)⟩,⟨t (fun i => i.2.v.1),t (fun i => i.2.v.2)⟩,
      ⟨t (fun i => i.2.w.1),t (fun i => i.2.w.2)⟩⟩ q r

theorem graph.proj (L R' : Laws I F) (cl : T3Fiber.Closed F) (inf : Unbounded F) :
    ∃ d, ∀ i P, ¬useful L R' i P → Within (fun q => ∃ r, graph L R' i P q r) d := by
  let A := I × Jet F
  let G := fun (j : A) q => ∃ r, graph L R' j.1 j.2 q r
  have w : Fiber (allCoeff A F) G := by
    intro Y U π m q n
    apply existsPoint cl inf
    intro B T τ g r f
    exact graph.unif L R' cl inf _ T (fun b => π (τ b)) (fun x => g (m (f:=x) trivial))
      (p:=fun _ => (0,0)) ⟨T.const _,T.const _⟩ (n.comp g) f
  obtain ⟨d,a⟩ := w.within inf
  exact ⟨d,fun i P => a (i,P)⟩

theorem graph.sparse [IsCharP F 0] (L R' : Laws I F) (s : Grid.Split sl) (big : Large F) :
    Bill sl (fun i P q r => graph L R' i P q r ∧ ¬useful L R' i P) := by
  obtain ⟨f,r⟩ := graph.bound L R' s.closed big
  obtain ⟨cost,move⟩ := Packets.dual (W:=fun j : I × Jet F => graph L R' j.1 j.2)
    s.closed big (graph.unif L R' s.closed big.infinite) (fun j => f j.1 j.2)
      (fun j => r j.1 j.2)
  obtain ⟨d,cover⟩ := graph.proj L R' s.closed big.infinite
  obtain ⟨E,C,pe,_,occ⟩ := Occ.twoOccupancy s big
    (unconditional s.closed big s.nonreal) cost d
  refine ⟨E,3*C,pe,?_⟩
  intro i X Y Z H R P n t _ hit
  obtain ⟨sx⟩ := t.xs
  obtain ⟨sy⟩ := t.ys
  obtain ⟨sz⟩ := t.zs
  obtain ⟨h,b,k⟩ := threshold n C t.pos pe
  obtain ⟨A,B,D,busy,w⟩ := Occ.Prune.prune H sx sy sz h
  let G := Occ.subH H A B D
  let J := Occ.subR R A B D
  have tab := Occ.subtable t (Occ.from_labels sx A)
    (Occ.from_labels sy B) (Occ.from_labels sz D) t.pos
  have tr : Occ.Dual J cost := move (fun x => (i,P x.val))
    (fun _ _ _ e => (hit _ _ _ e).1)
  obtain ⟨U,cap,g,_⟩ := (occ tab busy tr).resolve_left k
  have dead : ∀ t, entries G t → False := by
    intro a e
    let x := a.1
    obtain ⟨f,deg,nz,z⟩ := cover i (P x.val) (hit _ _ _ e).2
    have v := rowCap tab.lat (x:=x) (g.tight f deg nz)
      (fun _ r w => z _ ⟨J.r r,(hit _ _ _ w).1⟩)
    obtain ⟨l,m,o,w⟩ := busy.1 x
    rw [Nat.mul_one] at w
    have m := Nat.le_trans (Nat.le_trans w (v.list l m o))
      (Nat.le_self_pow (show 2≠0 by decide) U)
    exact k (Nat.le_trans (Nat.mul_le_mul_right n (Nat.pow_le_pow_left m E)) cap)
  have z : AtMost (entries G) 0 := ⟨fun x => False.elim (dead _ x.property),
    fun x _ _ => False.elim (dead _ x.property)⟩
  refine ⟨_,w _ z,?_⟩
  rw [Nat.add_zero,←Nat.mul_pow]
  exact charge b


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


theorem graph.rare [IsCharP F 0] (L R' : Laws I F) (s : Grid.Split sl) (big : Large F) :
    Bill sl (fun i P _ _ => ¬clear (useful L R') i P.x) := by
  obtain ⟨a,b,c,lim⟩ := (useful.form L R' s.closed big.infinite).bounds s.closed big
    (useful.limited L R' s.closed big.infinite)
  refine ⟨1,a+(b+c),by decide,?_⟩
  intro i X Y Z H R P n t same hit
  obtain ⟨u,v,w⟩ := lim i
  have x : AtMost (fun p => vert (useful L R') i (R.p p).1) a :=
    AtMost.pull _ (t.sep.p true) (fun _ s => s) u
  have y : AtMost (fun p => horiz (useful L R') i (R.p p).2) b :=
    AtMost.pull _ (t.sep.p false) (fun _ s => s) v
  have z : AtMost (fun p => extra (useful L R') i (R.p p).1) c :=
    AtMost.pull _ (t.sep.p true) (fun _ s => s) w
  apply linear
  apply thinRows t.lat (Classical.choice t.ys) (x.union (y.union z))
  intro x y z e
  apply Classical.byContradiction
  intro j
  apply hit _ _ _ e
  rw [same x]
  exact ⟨fun h => j (.inl h),fun h => j (.inr (.inl h)),fun h => j (.inr (.inr h))⟩

theorem graph.mode [IsCharP F 0] (L R' : Laws I F) (s : Grid.Split sl) (big : Large F)
    (m : Mode) : Bill sl (fun i P q r => graph L R' i P q r ∧ select (useful L R') i m P) := by
  obtain ⟨a,b,h,w⟩ := graph.strong L R' s big m
  refine ⟨a,b,h,?_⟩
  intro i X Y Z H R P n t same hit
  apply w i (aux:=fun x => code m (P x)) t
  · intro x y e
    have u := congrArg Prod.fst e
    change (code m (P x)).1=(code m (P y)).1 at u
    rw [code.fst,code.fst,same,same] at u
    exact t.sep.p true u
  · intro x y z e
    exact ⟨P x,(hit _ _ _ e).2,rfl,(hit _ _ _ e).1⟩

theorem graph.bill [IsCharP F 0] (L R' : Laws I F) (s : Grid.Split sl) (big : Large F) :
    Bill sl (graph L R') := by
  have m := graph.mode L R' s big
  apply ((graph.sparse L R' s big).union
    ((graph.rare L R' s big).union ((m .base).union ((m .one).union (m .two))))).weaken
  intro i P q r h
  by_cases a : useful L R' i P
  · right
    by_cases b : clear (useful L R') i P.x
    · right
      rcases split a b with z|z|z
      · exact .inl ⟨h,z⟩
      · exact .inr (.inl ⟨h,z⟩)
      · exact .inr (.inr ⟨h,z⟩)
    · exact .inl b
  · exact .inl ⟨h,a⟩


end UnitCircleNetwork.T4.QE.Velocity

