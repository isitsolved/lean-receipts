import B2Laws104

namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired Packets T4.Atoms
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c : Pt F} {T a b v x y : F}
variable {S : RealSlice F} {d : Nat}

/-- The coefficient-list input, with the degree bound applied to every
coefficient as a plane polynomial. The number of coefficients may differ
from one coordinate to another. -/
structure Sequence (F : Type) [Field F] (d : Nat) where
  polys : List (Pt F → F)
  len : polys.length ≤ d
  deg : ∀ f ∈ polys, Plane d f

def Sequence.value (a : Sequence F d) (p : Pt F) (t : F) :=
  horner t (a.polys.map (fun f => f p))

theorem Sequence.fixed (a : Sequence F d) (t : F) :
    Plane d (fun p => a.value p t) := by
  suffices h : ∀ l : List (Pt F → F), (∀ f ∈ l, Plane d f) →
      Plane d (fun p => horner t (l.map (fun f => f p))) from h a.polys a.deg
  intro l
  induction l with
  | nil => intro _; exact upPlane (.const (0:F)) (Nat.zero_le _)
  | cons f l ih =>
    intro b
    have r := (Plane.const t).mul (ih (fun g u => b g (by simp [u])))
    rw [Nat.zero_add] at r
    exact (b f (by simp)).add r

def Sequence.code (a : Sequence F d) : Scalar F d where
  ev := a.value
  plane := a.fixed
  vertical p := (Raw.horDeg (a.polys.map (fun f => f p))).up (by simpa using a.len)

theorem Sequence.fits (a : Sequence F d)
    (root : a.value p x = 0) (w : ∃ f ∈ a.polys, f p ≠ 0) (inf : Unbounded F) :
    a.code.fits p x := by
  refine ⟨root,?_⟩
  apply Classical.byContradiction
  intro h
  have z : ∀ v, a.value p v=0 := fun v => Classical.byContradiction fun e => h ⟨v,e⟩
  obtain ⟨f,k,t⟩ := w
  apply t
  have h₀ : ∀ l : List F, (∀ v, horner v l=0) → ∀ c ∈ l, c=0 := by
    intro l
    induction l with
    | nil => simp
    | cons a r ih =>
      intro y c i
      have a0 := y 0
      simp only [horner] at a0
      have w : a=0 := by grind
      rcases List.mem_cons.mp i with (rfl|q)
      · exact w
      apply ih _ c q
      intro v
      apply Classical.byContradiction
      intro u
      have r₀ := (Raw.horDeg r).roots ⟨v,u⟩
      have s : AtMost (fun x : F => x=0) 1 :=
        AtMost.byCode (fun _ => 0) (fun _ _ h g _ => h.trans g.symm)
      apply inf _ ((r₀.union s).weaken ?_)
      intro x _
      have ex := y x
      simp only [horner] at ex
      grind
  exact h₀ _ z _ (List.mem_map.mpr ⟨f,k,rfl⟩)

open Strata

structure AxisData (F : Type) [Field F] (d : Nat) where
  s : Bool
  f : Pt F → F
  deg : Plane d f
  nz : ∃ x, f x ≠ 0

private theorem fixedPlane {f : Pt F → F} (p : Plane d f) (s : Bool) (t : F) :
    Plane d (fun x => f (coord s x,t)) := by
  induction p with
  | const _ => exact .const _
  | x => cases s; exact .y; exact .x
  | y => exact (Plane.const t).step
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | step _ a => exact a.step

def AxisData.axis (a : AxisData F d) : Scalar F d where
  ev p t := a.f (coord a.s p,t)
  plane _ := fixedPlane a.deg _ _
  vertical _ := a.deg.vertical _

def AxisData.other (S : RealSlice F) (a : AxisData F d) : Scalar F d where
  ev p t := Grid.reflect S a.f (coord (!a.s) p,t)
  plane _ := fixedPlane (Grid.reflected S a.deg) _ _
  vertical _ := (Grid.reflected S a.deg).vertical _

def AxisData.codes (S : RealSlice F) (a : AxisData F d) : Signals F d :=
  if a.s then (a.axis,a.other S) else (a.other S,a.axis)

def AxisData.obeys (S : RealSlice F) (a : AxisData F d) (p v : Pt F) :=
  a.f (coord a.s p,coord a.s v)=0 ∧ v.2=S.star v.1

def AxisData.zeroLine (a : AxisData F d) (p : Pt F) :=
  ∀ t, a.f (coord a.s p,t)=0

theorem AxisData.legal {v : Pt F} (a : AxisData F d) (u : p.2=S.star p.1)
    (h : a.obeys S p v) (ok : ¬a.zeroLine p) : accepts (a.codes S) p v := by
  obtain ⟨y,t⟩ : ∃ y, a.f (coord a.s p,y)≠0 := by
    apply Classical.byContradiction
    intro t
    exact ok (fun y => Classical.byContradiction (fun e => t ⟨y,e⟩))
  have swap {p : Pt F} (u : p.2=S.star p.1) : S.star (coord (!a.s) p)=coord a.s p := by
    cases b : a.s <;> simp [coord,u,S.twice]
  have ax : a.axis.fits p (coord a.s v) := ⟨h.1,y,t⟩
  have ot : (a.other S).fits p (coord (!a.s) v) := by
    refine ⟨?_,S.star y,?_⟩
    · change S.star (a.f (S.star (coord (!a.s) p),S.star (coord (!a.s) v)))=0
      rw [swap u,swap h.2,h.1,Grid.starZero]
    · change S.star (a.f (S.star (coord (!a.s) p),S.star (S.star y)))≠0
      rw [swap u,S.twice]
      intro e
      exact t (by simpa only [S.twice,Grid.starZero] using congrArg S.star e)
  unfold codes
  cases s : a.s
  · rw [s] at ax ot; exact ⟨ot,ax⟩
  · rw [s] at ax ot; exact ⟨ax,ot⟩

theorem AxisData.price {I : Type} {f : I → Pt F} (a : AxisData F d)
    (i : ∀ s, Function.Injective fun j => coord s (f j)) :
    AtMost (fun j => a.zeroLine (f j)) d := by
  obtain ⟨x,h⟩ := a.nz
  exact AtMost.pull _ (i a.s) (fun _ e => e x.2) ((a.deg.horizontal x.2).roots ⟨x.1,h⟩)

end UnitCircleNetwork.T4.QE.Velocity

namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired Packets T4.Atoms
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c : Pt F} {T a b v x y : F}
variable {S : RealSlice F} {d : Nat}

abbrev Restrictions (F : Type) [Field F] (d : Nat) := AxisData F d × AxisData F d

def obeys (S : RealSlice F) (A : Restrictions F d) (P : Jet F) :=
  A.1.obeys S P.x P.v ∧ A.2.obeys S P.x P.w

def exceptional (A : Restrictions F d) (p : Pt F) :=
  A.1.zeroLine p ∨ A.2.zeroLine p

def signals (S : RealSlice F) (A : Restrictions F d) : ControlPair F d :=
  (A.1.codes S,A.2.codes S)

theorem obeys.lawful {A : Restrictions F d} {P : Jet F}
    (h : obeys S A P) (real : P.x.2=S.star P.x.1)
    (z : ¬ exceptional A P.x) : Velocity.lawful (signals S A) P :=
  ⟨A.1.legal real h.1 (fun e => z (.inl e)),A.2.legal real h.2 (fun e => z (.inr e))⟩

variable {X Y Z : Type} {H : X → Y → Z → Prop} {J : Realization F H} {n : Nat}

private theorem discard {U : Y → Prop} {V : Z → Prop} {j : Nat}
    (a : Table J S n) (u : AtMost U (d+d)) (v : AtMost V (d+d))
    (w : AtMost (entries (Occ.subH H (fun _ => True) (fun y => ¬U y) (fun z => ¬V z))) j) :
    AtMost (entries H) (3*n*(2*d)+j) := by
  have r := Occ.from_labels (Classical.choice a.xs) (fun _ => True)
  have s := rows (Q:=fun _ y => U y) r (fun _ _ => u)
  have t := rows (Q:=fun _ z => V z) r (fun _ _ => v)
  have u' : AtMost (fun e => entries H e ∧ U e.2.1) (n*(d+d)) := by
    obtain ⟨f,h⟩ := s
    refine ⟨fun x => f ⟨(x.val.1,x.val.2.1),trivial,x.property.2⟩,?_⟩
    rintro ⟨⟨x,y,z⟩,u⟩ ⟨⟨x',y',z'⟩,v⟩ e
    have t := congrArg Subtype.val (h e)
    simp only [Prod.mk.injEq] at t
    obtain ⟨rfl,rfl⟩ := t
    have r := a.lat.z u.1 v.1
    dsimp at r
    exact Subtype.ext (by simp [r])
  have v' : AtMost (fun e => entries H e ∧ V e.2.2) (n*(d+d)) := by
    obtain ⟨f,h⟩ := t
    refine ⟨fun x => f ⟨(x.val.1,x.val.2.2),trivial,x.property.2⟩,?_⟩
    rintro ⟨⟨x,y,z⟩,u⟩ ⟨⟨x',y',z'⟩,v⟩ e
    have t := congrArg Subtype.val (h e)
    simp only [Prod.mk.injEq] at t
    obtain ⟨rfl,rfl⟩ := t
    have r := a.lat.y u.1 v.1
    dsimp at r
    exact Subtype.ext (by simp [r])
  apply ((u'.union v').union (Occ.Prune.transport w)).increase (by grind)
    |>.weaken
  intro x h
  by_cases b : U x.2.1
  · exact .inl (.inl ⟨h,b⟩)
  by_cases c : V x.2.2
  · exact .inl (.inr ⟨h,c⟩)
  exact .inr ⟨trivial,b,c,h⟩

/-- The two velocity-vs-coordinate plane relations on each endpoint. The
two axes can be chosen independently; no locus is assumed free of vertical
components. -/
def CostAxes (S : RealSlice F) (d : Nat) :=
  ∃ t M : Nat, 0<t ∧ ∀ (L R' : Restrictions F d) {X Y Z : Type}
    {H : X → Y → Z → Prop} {J : Realization F H} {n : Nat}
    (P : X → Jet F) (Q : Y → Jet F) (R : Z → Jet F) (C : X → Y → Z → Jet F),
    Table J S n →
    (∀ x, (P x).x=J.p x) → (∀ y, (Q y).x=J.q y) → (∀ z, (R z).x=J.r z) →
    (∀ x y z, H x y z → (C x y z).x=J.c x y z) →
    (∀ x y z, H x y z → tangent (P x) (C x y z) ∧ tangent (Q y) (C x y z) ∧
      tangent (R z) (C x y z) ∧ Rank (P x) (Q y) (R z) ∧
      obeys S L (Q y) ∧ obeys S R' (R z)) →
    Cost H n t M

theorem CostLaws.axes (g : CostLaws S d) : CostAxes S d := by
  obtain ⟨t,M,pt,b⟩ := g
  refine ⟨1+t,2*(3*(2*d)+M),by omega,?_⟩
  intro L R' X Y Z H J n P Q R C tab p q r c u
  let U := fun y => ¬ exceptional L (J.q y)
  let V := fun z => ¬ exceptional R' (J.r z)
  let X' := fun _ : X => True
  let W := Occ.subR J X' U V
  have h : Table W S n := Occ.subtable tab
    (Occ.from_labels (Classical.choice tab.xs) X')
    (Occ.from_labels (Classical.choice tab.ys) U)
    (Occ.from_labels (Classical.choice tab.zs) V) tab.pos
  apply Cost.reinsert tab.pos (E:=1) (h:=2*d) (M:=2*d) (by decide) pt
    (by simp)
    (fun j => discard (U:=fun y => exceptional L (J.q y))
      (V:=fun z => exceptional R' (J.r z)) tab
      ((L.1.price tab.sep.q).union (L.2.price tab.sep.q))
      ((R'.1.price tab.sep.r).union (R'.2.price tab.sep.r)) (j:=j))
  apply b (signals S L) (signals S R') (fun x => P x.val) (fun y => Q y.val)
    (fun z => R z.val) (fun x y z => C x.val y.val z.val) h
    (fun _ => p _) (fun _ => q _) (fun _ => r _) (fun _ _ _ e => c _ _ _ e)
  intro x y z e
  obtain ⟨a,b,c,w,l,s⟩ := u x.val y.val z.val e
  refine ⟨a,b,c,w,l.lawful ?_ ?_,s.lawful ?_ ?_⟩
  · rw [q,tab.second]
  · rw [q]; exact y.property
  · rw [r,tab.third]
  · rw [r]; exact z.property

end UnitCircleNetwork.T4.QE.Velocity
