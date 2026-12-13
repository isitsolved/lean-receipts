import JetLive104

namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired Packets T4.Atoms
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c : Pt F} {T a b v x y : F}
variable {S : RealSlice F} {d : Nat}

/-- Separate degree bounds suffice: the coefficients do not need to be real.
The identically zero fiber is *not* an allowed fiber. -/
structure Scalar (F : Type) [Field F] (d : Nat) where
  ev : Pt F → F → F
  plane : ∀ t, Plane d (fun p => ev p t)
  vertical : ∀ p, Deg d (ev p)

def Scalar.fits (L : Scalar F d) (p : Pt F) (a : F) :=
  L.ev p a = 0 ∧ ∃ b, L.ev p b ≠ 0

theorem Scalar.count (L : Scalar F d) (p : Pt F) : AtMost (L.fits p) d := by
  by_cases z : ∃ b, L.ev p b ≠ 0
  · exact ((L.vertical p).roots z).weaken fun _ h => h.1
  exact ⟨fun x => False.elim (z x.property.2),fun x _ _ => False.elim (z x.property.2)⟩

variable {I A : Type} {L : I → Scalar F d} {C : Algebra A F} {i : A → I}
  {P : A → Pt F} {a : A → F}

theorem Scalar.evalMem (inf : Unbounded F) (u : Tags C i)
    (p : Point C P) (v : C.mem a) :
    C.mem (fun j => (L (i j)).ev (P j) (a j)) := by
  have empty : AtMost (fun _ : F => False) 0 :=
    ⟨fun z => False.elim z.property,fun z _ _ => False.elim z.property⟩
  exact uniformEval inf (G:=fun j => (L (i j)).ev (P j))
    (fun j => (L (i j)).vertical _) empty
    (fun t _ => planeMem inf (P:=fun x q => (L x).ev q t) (i:=i)
      (fun x => (L x).plane t) u p) v

theorem Scalar.legal (cl : T3Fiber.Closed F) (inf : Unbounded F)
    (u : Tags C i) (p : Point C P) (v : C.mem a) :
    Formula C (fun j => (L (i j)).fits (P j) (a j)) := by
  apply (Formula.zero (Scalar.evalMem (L:=L) inf u p v)).both
  have ok : Formula C (fun j => ∃ b : Pt F, (L (i j)).ev (P j) b.1 ≠ 0) := by
    apply existsPoint cl inf
    intro J T π e b w
    exact (Formula.zero (Scalar.evalMem (L:=L) inf (u.comp e) (p.comp e) w.1)).neg
  exact ok.congr fun _ => ⟨by rintro ⟨x,h⟩;exact ⟨_,h⟩,by rintro ⟨x,h⟩;exact ⟨(x,0),h⟩⟩

abbrev Signals (F : Type) [Field F] (d : Nat) := Scalar F d × Scalar F d
abbrev ControlPair (F : Type) [Field F] (d : Nat) := Signals F d × Signals F d

def accepts (c : Signals F d) (p v : Pt F) := c.1.fits p v.1 ∧ c.2.fits p v.2

def scalarLaw (cl : T3Fiber.Closed F) (inf : Unbounded F) (c : I → Signals F d) :
    Law I F where
  rel j := accepts (c j)
  legal := by
    intro A S i t p v x u
    exact (Scalar.legal (L:=fun j => (c j).1) cl inf t x u.1).both
      (Scalar.legal (L:=fun j => (c j).2) cl inf t x u.2)
  finite j p :=
    ⟨d*d, T4.rows (Q:=fun _ a => (c j).2.fits p a)
      ((c j).1.count p) (fun _ _ => (c j).2.count p)⟩

def lawsFrom (cl : T3Fiber.Closed F) (inf : Unbounded F) (r : I → ControlPair F d) :
    Laws I F := ⟨scalarLaw cl inf (fun j => (r j).1),scalarLaw cl inf (fun j => (r j).2)⟩

def scalarLaws (cl : T3Fiber.Closed F) (inf : Unbounded F) (d : Nat) :
    Laws (ControlPair F d) F := lawsFrom cl inf id

def lawful (r : ControlPair F d) (P : Jet F) :=
  accepts r.1 P.x P.v ∧ accepts r.2 P.x P.w

end UnitCircleNetwork.T4.QE.Velocity

namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired Packets T4.Atoms
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c : Pt F} {T a b v x y : F}
variable {S : RealSlice F} {d : Nat}

variable {P Q R C : Jet F}

def speed (p q v w : Pt F) :=
  (v.1-w.1)*(p.2-q.2)+(p.1-q.1)*(v.2-w.2)

def tangent (P C : Jet F) :=
  speed P.x C.x P.v C.v=0 ∧ speed P.x C.x P.w C.w=0

def slope (P Q : Jet F) := speed P.x Q.x P.v Q.v
def tilt (P Q : Jet F) := speed P.x Q.x P.w Q.w

def Rank (P Q R : Jet F) :=
  ∃ A B U V, A ∈ [P,Q,R] ∧ B ∈ [P,Q,R] ∧ U ∈ [P,Q,R] ∧ V ∈ [P,Q,R] ∧
    slope A B * tilt U V ≠ tilt A B * slope U V

theorem tangent.spoke (t : tangent P C) (h : Chords.on P.x C.x) : Spoke P C := by
  have l {v w : Pt F} (e : speed P.x C.x v w=0) :
      proj (P.x.1-C.x.1) v=proj (P.x.1-C.x.1) w := by
    unfold Chords.on at h
    unfold speed at e
    unfold proj
    grind
  exact ⟨h,l t.1,l t.2⟩

theorem Rank.first (r : Rank P Q R) : noSpeed P Q R := by
  intro K a b c
  have z : ∀ A ∈ [P,Q,R], A.v=K.vel A.x := by simp [a,b,c]
  have fixed (A B : Jet F) (u : A ∈ [P,Q,R]) (v : B ∈ [P,Q,R]) :
      slope A B=0 := by
    unfold slope
    rw [z _ u,z _ v]
    simp only [speed,Rigid.vel]
    grind
  obtain ⟨A,B,U,V,u,v,w,t,g⟩ := r
  exact g (by rw [fixed _ _ u v,fixed _ _ w t];grind)

theorem Rank.full (r : Rank P Q R) : fullSpeed P Q R := by
  intro s K a b c
  have z : ∀ A ∈ [P,Q,R], adjust s A.w A.v=K.vel A.x := by simp [a,b,c]
  have diff (A B : Jet F) (u : A ∈ [P,Q,R]) (v : B ∈ [P,Q,R]) :
      tilt A B=s*slope A B := by
    have e := z _ u
    have f := z _ v
    simp only [Rigid.vel,adjust,Prod.mk.injEq] at e f
    simp only [tilt,slope,speed]
    grind
  obtain ⟨A,B,U,V,u,v,w,t,g⟩ := r
  exact g (by rw [diff _ _ u v,diff _ _ w t];grind)

def moving (D E : Motion F) (p : Pt F) : Jet F :=
  ⟨p,(D.d p.1,D.d p.2),(E.d p.1,E.d p.2)⟩

theorem moving.speed (D : Motion F) (p q : Pt F) :
    Velocity.speed p q (D.d p.1,D.d p.2) (D.d q.1,D.d q.2) = D.d (dist2 p q) := by
  simp only [Velocity.speed,dist2,D.mul,D.sub]

theorem moving.tangent (D E : Motion F) (h : Chords.on p q) :
    Velocity.tangent (moving D E p) (moving D E q) := by
  change dist2 p q=1 at h
  simp only [Velocity.tangent,moving,moving.speed,h,D.one,E.one,and_self]

theorem moving.rank (D E : Motion F) {p q r : Pt F}
    (h : D.d (dist2 p q) * E.d (dist2 p r) ≠ E.d (dist2 p q) * D.d (dist2 p r)) :
    Rank (moving D E p) (moving D E q) (moving D E r) := by
  refine ⟨moving D E p,moving D E q,moving D E p,moving D E r,
    by simp,by simp,by simp,by simp,?_⟩
  simpa only [slope,tilt,moving,moving.speed] using h

end UnitCircleNetwork.T4.QE.Velocity

namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired Packets T4.Atoms
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c : Pt F} {T a b v x y : F}
variable {S : RealSlice F} {d : Nat}

abbrev Sheets (F : Type) [Field F] (d : Nat) := ControlPair F d × ControlPair F d
def frontLaw (cl : T3Fiber.Closed F) (inf : Unbounded F) (d : Nat) :
    Laws (Sheets F d) F := lawsFrom cl inf Prod.fst
def backLaw (cl : T3Fiber.Closed F) (inf : Unbounded F) (d : Nat) :
    Laws (Sheets F d) F := lawsFrom cl inf Prod.snd

def CostLaws (S : RealSlice F) (d : Nat) :=
  ∃ t M : Nat, 0<t ∧ ∀ (L R' : ControlPair F d) {X Y Z : Type}
    {H : X → Y → Z → Prop} {J : Realization F H} {n : Nat}
    (P : X → Jet F) (Q : Y → Jet F) (R : Z → Jet F) (C : X → Y → Z → Jet F),
    Table J S n →
    (∀ x, (P x).x=J.p x) → (∀ y, (Q y).x=J.q y) → (∀ z, (R z).x=J.r z) →
    (∀ x y z, H x y z → (C x y z).x=J.c x y z) →
    (∀ x y z, H x y z → tangent (P x) (C x y z) ∧ tangent (Q y) (C x y z) ∧
      tangent (R z) (C x y z) ∧ Rank (P x) (Q y) (R z) ∧ lawful L (Q y) ∧ lawful R' (R z)) →
    Cost H n t M

theorem costLaws {cl : T3Fiber.Closed F} {inf : Unbounded F}
    (bill : BillLive S (frontLaw cl inf d) (backLaw cl inf d)) : CostLaws S d := by
  obtain ⟨t,M,pos,k⟩ := bill
  refine ⟨t,M,pos,?_⟩
  intro L R' X Y Z H J n P Q R C table p q r c h
  apply k (L,R') P Q R C table p q r c
  intro x y z e
  have f := J.tri x y z e
  rw [←p x,←q y,←r z,←c x y z e] at f
  obtain ⟨a,b,u,g,l,v⟩ := h x y z e
  exact ⟨a.spoke f.1,b.spoke f.2.1,u.spoke f.2.2.1,l.1,l.2,v.1,v.2,g.first,g.full⟩

end UnitCircleNetwork.T4.QE.Velocity
