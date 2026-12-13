import JetFinish104
import B2Axes104

namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired Packets T4.Atoms
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c : Pt F} {T a b v x y : F}
variable {S : RealSlice F} {d : Nat}

theorem scalarBound [IsCharP F 0] (s : Grid.Split S) (big : Large F) (d : Nat) :
    CostLaws S d :=
  costLaws (Live.bill (frontLaw s.closed big.infinite d) (backLaw s.closed big.infinite d) s big)

theorem axesBound [IsCharP F 0] (s : Grid.Split S) (big : Large F) (d : Nat) :
    CostAxes S d := (scalarBound s big d).axes

abbrev Four (F : Type) [Field F] (d : Nat) :=
  (Sequence F d × Sequence F d) × (Sequence F d × Sequence F d)

def Four.profile (l : Four F d) : ControlPair F d :=
  ((l.1.1.code,l.1.2.code),(l.2.1.code,l.2.2.code))

def Sequence.vanish (l : Sequence F d) (p : Pt F) (x : F) :=
  l.value p x=0 ∧ ∃ f ∈ l.polys, f p≠0

def Four.allowed (l : Four F d) (P : Jet F) :=
  l.1.1.vanish P.x P.v.1 ∧ l.1.2.vanish P.x P.v.2 ∧
    l.2.1.vanish P.x P.w.1 ∧ l.2.2.vanish P.x P.w.2

theorem Four.decode (l : Four F d) (inf : Unbounded F) {P : Jet F}
    (e : l.allowed P) : lawful l.profile P :=
  ⟨⟨l.1.1.fits e.1.1 e.1.2 inf,l.1.2.fits e.2.1.1 e.2.1.2 inf⟩,
   ⟨l.2.1.fits e.2.2.1.1 e.2.2.1.2 inf,l.2.2.fits e.2.2.2.1 e.2.2.2.2 inf⟩⟩

theorem fourBound [IsCharP F 0] (s : Grid.Split S) (big : Large F) (d : Nat) :
    ∃ t M : Nat, 0<t ∧ ∀ (L W : Four F d) {X Y Z : Type}
      {H : X → Y → Z → Prop} {J : Realization F H} {n : Nat}
      (P : X → Jet F) (Q : Y → Jet F) (R : Z → Jet F) (C : X → Y → Z → Jet F),
      Table J S n →
      (∀ x, (P x).x=J.p x) → (∀ y, (Q y).x=J.q y) → (∀ z, (R z).x=J.r z) →
      (∀ x y z, H x y z → (C x y z).x=J.c x y z) →
      (∀ x y z, H x y z → tangent (P x) (C x y z) ∧ tangent (Q y) (C x y z) ∧
        tangent (R z) (C x y z) ∧ Rank (P x) (Q y) (R z) ∧ L.allowed (Q y) ∧ W.allowed (R z)) →
      Cost H n t M := by
  obtain ⟨t,M,pos,b⟩ := scalarBound s big d
  refine ⟨t,M,pos,?_⟩
  intro L W X Y Z H J n P Q R C a p q r c u
  apply b L.profile W.profile P Q R C a p q r c
  intro x y z e
  obtain ⟨i,j,l,g,v,w⟩ := u x y z e
  exact ⟨i,j,l,g,L.decode big.infinite v,W.decode big.infinite w⟩

end UnitCircleNetwork.T4.QE.Velocity
