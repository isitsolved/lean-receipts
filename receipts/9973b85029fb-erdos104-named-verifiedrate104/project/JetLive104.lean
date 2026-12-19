import JetGraph104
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


def noSpeed (P Q R : Jet F) :=
  ∀ V : Rigid F, P.v=V.vel P.x → Q.v=V.vel Q.x → R.v=V.vel R.x → False

structure Live (L R' : Laws I F) (i : I) (P Q R C : Jet F) : Prop where
  a : Spoke P C
  b : Spoke Q C
  c : Spoke R C
  qv : L.one.rel i Q.x Q.v
  qw : L.two.rel i Q.x Q.w
  rv : R'.one.rel i R.x R.v
  rw : R'.two.rel i R.x R.w
  first : noSpeed P Q R
  rank : fullSpeed P Q R

def BillLive (sl : RealSlice F) (L R' : Laws I F) :=
  ∃ t M : Nat, 0<t ∧ ∀ (i : I) {X Y Z : Type} {H : X → Y → Z → Prop}
    {J : Realization F H} {n : Nat} (P : X → Jet F) (Q : Y → Jet F)
    (R : Z → Jet F) (C : X → Y → Z → Jet F), Table J sl n →
    (∀ x, (P x).x=J.p x) → (∀ y, (Q y).x=J.q y) → (∀ z, (R z).x=J.r z) →
    (∀ x y z, H x y z → (C x y z).x=J.c x y z) →
    (∀ x y z, H x y z → Live L R' i (P x) (Q y) (R z) (C x y z)) → Cost H n t M


end UnitCircleNetwork.T4.QE.Velocity

