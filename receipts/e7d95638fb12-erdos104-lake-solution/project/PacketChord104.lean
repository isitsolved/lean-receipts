import ChordLink104
import PacketPrice104
namespace UnitCircleNetwork.T4.QE.Packets
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Atoms

variable {F A D X : Type} [Field F] {n k b : Nat}
  {d : A → D} {v : A → List F} {B C : Chords.Base F}
  {P Q : A → Chords.Base F → Prop} {f : A → F} {T : Algebra A F}

variable {U : D → Allowed F} {V : D → Link F} {W : Link F}
  {a a' b₁ b' q q' r s : Pt F} {x y z w : A → Pt F}
variable {Y Z I J : Type} {l e h m t : Nat} {p : X → Pt F}
  {R : D → Pt F → Pt F → Prop}

open Cutting
variable {u : Y → Pt F} {v' : Z → Pt F} {S : RealSlice F}

variable {H : X → Y → Z → Prop} {J' : Realization F H}
  {aux : X → Pt F} {E M L : Nat}

theorem chordPrice [IsCharP F 0] (slice : Grid.Split S) (big : Large F) (d : Nat) :
    ∃ s M : Nat, 0<s ∧ ∀ (G : ChordLink.PolyD F d) {X Y Z : Type}
      {H : X → Y → Z → Prop} {R : Realization F H} {n : Nat},
      Table R S n → (∀ x y z, H x y z → ChordLink.rel G (R.p x) (R.q y) (R.r z)) →
        Cost H n s M := by
  have g := ChordLink.uniform (d:=d) slice.closed big.infinite
  obtain ⟨s,M,b,k⟩ := g.price slice big (markerId (fun _ _ _ _ e => e.1))
    ChordLink.lastSmall ChordLink.middleSmall
  exact ⟨s,M,b,fun G {_ _ _ _ _ _} tab => k G tab tab.sep.inj.1⟩

end UnitCircleNetwork.T4.QE.Packets

#check UnitCircleNetwork.T4.QE.Packets.chordPrice
#print axioms UnitCircleNetwork.T4.QE.Packets.chordPrice
