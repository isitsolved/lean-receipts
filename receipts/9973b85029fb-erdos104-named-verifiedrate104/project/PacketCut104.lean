import PacketBoard104
import RankTable104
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


/-- Repeated row test as a single cutting predicate. The parameter
index d stays on the row side and so may vary even in the uniform cut. -/
def request (V : D → Link F) (i : (D × Pair F) × Pair F) :=
  track (V i.1.1) i.1.2.1 i.1.2.2 i.2.1 i.2.2

theorem Uniform.controlled [IsCharP F 0] (g : Uniform V) (slice : Grid.Split S)
    (inf : Unbounded F) : Control (request V) := by
  apply control slice
  let L := D × Pair F
  let C := Cutting.algebra L (Pair F) F
  let π : L × Pair F → D := fun x => x.1.1
  exact g.track slice.closed inf _ C π (fun f => Cutting.left (fun x : L => f x.1))
    (p:=fun i => i.1.2.1) (q:=fun i => i.1.2.2)
    (r:=fun i => i.2.1) (c:=fun i => i.2.2)
    ⟨Cutting.left (fun x : L => x.2.1.1),Cutting.left (fun x : L => x.2.1.2)⟩
    ⟨Cutting.left (fun x : L => x.2.2.1),Cutting.left (fun x : L => x.2.2.2)⟩
    ⟨Cutting.right (fun x : Pair F => x.1.1),Cutting.right (fun x : Pair F => x.1.2)⟩
    ⟨Cutting.right (fun x : Pair F => x.2.1),Cutting.right (fun x : Pair F => x.2.2)⟩

def Cost (H : X → Y → Z → Prop) (n s M : Nat) :=
  ∃ L, AtMost (entries H) L ∧ L^s*n ≤ M^s*(n^2)^s

def Low (V : D → Link F) (d : Nat) :=
  ∀ A v : Nat, 0<v → ∃ s M : Nat, 0<s ∧
    ∀ (i : D) {X Y Z : Type} {H : X → Y → Z → Prop} {n h : Nat}
      {p : X → Pt F} {u : Y → Pt F} {w : Z → Pt F},
    Labels X n → Labels Y n → Labels Z n → Latin H → 0<n →
    Function.Injective p → Function.Injective u →
    (∀ x y z, H x y z → V i (p x) (u y) (w z)) →
    (h^2)^v*n ≤ A^v*n^v → Tight p d h → Tight u d h → Tight w d h →
    Cost H n s M

theorem Uniform.low [IsCharP F 0] (slice : Grid.Split S) (big : Large F)
    (g : Uniform V) (mark : Bind (fun i B => Marker B (V i)))
    (f : ∀ i a q, Small (V i a q)) (r : ∀ i a s, Small (fun q => V i a q s)) :
    ∃ d, Low V d := by
  obtain ⟨d,m,b⟩ := g.board slice.closed big mark f r
  have c := (g.pruned slice.closed big.infinite).controlled slice big.infinite
  refine ⟨d,?_⟩
  intro A v pv
  obtain ⟨s,M,ps,t⟩ := c.transfer m A v pv
  refine ⟨s,M,ps,?_⟩
  intro i X Y Z H n h p u w hx hy hz lat hn xp yu inc cap tx ty tz
  let W := V i
  let rows := fun x : X × X => (i,p x.1,p x.2)
  let cols := fun y : Y × Y => (u y.1,u y.2)
  let E := fun y z => firstLarge W (u y) (w z)
  let Bad := mask (Packets.high (Packets.pruned W)) p
  let Dense := mask (Packets.thick (Packets.pruned W)) p
  have sx : AtMost (fun _ : X => True) n := AtMost.byCode hx.f (fun _ _ _ _ e => hx.inj e)
  have sy : AtMost (fun _ : Y => True) n := AtMost.byCode hy.f (fun _ _ _ _ e => hy.inj e)
  have sz : AtMost (fun _ : Z => True) n := AtMost.byCode hz.f (fun _ _ _ _ e => hz.inj e)
  exact t rows cols E Bad Dense hx hy hz lat hn cap
    ((b i).loss sy sz ty tz)
    (fun x x' y y' z e e' l l' => ⟨w z,⟨inc _ _ _ e,l⟩,inc _ _ _ e',l'⟩)
    ((b i).bad sx tx) ((b i).rare sx xp tx)
    (fun _ _ _ e => (b i).light yu e)
    (fun _ _ _ _ e => (b i).medium yu ty e)
    (fun x x' _ _ _ => (b i).large (a:=p x.1) (a':=p x.2) (b:=p x'.1) (b':=p x'.2) yu sy)

end UnitCircleNetwork.T4.QE.Packets

#check UnitCircleNetwork.T4.QE.Packets.request
#print axioms UnitCircleNetwork.T4.QE.Packets.request
#check UnitCircleNetwork.T4.QE.Packets.Uniform.controlled
#print axioms UnitCircleNetwork.T4.QE.Packets.Uniform.controlled
#check UnitCircleNetwork.T4.QE.Packets.Cost
#print axioms UnitCircleNetwork.T4.QE.Packets.Cost
#check UnitCircleNetwork.T4.QE.Packets.Low
#print axioms UnitCircleNetwork.T4.QE.Packets.Low
#check UnitCircleNetwork.T4.QE.Packets.Uniform.low
#print axioms UnitCircleNetwork.T4.QE.Packets.Uniform.low
