import PacketReThin104
import Rank104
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


def mask (R : Allowed F) (p : X → Pt F) (x y : X × X) :=
  R (p x.1) (p x.2) (p y.1) (p y.2)

def meet (W : Link F) (a a' b b' : Pt F) (u : Y → Pt F) (y : Y × Y) :=
  Packets.track W a a' (u y.1) (u y.2) ∧ Packets.track W b b' (u y.1) (u y.2)

omit [Field F] in
theorem Bounded.columns (g : Bounded W k) (i : Function.Injective u)
    {R : Y → Prop} (sx : AtMost R m)
    (w : ∀ y, Packets.share W a a' b₁ b' (u y) → R y) :
    AtMost (meet W a a' b₁ b' u) (m*(k*k)) := by
  have t := rows (Q:=fun y z => Packets.track W a a' (u z) (u y)) sx
    (fun y _ => AtMost.pull u i (fun _ e => e) (g.track a a' (u y)))
  exact AtMost.pull Prod.swap (fun _ _ e => congrArg Prod.swap e)
    (fun y h => ⟨w y.2 ⟨_,h⟩,h.1⟩) t

def fee (k l : Nat) := 4 + 3*(k*(k*(k*k))) + l*(k*k) + k*k

omit [Field F] in
theorem Bounded.rare (inf : Unbounded F) (g : Bounded W k) (l : Nat)
    (i : Function.Injective p)
    (z : AtMost (fun a : (X × X) × X =>
      projected W (p a.1.1) (p a.1.2) (p a.2)) (3*h*n^2)) :
    AtMost (incidences (mask (Packets.thick W) p)) (fee k l*h*n^2) := by
  have r := rows (Q:=fun a b => Packets.thick W (p a.1.1) (p a.1.2) (p b) (p a.2)) z
    (fun a _ => AtMost.pull p i (fun _ e => e) (g.thick' inf _ _ _))
  have t : 3*h*n^2*(k*(k*(k*k))) ≤ fee k l*h*n^2 := by
    rw [show 3*h*n^2*(k*(k*(k*k)))=3*(k*(k*(k*k)))*h*n^2 by ac_rfl]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by unfold fee; omega))
  exact AtMost.pull (fun a : (X × X) × (X × X) => ((a.1,a.2.2),a.2.1))
    (fun _ _ e => congrArg (fun x => (x.1.1,x.2,x.1.2)) e)
    (fun _ e => ⟨⟨_,e⟩,e⟩) (r.increase t)

omit [Field F] in
theorem badRows (k l : Nat)
    (z : AtMost (fun a : ((X × X) × X) × X =>
      high W (p a.1.1.1) (p a.1.1.2) (p a.1.2) (p a.2)) (4*h*n^3)) :
    AtMost (incidences (mask (high W) p)) (fee k l*h*n^3) :=
  AtMost.pull (fun a : (X × X) × (X × X) => ((a.1,a.2.1),a.2.2))
    (fun _ _ e => congrArg (fun x => (x.1.1,x.1.2,x.2)) e)
    (fun _ e => e) (z.increase (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by unfold fee; omega))))

omit [Field F] in
theorem Bounded.light (g : Bounded W k) (i : Function.Injective u)
    (z : Cap (Packets.share W a a' b₁ b') l) (e : ¬high W a a' b₁ b') :
    AtMost (meet W a a' b₁ b' u) (fee k l) :=
  (g.columns i (R:=fun y => Packets.share W a a' b₁ b' (u y))
    (AtMost.pull u i (fun _ e => e) (z e)) (fun _ t => t)).increase (by unfold fee;omega)

theorem Bounded.medium (g : Bounded W k) (l : Nat) (i : Function.Injective u)
    (y : Tight u e h) (z : Within (Packets.share W a a' b₁ b') e) :
    AtMost (meet W a a' b₁ b' u) (fee k l * h) := by
  apply (g.columns i (y.count z) (fun _ t => t)).increase
  rw [Nat.mul_comm h]
  exact Nat.mul_le_mul_right _ (by unfold fee;omega)

omit [Field F] in
theorem Bounded.large (g : Bounded W k) (l : Nat) (i : Function.Injective u)
    (y : AtMost (fun _ : Y => True) n) :
    AtMost (meet W a a' b₁ b' u) (fee k l * n) := by
  apply (g.columns i y (fun _ _ => trivial)).increase
  rw [Nat.mul_comm n]
  exact Nat.mul_le_mul_right _ (by unfold fee;omega)

end UnitCircleNetwork.T4.QE.Packets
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


/-- Full occupancy of each ambient plane holding all input labels;
no assumption about the number of actual witnesses on a section. -/
structure SparseBoard (W : Link F) (d m : Nat) : Prop where
  loss : ∀ {Y Z : Type} {h n : Nat} {u : Y → Pt F} {v : Z → Pt F},
    AtMost (fun _ : Y => True) n → AtMost (fun _ : Z => True) n →
    Tight u d h → Tight v d h →
    AtMost (incidences (fun y z => firstLarge W (u y) (v z))) (2*n*h)
  bad : ∀ {X : Type} {h n : Nat} {p : X → Pt F}, AtMost (fun _ : X => True) n →
    Tight p d h → AtMost (incidences (mask (high (pruned W)) p)) (m*h*n^3)
  rare : ∀ {X : Type} {h n : Nat} {p : X → Pt F}, AtMost (fun _ : X => True) n →
    Function.Injective p → Tight p d h →
    AtMost (incidences (mask (thick (pruned W)) p)) (m*h*n^2)
  light : ∀ {a a' b b' : Pt F} {Y : Type} {u : Y → Pt F},
    Function.Injective u → ¬ high (pruned W) a a' b b' →
    AtMost (meet (pruned W) a a' b b' u) m
  medium : ∀ {a a' b b' : Pt F} {Y : Type} {h : Nat} {u : Y → Pt F},
    Function.Injective u → Tight u d h → ¬ thick (pruned W) a a' b b' →
    AtMost (meet (pruned W) a a' b b' u) (m*h)
  large : ∀ {a a' b b' : Pt F} {Y : Type} {n : Nat} {u : Y → Pt F},
    Function.Injective u → AtMost (fun _ : Y => True) n →
    AtMost (meet (pruned W) a a' b b' u) (m*n)

/-- All degrees and multiplicity fees are selected before the specialization
of any coefficients, scatter size, or occupancy threshold. -/
theorem Uniform.board [IsCharP F 0] (cl : T3Fiber.Closed F) (big : Large F)
    (g : Uniform V) (mark : Bind (fun i B => Marker B (V i)))
    (f : ∀ i a q, Small (V i a q)) (r : ∀ i a s, Small (fun q => V i a q s)) :
    ∃ d m, ∀i, SparseBoard (V i) d m := by
  let W := fun i => Packets.pruned (V i)
  have inf := big.infinite
  have s : Uniform W := g.pruned cl inf
  have cyc : ∀ i q t, Small (fun a => W i a q t) := fun i => Packets.pruned.finite (V i)
  obtain ⟨k,b⟩ := s.bounded cl inf
    (fun i a q => (f i a q).sub (fun _ e => e.1))
    (fun i a t => (r i a t).sub (fun _ e => e.1)) cyc
  have lim := s.limits cl inf
  obtain ⟨l,cap⟩ := lim.cap cl inf
  obtain ⟨d₁,p₁⟩ := lim.within inf
  obtain ⟨d₂,p₂⟩ := (g.project2 cl inf).thin inf
  obtain ⟨d₃,p₃⟩ := (s.project3 cl inf).thin inf
  obtain ⟨d₄,p₄⟩ := fourThin inf (s.high cl inf)
  refine ⟨d₁+d₂+d₃+d₄,fee k l,?_⟩
  intro i
  obtain ⟨_,t₂,c₂⟩ := g.fifth cl big f i
  obtain ⟨_,t₃,c₃⟩ := s.sixth cl big (markerPrune mark) b i
  obtain ⟨_,t₄,c₄⟩ := s.ninth cl big cyc i
  constructor
  · intro Y Z h n u v sy sz a e
    rw [Nat.mul_right_comm]
    exact p₂ i (exclude2 t₂ c₂) sy sz (a.low (by omega)) (e.low (by omega))
  · intro X h n p sx a
    exact badRows k l (p₄ i (exclude4 t₄ c₄) sx (a.low (by omega)))
  · intro X h n p sx inj a
    exact (b i).rare inf l inj (p₃ i (exclude3 t₃ c₃) sx (a.low (by omega)))
  · intro a a' y y' Y u inj e
    exact (b i).light inj (cap (i,(a,a'),y,y')) e
  · intro a a' y y' Y h u inj c e
    exact (b i).medium l inj (c.low (show d₁≤_ by omega)) (p₁ (i,(a,a'),y,y') e)
  · intro a a' y y' Y n u inj sy
    exact (b i).large l inj sy

end UnitCircleNetwork.T4.QE.Packets

#check UnitCircleNetwork.T4.QE.Packets.mask
#print axioms UnitCircleNetwork.T4.QE.Packets.mask
#check UnitCircleNetwork.T4.QE.Packets.meet
#print axioms UnitCircleNetwork.T4.QE.Packets.meet
#check UnitCircleNetwork.T4.QE.Packets.fee
#print axioms UnitCircleNetwork.T4.QE.Packets.fee
#check UnitCircleNetwork.T4.QE.Packets.Bounded.columns
#print axioms UnitCircleNetwork.T4.QE.Packets.Bounded.columns
#check UnitCircleNetwork.T4.QE.Packets.Bounded.rare
#print axioms UnitCircleNetwork.T4.QE.Packets.Bounded.rare
#check UnitCircleNetwork.T4.QE.Packets.badRows
#print axioms UnitCircleNetwork.T4.QE.Packets.badRows
#check UnitCircleNetwork.T4.QE.Packets.Bounded.light
#print axioms UnitCircleNetwork.T4.QE.Packets.Bounded.light
#check UnitCircleNetwork.T4.QE.Packets.Bounded.medium
#print axioms UnitCircleNetwork.T4.QE.Packets.Bounded.medium
#check UnitCircleNetwork.T4.QE.Packets.Bounded.large
#print axioms UnitCircleNetwork.T4.QE.Packets.Bounded.large
#check UnitCircleNetwork.T4.QE.Packets.SparseBoard
#print axioms UnitCircleNetwork.T4.QE.Packets.SparseBoard
#check UnitCircleNetwork.T4.QE.Packets.Uniform.board
#print axioms UnitCircleNetwork.T4.QE.Packets.Uniform.board
