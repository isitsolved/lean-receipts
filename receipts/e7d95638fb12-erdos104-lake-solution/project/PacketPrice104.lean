import PacketCut104
import Occ104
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


/-- A single degree growth function for all three propagation steps. -/
theorem Uniform.exchange (g : Uniform V) :
    Uniform (fun i q p r => V i p q r) :=
  fun _ _ _ w {_ _ _} a b c => g _ _ _ w b a c

theorem Propagates.sends (g : Propagates W k e) (le : e ≤ m)
    (inc : ∀ x y z, H x y z → W (p x) (u y) (v' z)) :
    Occ.Sends H u v' k m := by
  intro x f t w
  obtain ⟨a,b,c,j⟩ := (g (p x) f t w).increase le
  exact ⟨a,b,c,fun y z h i => j _ ⟨u y,i,inc x y z h⟩⟩

theorem Uniform.transit [IsCharP F 0] (cl : T3Fiber.Closed F) (big : Large F)
    (g : Uniform V) (f : ∀ i a q, Small (V i a q))
    (r : ∀ i a s, Small (fun q => V i a q s)) :
    ∃ cost : Nat → Nat, ∀ (i : D) {X Y Z : Type} {H : X → Y → Z → Prop}
      {R : Realization F H} {aux : X → Pt F},
      (∀ x y z, H x y z → V i (aux x) (R.q y) (R.r z)) →
      Occ.Transit R aux cost := by
  have wf := g.propagate cl big f
  have wr := g.swap.propagate cl big r
  have we := g.exchange.propagate cl big (fun i q a => f i a q)
  refine ⟨fun d => (wf d).choose+(wr d).choose+(we d).choose,?_⟩
  intro i X Y Z H R p h d
  exact ⟨((wf d).choose_spec i).sends (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) h,
    ((wr d).choose_spec i).sends (p:=p) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) (fun x z y => h x y z),
    ((we d).choose_spec i).sends (p:=R.q) (Nat.le_add_left _ _) (fun y x z => h x y z)⟩

theorem threshold (n C : Nat) (pn : 0<n) (pe : 0<E) :
    ∃ h, h^E*n ≤ C^E*n^E ∧ ¬(h+1)^E*n ≤ C^E*n^E := by
  obtain ⟨h,t,b,m⟩ := Occ.largest (fun i => i^E*n ≤ C^E*n^E)
    (by change (0:Nat)^E*n ≤ C^E*n^E; rw [Nat.zero_pow pe,Nat.zero_mul];exact Nat.zero_le _) (C*n)
  refine ⟨h,t,?_⟩
  intro q
  have a : (h+1)^E ≤ (C*n)^E := by
    rw [Nat.mul_pow]
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ pn) q
  have r := m (h+1) (Occ.unpack _ _ _ pe a) q
  omega

theorem charge (a : h^E*n ≤ M^E*n^E) :
    (3*n*h)^E*n ≤ (3*M*n^2)^E := by
  calc
    _ = (3*n)^E*(h^E*n) := by rw [Nat.mul_pow, Nat.mul_assoc]
    _ ≤ (3*n)^E*(M^E*n^E) := Nat.mul_le_mul_left _ a
    _ = _ := by rw [←Nat.mul_pow,←Nat.mul_pow,Nat.pow_two];congr 1;ac_rfl

theorem Cost.reinsert (hn : 0<n) (pe : 0<E) (pt : 0<t)
    (b : h^E*n ≤ M^E*n^E)
    {X' Y' Z' : Type} {G : X' → Y' → Z' → Prop}
    (transfer : ∀ j, AtMost (entries G) j → AtMost (entries H) (3*n*h+j))
    (q : Cost G n t L) :
    Cost H n (E+t) (2*(3*M+L)) := by
  obtain ⟨j,x,u⟩ := q
  rw [←Nat.mul_pow] at u
  have p := weakenPower hn pe (Nat.le_add_right E t) (charge b)
  have r := weakenPower hn pt (Nat.le_add_left t E) u
  exact ⟨_,transfer j x,addPower p r⟩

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

variable {H : X → Y → Z → Prop} {J' : Realization F H}
  {aux : X → Pt F} {E M L : Nat}


theorem Uniform.price [IsCharP F 0] (slice : Grid.Split S) (big : Large F)
    (g : Uniform V) (mark : Bind (fun i B => Marker B (V i)))
    (f : ∀ i a q, Small (V i a q)) (r : ∀ i a s, Small (fun q => V i a q s)) :
    ∃ s M : Nat, 0<s ∧ ∀ (i : D) {X Y Z : Type} {H : X → Y → Z → Prop}
      {R : Realization F H} {aux : X → Pt F} {n : Nat},
      Table R S n → Function.Injective aux →
      (∀ x y z, H x y z → V i (aux x) (R.q y) (R.r z)) → Cost H n s M := by
  obtain ⟨cost,move⟩ := g.transit slice.closed big f r
  obtain ⟨d,low⟩ := g.low slice big mark f r
  obtain ⟨E,C,pe,_,occ⟩ := Occ.occupancy slice big
    (unconditional slice.closed big slice.nonreal) cost d
  obtain ⟨t,L,pt,save⟩ := low C E pe
  refine ⟨E+t,2*(3*C+L),by omega,?_⟩
  intro i X Y Z H R aux n a inject inc
  obtain ⟨sx⟩ := a.xs
  obtain ⟨sy⟩ := a.ys
  obtain ⟨sz⟩ := a.zs
  obtain ⟨h,b,k⟩ := threshold n C a.pos pe
  obtain ⟨A,P,Q,busy,u⟩ := Occ.Prune.prune H sx sy sz h
  let G := Occ.subH H A P Q
  let J := Occ.subR R A P Q
  let p := fun x : {x // A x} => aux x.val
  have tab := Occ.subtable a (Occ.from_labels sx A)
    (Occ.from_labels sy P) (Occ.from_labels sz Q) a.pos
  have hit : ∀ x y z, G x y z → V i (p x) (J.q y) (J.r z) :=
    fun x y z => inc x.val y.val z.val
  have tr : Occ.Transit J p cost := move i hit
  obtain ⟨j,w,x,y,z⟩ := (occ tab busy tr).resolve_left k
  apply Cost.reinsert a.pos pe pt b u
  exact save i (Classical.choice tab.xs) (Classical.choice tab.ys)
    (Classical.choice tab.zs) tab.lat tab.pos
    (fun _ _ e => Subtype.ext (inject e)) tab.sep.inj.2.1 hit w x.tight y.tight z.tight


end UnitCircleNetwork.T4.QE.Packets

#check UnitCircleNetwork.T4.QE.Packets.Uniform.exchange
#print axioms UnitCircleNetwork.T4.QE.Packets.Uniform.exchange
#check UnitCircleNetwork.T4.QE.Packets.Propagates.sends
#print axioms UnitCircleNetwork.T4.QE.Packets.Propagates.sends
#check UnitCircleNetwork.T4.QE.Packets.Uniform.transit
#print axioms UnitCircleNetwork.T4.QE.Packets.Uniform.transit
#check UnitCircleNetwork.T4.QE.Packets.threshold
#print axioms UnitCircleNetwork.T4.QE.Packets.threshold
#check UnitCircleNetwork.T4.QE.Packets.charge
#print axioms UnitCircleNetwork.T4.QE.Packets.charge
#check UnitCircleNetwork.T4.QE.Packets.Cost.reinsert
#print axioms UnitCircleNetwork.T4.QE.Packets.Cost.reinsert
#check UnitCircleNetwork.T4.QE.Packets.Uniform.price
#print axioms UnitCircleNetwork.T4.QE.Packets.Uniform.price
