import PoseCore104
import D1Scalar104
import C4Face104

/-! Rebuild the finite physical table from the final common frame. No rank
hypothesis or dense-curve information is assumed on the new sample. -/

namespace Erdos104.Anchor
open A0 A2 Finset UnitCircleNetwork UnitCircleNetwork.Chords
open UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open Erdos104C4.Link (Seats Ground)
open scoped Classical
noncomputable section
variable {X Y Z α E : Type} {H:X→Y→Z→Prop} {S:RealSlice ℂ}
    {V:Finset α} {A:Finset E} {s:E→Finset α}
    {P:α→Pt ℂ} {C:E→Pt ℂ} {k h:ℕ} {γ:ℝ}
    {l:Seats V A s H}

structure Separate (l:Seats V A s H) : Prop where
  p : Function.Injective l.p
  q : Function.Injective l.q
  r : Function.Injective l.r
  pq : ∀x y,l.p x≠l.q y
  qr : ∀y z,l.q y≠l.r z
  pr : ∀x z,l.p x≠l.r z

theorem Separate.colors (l:Seats V A s H) (c:α→Fin 3) {i j r:Fin 3}
    (ij:i≠j) (jr:j≠r) (ir:i≠r)
    (pp:Function.Injective l.p) (qq:Function.Injective l.q) (rr:Function.Injective l.r)
    (p0:∀x,c (l.p x)=i) (q0:∀y,c (l.q y)=j) (r0:∀z,c (l.r z)=r) :
    Separate l := by
  refine ⟨pp,qq,rr,?_,?_,?_⟩
  · intro x y e
    exact ij ((p0 x).symm.trans ((congrArg c e).trans (q0 y)))
  · intro y z e
    exact jr ((q0 y).symm.trans ((congrArg c e).trans (r0 z)))
  intro x z e
  exact ir ((p0 x).symm.trans ((congrArg c e).trans (r0 z)))

theorem Separate.unique (a:Separate l) {x x':X} {y y':Y} {z z':Z}
    (t:H x y z) (u:H x' y' z') (id:l.c x y z=l.c x' y' z') :
    x=x' ∧ y=y' ∧ z=z' := by
  have same (i:α) (h:i=l.p x ∨ i=l.q y ∨ i=l.r z) :
      i=l.p x' ∨ i=l.q y' ∨ i=l.r z' := by
    apply (l.labels _ _ _ u i).mp
    rw [←id]
    exact (l.labels _ _ _ t i).mpr h
  refine ⟨a.p ?_,a.q ?_,a.r ?_⟩
  · exact (same _ (.inl rfl)).resolve_right (fun e=>e.elim (a.pq _ _) (a.pr _ _))
  · exact ((same _ (.inr (.inl rfl))).resolve_left (a.pq _ _).symm).resolve_right (a.qr _ _)
  exact ((same _ (.inr (.inr rfl))).resolve_left (a.pr _ _).symm).resolve_left (a.qr _ _).symm

theorem members {x:X} {y:Y} {z:Z} (l:Seats V A s H) (t:H x y z) :
    l.p x ∈ s (l.c x y z) ∧ l.q y ∈ s (l.c x y z) ∧ l.r z ∈ s (l.c x y z) :=
  ⟨(l.labels _ _ _ t _).mpr (.inl rfl),
    (l.labels _ _ _ t _).mpr (.inr (.inl rfl)),
    (l.labels _ _ _ t _).mpr (.inr (.inr rfl))⟩

theorem Separate.latin [DecidableEq α] (a:Separate l) (D:Design A s V γ) : Latin H := by
  constructor
  · intro x x' y z t u
    exact (a.unique t u (D.unique _ (l.edge _ _ _ t) _ (l.edge _ _ _ u)
      _ _ (a.qr y z) (members l t).2.1 (members l t).2.2
      (members l u).2.1 (members l u).2.2)).1
  · intro x y y' z t u
    exact (a.unique t u (D.unique _ (l.edge _ _ _ t) _ (l.edge _ _ _ u)
      _ _ (a.pr x z) (members l t).1 (members l t).2.2
      (members l u).1 (members l u).2.2)).2.1
  intro x y z z' t u
  exact (a.unique t u (D.unique _ (l.edge _ _ _ t) _ (l.edge _ _ _ u)
    _ _ (a.pq x y) (members l t).1 (members l t).2.1
    (members l u).1 (members l u).2.1)).2.2

private theorem names {u:X→α} (inj:Function.Injective u) (live:∀x,u x∈V) :
    Nonempty (Labels X V.card) := by
  let g : V ≃ Fin V.card := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  exact ⟨⟨fun i=>g ⟨u i,live i⟩,fun _ _ e=>inj (congrArg Subtype.val (g.injective e))⟩⟩

private theorem axis_inj {g:X→Pt ℂ} (inj:Function.Injective g)
    (real:∀x,(g x).2=S.star (g x).1) (b:Bool) :
    Function.Injective (fun x=>Strata.coord b (g x)) := by
  intro i j e
  have a : (g i).1=(g j).1 := by
    cases b with
    | true => exact e
    | false =>
      change (g i).2=(g j).2 at e
      rw [real,real] at e
      simpa only [S.twice] using congrArg S.star e
  exact inj (Prod.ext a (by rw [real,real,a]))

def castTableBase (d:Frame V A s P C k h γ) (l:Seats V A s H) (sep:Separate l) :
    Realization ℂ H where
  p x := mapVec d.v (d.p (l.p x))
  q y := mapVec d.v (d.p (l.q y))
  r z := mapVec d.v (d.p (l.r z))
  c x y z := mapVec d.v (d.c (l.c x y z))
  tri := by
    intro x y z t
    have ph := physical_map d.phys d.v
    have a:=ph.hit _ (l.edge _ _ _ t)
    obtain ⟨m,n,o⟩:=members l t
    exact ⟨a _ m,a _ n,a _ o,
      fun e=>sep.pq _ _ (ph.vertices (l.vertP x) (l.vertQ y) e),
      fun e=>sep.qr _ _ (ph.vertices (l.vertQ y) (l.vertR z) e),
      fun e=>sep.pr _ _ (ph.vertices (l.vertP x) (l.vertR z) e)⟩
  distinct := by
    intro x y z x' y' z' t u e
    have ph := physical_map d.phys d.v
    exact sep.unique t u (ph.centers (l.edge _ _ _ t) (l.edge _ _ _ u) e)

theorem staged [DecidableEq α] (D:Design A s V γ) (sh:M1.sharp s A P)
    (sl:∀u,S.star u=Star.star u)
    (d:Frame V A s P C k h γ) (l:Seats V A s H) (sep:Separate l) :
    ∃J:Realization ℂ H,Table J S V.card ∧ D2.Off J ∧ Ground l d.p d.c d.v J := by
  let J:=castTableBase d l sep
  have ph:=physical_map d.phys d.v
  have a (x:X):(J.p x).2=S.star (J.p x).1:=
    Eq.trans (d.match_.rv _ (l.vertP x)) (sl _).symm
  have b (y:Y):(J.q y).2=S.star (J.q y).1:=
    Eq.trans (d.match_.rv _ (l.vertQ y)) (sl _).symm
  have c (z:Z):(J.r z).2=S.star (J.r z).1:=
    Eq.trans (d.match_.rv _ (l.vertR z)) (sl _).symm
  have u:Function.Injective J.p :=
    fun i j e=>sep.p (ph.vertices (l.vertP i) (l.vertP j) e)
  have v:Function.Injective J.q :=
    fun i j e=>sep.q (ph.vertices (l.vertQ i) (l.vertQ j) e)
  have w:Function.Injective J.r :=
    fun i j e=>sep.r (ph.vertices (l.vertR i) (l.vertR j) e)
  refine ⟨J,⟨⟨axis_inj u a,axis_inj v b,axis_inj w c⟩,a,b,c,sep.latin D,
      names sep.p l.vertP,names sep.q l.vertQ,names sep.r l.vertR,?_⟩,?_,
    ⟨fun _=>rfl,fun _=>rfl,fun _=>rfl,fun _ _ _ _=>rfl⟩⟩
  · exact_mod_cast D.size
  intro x y z t
  exact (d.pairs (l.vertQ y) (l.vertR z)).trans_ne
    (sh _ (l.edge _ _ _ t) _ (members l t).2.1 _ (members l t).2.2 (sep.qr y z))

end
end Erdos104.Anchor

namespace Erdos104C4.Link
open Erdos104.Anchor (Scarce Separate)
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open Erdos104D1 (Clear)
open scoped Classical

variable {X Y Z α E : Type} {H:X→Y→Z→Prop} {J:Realization ℂ H}
    {V:Finset α} {A:Finset E} {s:E→Finset α}
    {P:α→Pt ℂ} {C:E→Pt ℂ} {k h t p:ℕ} {γ ε:ℝ}
    {l:Seats V A s H} {role:α→Prop}

theorem Ground.clearQ (d:Erdos104.Anchor.Frame V A s P C k h γ)
    (g:Ground l d.p d.c d.v J) (a:Separate l)
    (r:Scarce V P role t ε) (here:∀y,role (l.q y))
    (cost:(p:ℝ)*ε≤1) (U:Finset Y) : Clear U J.q t p V.card :=
  fun _ b w=>(d.push r).pull a.q l.vertQ here g.q cost U b w

theorem Ground.clearR (d:Erdos104.Anchor.Frame V A s P C k h γ)
    (g:Ground l d.p d.c d.v J) (a:Separate l)
    (r:Scarce V P role t ε) (here:∀z,role (l.r z))
    (cost:(p:ℝ)*ε≤1) (U:Finset Z) : Clear U J.r t p V.card :=
  fun _ b w=>(d.push r).pull a.r l.vertR here g.r cost U b w

end Erdos104C4.Link

#print axioms Erdos104.Anchor.staged
#print axioms Erdos104C4.Link.Ground.clearQ
#print axioms Erdos104C4.Link.Ground.clearR
