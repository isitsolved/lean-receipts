import AnchorFamily104
import M1Sharp104
import PoseBill104

/-! Finite simultaneous specialization. The tariff function is chosen
before the menu, query degrees and geometric data; in particular a late
large jet order never increases the earlier jet fees. -/
namespace Erdos104.Anchor
open A0 A2 Finset Erdos104C4.FourEdge
open Erdos104C4.Link (Seats Ground)
open Erdos104D1 (Clear)
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open CapScaleVal101 Erdos104Valuation
open scoped Classical
noncomputable section

variable {X Y Z α E:Type} [Fintype Y] [Fintype Z]
    {H:X→Y→Z→Prop} {S:RealSlice ℂ}
    {V:Finset α} {A:Finset E} {s:E→Finset α}
    {P:α→Pt ℂ} {C:E→Pt ℂ} {γ:ℝ} {l:Seats V A s H}
    {fee:ℕ→ℕ} {I:Finset ℕ} {d p:ℕ}

structure Panel (S:RealSlice ℂ) (P:α→Pt ℂ) (C:E→Pt ℂ) (l:Seats V A s H)
    (γ:ℝ) (fee:ℕ→ℕ) (I:Finset ℕ) (d p:ℕ) where
  base : Frame V A s P C 2 (fee 2) γ
  lane : ∀i∈I, Extra base i (fee i)
  J : Realization ℂ H
  table : Table J S V.card
  off : D2.Off J
  ground : Ground l base.p base.c base.v J
  clearQ : ∀U:Finset Y, Clear U J.q d p V.card
  clearR : ∀W:Finset Z, Clear W J.r d p V.card
  minimum : ∀x:X, γ*(V.card:ℝ) ≤ (edges H x univ univ).card
  mass : γ*(V.card:ℝ)^2 ≤ 3*(A.card:ℝ)
  small : γ≤1

namespace Panel
variable (b:Panel S P C l γ fee I d p)

abbrev run (i:ℕ) (hi:i∈I) : Frame V A s P C i (fee i) γ :=
  (b.lane i hi).second

theorem aligned (i:ℕ) (hi:i∈I) :
    Ground l (b.run i hi).p (b.run i hi).c (b.run i hi).v b.J :=
  b.ground

/-- All comparisons below are definitional. There is no map between
different fields, change of origin or fee renormalization here. -/
theorem identical (i j:ℕ) (hi:i∈I) (hj:j∈I) :
    (b.run i hi).K = (b.run j hj).K ∧
    (b.run i hi).v = (b.run j hj).v ∧
    (b.run i hi).τ = (b.run j hj).τ ∧
    (b.run i hi).p = (b.run j hj).p ∧
    (b.run i hi).c = (b.run j hj).c ∧
    (b.run i hi).m = (b.run j hj).m ∧
    (b.run i hi).Z = (b.run j hj).Z ∧
    (b.run i hi).S = (b.run j hj).S ∧
    (b.run i hi).B = (b.run j hj).B :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem common_layers (i j:ℕ) (hi:i∈I) (hj:j∈I) (o:A1.Spot b.base.K) (t:ℤ) :
    A0.freq (functionPlaces b.base.K) (b.run i hi).m (b.run i hi).p (b.run i hi).c
      A s ⟨o,t⟩ =
    A0.freq (functionPlaces b.base.K) (b.run j hj).m (b.run j hj).p (b.run j hj).c
      A s ⟨o,t⟩ := rfl

theorem requested {d' p':ℕ} (de:d'≤d) (pe:p'≤p) :
    (∀U:Finset Y,Clear U b.J.q d' p' V.card) ∧ (∀W:Finset Z,Clear W b.J.r d' p' V.card) :=
  ⟨fun U=>(b.clearQ U).down de pe, fun W=>(b.clearR W).down de pe⟩

theorem read {ι:Type} {L:Finset ι} {jet deg margin:ι→ℕ}
    (a:Panel S P C l γ fee (L.image jet) (L.sup deg) (L.sup margin))
    (i:ι) (hi:i∈L) :
    Ground l (a.run (jet i) (mem_image_of_mem jet hi)).p
      (a.run (jet i) (mem_image_of_mem jet hi)).c
      (a.run (jet i) (mem_image_of_mem jet hi)).v a.J ∧
    (∀U:Finset Y,Clear U a.J.q (deg i) (margin i) V.card) ∧
    (∀W:Finset Z,Clear W a.J.r (deg i) (margin i) V.card) :=
  ⟨a.aligned (jet i) (mem_image_of_mem jet hi), a.requested (Finset.le_sup (f:=deg) hi) (Finset.le_sup (f:=margin) hi)⟩

end Panel

theorem ticket (p:ℕ) : 0 < 1/((p:ℝ)+1) ∧ (p:ℝ)*(1/((p:ℝ)+1))≤1 := by
  refine ⟨by positivity,?_⟩
  rw [←mul_div_assoc,mul_one]
  exact (div_le_one (by positivity)).mpr (by linarith)

set_option maxHeartbeats 2200000 in
theorem simultaneous (γ:ℝ) (pos:0<γ) :
    ∃fee:ℕ→ℕ,(∀i,0<fee i) ∧
      ∀I:Finset ℕ,(∀i∈I,1 < i) → ∀d p:ℕ,∀ ε:ℝ,(p:ℝ)*ε≤1 →
      ∀{X Y Z α E:Type} [Fintype Y] [Fintype Z] [DecidableEq α]
        {H:X→Y→Z→Prop} {S:RealSlice ℂ} {V:Finset α} {A:Finset E} {s:E→Finset α}
        {P:α→Pt ℂ} {C:E→Pt ℂ},
      Design A s V γ → A0.Physical A s V P C → M1.Shape A s P →
      (∀i∈V,(P i).2=Star.star (P i).1) → (∀e∈A,(C e).2=Star.star (C e).1) →
      (∀u,S.star u=Star.star u) →
      ∀l:Seats V A s H,Separate l → Complete l →
      ∀{Q R:α→Prop},(∀y,Q (l.q y)) → (∀z,R (l.r z)) →
      Scarce V P Q d ε → Scarce V P R d ε →
      Nonempty (Panel S P C l γ fee I d p) := by
  obtain ⟨f,pf,up⟩:=many γ pos
  refine ⟨f,pf,?_⟩
  intro M valid t m ε price X Y Z α E _ _ _ H S V A s P C D ph g rv re sl
    seats a cover Q R locQ locR rq rr
  have sh:=g.sharp ph D.three
  obtain ⟨d,extras⟩:=up 2 (by decide) M valid D ph sh g rv re
  obtain ⟨J,T,o,G⟩:=staged D sh sl d seats a
  refine ⟨⟨d,fun i hi=>Classical.choice (extras i hi),J,T,o,G,
    Ground.clearQ d G a rq locQ price,Ground.clearR d G a rr locR price,
    a.minimum_all cover D, design_mass D,?_⟩⟩
  obtain ⟨e,he⟩:=D.links
  obtain ⟨x,_,_,_,_⟩:=cover e he
  have s₀:=capEdges T x univ univ
  have t₀:γ*(V.card:ℝ)≤(V.card:ℝ):=
    (a.minimum_all cover D x).trans (Nat.cast_le.mpr s₀)
  exact le_of_mul_le_mul_right (by rw [one_mul]; exact t₀) D.size

end
end Erdos104.Anchor
#print axioms Erdos104.Anchor.simultaneous
#print axioms Erdos104.Anchor.Panel.identical
#print axioms Erdos104.Anchor.Panel.common_layers
#print axioms Erdos104.Anchor.Panel.requested
