import D2Schedule104
import SignedMixed104

/-! Exact G2 tests for D4. Predicates on Q and R may be arbitrary,
but their joint restriction is always a rectangle. -/
namespace Erdos104C4.Bridge
open Erdos104.OrderDet Erdos104.A1 Erdos104.Anchor CapScaleVal101
open Link Finset UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical

variable {α E X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {H : X → Y → Z → Prop} {V : Finset α} {A : Finset E} {s : E → Finset α}
    {U : α → ℂ × ℂ} {O : E → ℂ × ℂ} {γ c : ℝ} {l : Seats V A s H}
    {sl : RealSlice ℂ} {τ : ℕ → ℕ} {M : Finset ℕ} {g p : ℕ}


open Erdos104 Erdos104.Sampling Erdos104.Sampling.Sweep Erdos104Valuation
open Erdos104.Anchor.Roster


namespace Dial

variable [DecidableEq α] (b : Panel sl U O l γ τ M g p) (r : Roster l)
    (D : A0.Design A s V γ) {S : Finset (Spot b.base.K)}
    {lo hi : Spot b.base.K→ℤ}
    {δ ε η B : ℝ}


def firstTest (i : A→Prop) : Prop :=
  ∃ (f:Y→Prop) (g:Z→Prop), ∀ e, i e ↔ f (r.y e) ∧ g (r.z e)

def secondTest (i : A→Prop) : Prop :=
  ∃ g:Z→Prop, ∀ e, i e ↔ g (r.z e)

def thirdTest (i : A→Prop) : Prop :=
  ∃ f:Y→Prop, ∀ e, i e ↔ f (r.y e)

def axis (right : Bool) : b.base.Site→α⊕E→Erdos104.Anchor.Frame.Name V :=
  if right then b.base.right else b.base.left

structure Envelope (L : Finset b.base.Site) (right : Bool)
    (center : b.base.Site → Erdos104.Anchor.Frame.Name V → ℝ) (fee : ℝ) : Prop where
  first : D3.Envelope (flat A D.links) L (fun _=>1)
    (fun i=>(r.useName (axis b right i)).p) center (fun _=>firstTest r) fee
  second : D3.Envelope (flat A D.links) L (fun _=>1)
    (fun i=>(r.useName (axis b right i)).q) center (fun _=>secondTest r) fee
  third : D3.Envelope (flat A D.links) L (fun _=>1)
    (fun i=>(r.useName (axis b right i)).r) center (fun _=>thirdTest r) fee

def Budget (width fee : ℝ) :=
  ∀ (L : Finset b.base.Site), ((L.card:ℝ) ≤ width*b.base.S) →
    ∀ right:Bool,∃ center, Envelope b r D L right center (fee*b.base.S)

end Dial
end
end Erdos104C4.Bridge
#check Erdos104C4.Bridge.Dial.Budget
