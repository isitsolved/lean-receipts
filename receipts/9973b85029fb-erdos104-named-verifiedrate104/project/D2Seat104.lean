import D2Collect104
import D2Moment104

/-! One physical good point, not one per test or one per orientation.
The tail roots are fixed from the first cutoff before the length k of
the requested prefix. No auxiliary sampling is performed here. -/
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


def reserve (a:Schedule sl γ c τ) := c*a.a/64

def headPrice (a:Schedule sl γ c τ) (k:ℕ) := (1/((k:ℝ)+1))*reserve a

theorem reserve_pos {a:Schedule sl γ c τ} (h:0<c) : 0<reserve a := by
  have := a.pos
  unfold reserve
  positivity

theorem headPrice_pos {a:Schedule sl γ c τ} {k:ℕ} (h:0<c) : 0<headPrice a k := by
  have := reserve_pos (a:=a) h
  unfold headPrice
  positivity

structure Layer (a:Schedule sl γ c τ) (request:ℕ→Ticket) (k:ℕ)
    (S:Finset (Spot b.base.K)) where
  x : Spot b.base.K
  h : ℝ
  lives : x∈S
  pos : 0<h
  sharp : D6.window a.b a.ρ (density b x h) (shifted b a.t x h)
  check : ∀ j<k, Answer b r D (request j) x h
  moment : ∀ j<k, ¬loss b r D (reserve a) j x h

set_option maxHeartbeats 2400000 in
theorem seat (a:Schedule sl γ c τ) (hc:0<c) (full:Complete l)
    (ok₁:Ready a.first M g p V.card) (ok₂:Ready a.second M g p V.card)
    (inc:book b⊆S) (w:Erdos104.Anchor.Frame.Window b.base S lo hi)
    (fat:c*b.base.S≤room b S) (request:ℕ→Ticket) {k:ℕ} (pk:0<k)
    (pay:∀ j<k, Order b r D S a.b (headPrice a k) (request j)) :
    Nonempty (Layer b r D a request k S) := by
  have make (j:ℕ) : ∃ f:Spot b.base.K→ℝ→Prop, j<k →
      Budgeted S f (headPrice a k*b.base.S) ∧
        ∀ x∈S,∀h:ℝ, 0<h → a.b≤density b x h → ¬f x h → Answer b r D (request j) x h := by
    by_cases h:j<k
    · obtain ⟨f,v⟩ := collect b r D inc a.cut (pay j h)
      exact ⟨f,fun _=>v⟩
    exact ⟨fun _ _=>False,fun m=>(h m).elim⟩
  choose f ok using make
  have hp := reserve_pos (a:=a) hc
  obtain ⟨price,total⟩:=moments b r D w hp
  let z : Stage (Spot b.base.K) :=
    {S:=S, L:=(sheet b a.t S).L, grid:=(sheet b a.t S).grid,
     E:=fun _=>∅, D2:=fun _ _=>False, C4:=fun _ _=>False,
     bD:=0, bC:=0, tests:=f, tails:=loss b r D (reserve a),
     cost:=fun _=>headPrice a k*b.base.S, fees:=A0.D4.fee b.base.S (reserve a)}
  have u : (∑j∈range k,z.fees j)≤c*a.a*b.base.S/64 :=
    (total k).trans_eq (by unfold reserve;ring)
  have v (j:ℕ) (hj:j<k) : Budgeted S (z.tests j) (z.cost j) ∧
      Budgeted S (z.tails j) (z.fees j) ∧
        z.cost j≤(1/((k:ℝ)+1))*(c*a.a*b.base.S/64) := by
    refine ⟨(ok j hj).1,price j,le_of_eq ?_⟩
    change headPrice a k*b.base.S=_
    unfold headPrice reserve
    ring
  have fixed : z.bD+z.bC≤c*a.a*b.base.S/64 := by
    change (0:ℝ)+0≤_
    have fa := a.pos
    have fb := b.base.pos
    rw [zero_add]
    positivity
  obtain ⟨y,hx,ph,_,_,_,check,result⟩:=a.selected b r.sep S z hc full ok₁ ok₂ inc fat
    fixed (Budgeted.none S) (Budgeted.none S) v u pk
  exact ⟨⟨y.1,y.2,hx,ph,result,
    fun j hj=>(ok j hj).2 y.1 hx y.2 ph result.1 (check j hj).1,
    fun j hj=>(check j hj).2⟩⟩

end Dial
end
end Erdos104C4.Bridge

#print axioms Erdos104C4.Bridge.Dial.seat
