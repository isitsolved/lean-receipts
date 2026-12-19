import D2Axis104
import D4Tight104

/-! D4 first moments for the actual ordered endpoints. On the common
extended support the median, scale, offsets and probability stay fixed. -/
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

open CapVal101

def loss (ε:ℝ) (j:ℕ) (z:Spot b.base.K) : ℝ→Prop :=
  Sweep.tail (flat A D.links)
    (A0.D4.both (functionPlaces b.base.K) b.base.m b.base.p r.q r.u z)
    (A0.D4.root γ ε j ^ 2) (A0.D4.root γ ε j)⁻¹

omit [Fintype X] in
theorem moments (w : Erdos104.Anchor.Frame.Window b.base S lo hi) (he : 0<ε) :
    (∀ j, Budgeted S (loss b r D ε j) (A0.D4.fee b.base.S ε j)) ∧
    (∀ k, ∑ j∈range k, A0.D4.fee b.base.S ε j ≤ b.base.S*ε) := by
  let : CharZero b.base.K := ⟨fun i j eq=>
    Nat.cast_injective (R:=ℂ) (by simpa only [map_natCast] using congrArg b.base.v eq)⟩
  have cov : A0.Covers (functionPlaces b.base.K) S b.base.p b.base.c A s :=
    fun e h i hi p hp => b.base.cov e h i hi p (fun q=>hp (w.more q))
  have paid := A0.D4.actual_menu b.base.phys D (functionPrincipal b.base.K)
    cov b.base.m (flat A D.links) r.q r.u
    (fun a=>⟨a.val,a.property,(r.all_mem a).2.1,(r.all_mem a).2.2,(r.apart a a).2.2⟩) he
  have eq := (b.base.med.extend b.base.cov D w.more).1.trans b.base.scale
  rw [←eq]
  exact paid

end Dial
end
end Erdos104C4.Bridge
#print axioms Erdos104C4.Bridge.Dial.moments
