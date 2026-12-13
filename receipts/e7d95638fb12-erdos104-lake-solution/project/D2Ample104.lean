import D2Tariff104

/-! The D3 primary mask and the G3 sample mask are deliberately different.
The first selects the discrepancy and the second pays for the full
affine profile. In particular the second width is fixed *after* ε. -/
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


namespace Strip

variable [DecidableEq α] (b : Panel sl U O l γ τ M g p) (r : Roster l)
    (D : A0.Design A s V γ) {S : Finset (Spot b.base.K)}
    {lo hi : Spot b.base.K→ℤ} (w : Erdos104.Anchor.Frame.Window b.base S lo hi)
    {δ ε η B : ℝ}


structure Account (r : Roster l) (D : A0.Design A s V γ)
    (_w : Erdos104.Anchor.Frame.Window b.base S lo hi) (ε : ℝ) where
  u : b.base.Site→ℝ
  v : b.base.Site→ℝ
  total : ∀ t∈cells S lo hi,u t+v t=1
  keep : ∀ t∈cells S lo hi,0≤u t
  drop : ∀ t∈cells S lo hi,0≤v t
  threshold : ℝ
  nonneg : 0≤threshold
  works : D3.Works (1/γ^2) threshold ε
  short : threshold*(∑ t∈cells S lo hi,u t)≤b.base.S/8
  key : b.base.Site→Erdos104.Anchor.Frame.Name V
  omission : (∑ t∈cells S lo hi,v t*(flat A D.links).avg
      (D3.J (r.primary b.base t) (r.secondary b.base t) (key t))) ≤ b.base.S/8
  cap : ℝ
  cost : cap ≤ ε*b.base.S/192
  c₁ : b.base.Site→Erdos104.Anchor.Frame.Name V→ℝ
  c₂ : b.base.Site→Erdos104.Anchor.Frame.Name V→ℝ
  first : D3.G2 (flat A D.links) (cells S lo hi) u (r.primary b.base) (r.secondary b.base) c₁ cap
  second : D3.G2 (flat A D.links) (cells S lo hi) u (r.secondary b.base) (r.primary b.base) c₂ cap

theorem realJoint (he : 0<ε) (data : Account b r D w ε)
    (aff : Both b r S (flat A D.links) ε (1/64)) :
    ε/32*b.base.S ≤ room b S := by
  have upper (t) (ht : t∈cells S lo hi) : data.u t ≤ 1 :=
    (le_add_of_nonneg_right (data.drop t ht)).trans_eq (data.total t ht)
  have bill := jointBill r b.base (flat A D.links) ε he data.u upper (disk_price b r aff)
  exact r.calibrated D w data.total data.keep data.drop he data.nonneg data.works
    data.cost data.short data.key data.omission data.first data.second
    (jointFail r b.base (flat A D.links) ε) bill (fun _ _ _ good=>not_not.mp good)

def Paid (_w : Erdos104.Anchor.Frame.Window b.base S lo hi) (η B : ℝ) : Prop :=
  ∃ (cut : b.base.Site→Bool) (key : b.base.Site→Erdos104.Anchor.Frame.Name V),
    span _w cut ≤ B*b.base.S ∧ debt _w cut key ≤ η*(V.card:ℝ)^2*b.base.S

theorem ample (he : 0<ε) (a : Account b r D w ε)
    (f : Limits γ ε (1/64) η B) (ok : Fits f g p V.card)
    (pay : Paid b w η B) :
    ε/32*b.base.S ≤ room b S := by
  obtain ⟨cut,key,W,J⟩ := pay
  exact realJoint b r D w he a (twoRoles b r D he f ok w W J)

end Strip
end
end Erdos104C4.Bridge
#print axioms Erdos104C4.Bridge.Strip.realJoint
#print axioms Erdos104C4.Bridge.Strip.ample
