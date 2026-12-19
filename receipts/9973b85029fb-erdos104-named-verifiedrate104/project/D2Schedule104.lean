import D2Bank104

/-! A finite, simultaneous D6 schedule. The positive density, centers
and denominator are those of the physical three-role table. D3 is
represented solely by a lower bound for the unshifted positive volume. -/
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


open Erdos104.Sampling.Sweep Erdos104.D6

structure Schedule (sl : RealSlice ℂ) (γ c : ℝ) (τ : ℕ → ℕ)
    extends Duplex sl γ c τ where
  t : ℝ
  ρ : ℝ
  lower : 0<t
  upper : t<1
  small : 0<ρ
  scale : ∀ D S : ℝ, D ≤ (2*base γ)*S →
    (1-t)*D ≤ t*(c*a*S/8) ∧ ρ*D ≤ c*a*S/8

theorem schedule (D : UnitCircleNetwork.T4.QE.Grid.Split sl) (big : Large ℂ) (τ : ℕ → ℕ)
    (hγ : 0<γ) (hc : 0<c) : Nonempty (Schedule sl γ c τ) := by
  obtain ⟨d⟩ := two D big τ hγ hc
  obtain ⟨t,ρ,a,b,p,q⟩ := thresholds d.pos hc (show 0<2*base γ by
    have := base_pos γ
    positivity)
  exact ⟨⟨d,t,ρ,a,b,p,q⟩⟩

namespace Schedule
variable (a : Schedule sl γ c τ)
    (b : Panel sl U O l γ τ M g p)
    (sep : Separate l) (S : Finset (Spot b.base.K)) (z : Stage (Spot b.base.K))

def layers : Layers (Spot b.base.K) := (sheet b a.t S).stage sep a.lower z

theorem estimates (full : Complete l)
    (ok₁ : Ready a.first M g p V.card) (ok₂ : Ready a.second M g p V.card)
    (inc : book b ⊆ S) (fat : c*b.base.S ≤ room b S) :
    let R := a.layers b sep S z
    Inputs R.all Layers.wt R.dx R.ex a.a a.b c b.base.S ∧
    a.ρ*Erdos104.D6.total R.all Layers.wt R.dx ≤ c*a.a*b.base.S/8 := by
  intro R
  let f := sheet b a.t S
  have e := a.scale _ _ (principal_cap b sep inc)
  refine ⟨f.valid sep a.lower z a.toDuplex full ok₁ ok₂ inc fat e.1,?_⟩
  rw [show Erdos104.D6.total R.all Layers.wt R.dx=principalMass b S from
    f.fullD sep a.lower z inc]
  exact e.2

include sep in
theorem selected (hc : 0<c) (full : Complete l)
    (ok₁ : Ready a.first M g p V.card) (ok₂ : Ready a.second M g p V.card)
    (inc : book b ⊆ S) (fat : c*b.base.S ≤ room b S)
    {k : ℕ}
    (fixed : z.bD+z.bC ≤ c*a.a*b.base.S/64)
    (d2 : Budgeted S z.D2 z.bD) (c4 : Budgeted S z.C4 z.bC)
    (tests : ∀ j<k, Budgeted S (z.tests j) (z.cost j) ∧
      Budgeted S (z.tails j) (z.fees j) ∧
        z.cost j ≤ (1/((k:ℝ)+1))*(c*a.a*b.base.S/64))
    (tails : ∑ j∈range k, z.fees j ≤ c*a.a*b.base.S/64) (pk : 0<k) :
    ∃ y : Spot b.base.K × ℝ,
      y.1∈S ∧ 0<y.2 ∧ y.2∉z.E y.1 ∧ ¬z.D2 y.1 y.2 ∧ ¬z.C4 y.1 y.2 ∧
      (∀ j<k, ¬z.tests j y.1 y.2 ∧ ¬z.tails j y.1 y.2) ∧
      window a.b a.ρ (density b y.1 y.2) (shifted b a.t y.1 y.2) := by
  let R := a.layers b sep S z
  obtain ⟨inputs,tiny⟩ := a.estimates b sep S z full ok₁ ok₂ inc fat
  have ready := R.room a.b a.ρ inputs hc b.base.pos a.small.le tiny fixed d2 c4
  have good := (R.keep a.b a.ρ).room (k:=k) ready tests tails
  obtain ⟨y,w⟩ := (R.keep a.b a.ρ).now good
  have e := (w 0 pk).1
  have t := R.chosen a.b a.ρ e
  exact ⟨y,e.1,t.1,e.2.2.1,e.2.2.2.1,e.2.2.2.2,fun j hj => (w j hj).2,t.2⟩

end Schedule

end
end Erdos104C4.Bridge
#print axioms Erdos104C4.Bridge.schedule
#print axioms Erdos104C4.Bridge.Schedule.estimates
#print axioms Erdos104C4.Bridge.Schedule.selected
