import D2Ample104
import SignedMask104

/-! Two independent masks: a discrepancy test from the first G1/G2
calibration, a separate G3 omission test paid after choosing δ and ε. -/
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

structure Pass (sl:RealSlice ℂ) (γ:ℝ) (τ:ℕ→ℕ) (δ ε:ℝ) where
  task : Task
  read : ∀ {α E X Y Z:Type} [DecidableEq α] [Fintype X] [Fintype Y] [Fintype Z]
    {V:Finset α} {A:Finset E} {s:E→Finset α} {H:X→Y→Z→Prop} {l:Seats V A s H}
    {P:α→ℂ × ℂ} {C:E→ℂ × ℂ} {M:Finset ℕ} {g p:ℕ}
    (b:Panel sl P C l γ τ M g p) (r:Roster l) (D:A0.Design A s V γ),
    M1.sharp s A P → Ready task M g p V.card →
    ∀ {T:Finset (Spot b.base.K)} {lo hi:Spot b.base.K→ℤ},
    Erdos104.Anchor.Frame.Window b.base T lo hi →
      Both b r T (flat A D.links) δ ε

theorem test {δ ε:ℝ} (D₀ : UnitCircleNetwork.T4.QE.Grid.Split sl) (big : Large ℂ)
    (conj : ∀z,sl.star z=Star.star z) (hg : 0<γ) (τ : ℕ→ℕ)
    (hd : 0<δ) (he : 0<ε) : Nonempty (Pass sl γ τ δ ε) := by
  obtain ⟨η,pe,make⟩ := limits hg hd he
  obtain ⟨m⟩ := G1.mask D₀ big conj hg τ pe
  obtain ⟨f⟩ := make m.width m.positive
  let t : Task := {m.task with
    d:=max m.task.d (Erdos104.Sampling.degree (Fin f.d))
    r:=max m.task.r f.r
    n:=max m.task.n f.n}
  refine ⟨⟨t,?_⟩⟩
  intro α E X Y Z _ _ _ _ V A s H l P C M g p b r D sh ready T lo hi w
  have u : Ready m.task M g p V.card :=
    ⟨ready.1,(le_max_left _ _).trans ready.2.1,
      (le_max_left _ _).trans ready.2.2.1,(le_max_left _ _).trans ready.2.2.2⟩
  have ok : Fits f g p V.card := ⟨(le_max_right _ _).trans ready.2.1,
    (le_max_right _ _).trans ready.2.2.1,(le_max_right _ _).trans ready.2.2.2⟩
  have paid : Paid b w η m.width := by
    obtain ⟨cut,key,W,J⟩ := m.read b r D sh u w
    refine ⟨cut,key,W,?_⟩
    have eq : Frame.pairSet V = (V ×ˢ V).filter (fun x => x.1 ≠ x.2) := by
      ext a
      simp [Frame.pairSet]
    unfold G1.debt at J
    rw [eq] at J
    exact J
  obtain ⟨cut,key,W,J⟩ := paid
  exact twoRoles b r D hd f ok w W J

end Strip
end
end Erdos104C4.Bridge
#print axioms Erdos104C4.Bridge.Strip.test
