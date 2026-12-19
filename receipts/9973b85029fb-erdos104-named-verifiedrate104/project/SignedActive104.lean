import Panel104
import SignedCells104
import C4Totals104

/-! A single signed coordinate at a cell interior, with both original
projections, and all three rotated diameter exclusions. -/
namespace Erdos104.Anchor
open Finset A0 A1 A2 UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE
open Erdos104C4.Link (Seats meters)
open scoped Classical
noncomputable section
variable {α E : Type} {V:Finset α} {A:Finset E} {s:E→Finset α}
  {P:α→ℂ × ℂ} {C:E→ℂ × ℂ} {k h:ℕ} {γ:ℝ}
  (d:Frame V A s P C k h γ)

def Frame.activeAt (p:Spot d.K) (u:ℝ) (i j:α) : Prop :=
  (meters d.K p).inside ((d.m p:ℝ)+u) (d.dx i j) ∧
    (meters d.K p).inside (-((d.m p:ℝ)+u)) (d.dy i j)

def Frame.active (t:d.Site) (i j:α) : Prop := d.activeAt t.1 ((t.2:ℝ)+1/2) i j

theorem Frame.center_shift [DecidableEq α] (D:Design A s V γ) (p:Spot d.K) :
    Erdos104C4.Bridge.centerShift d p=(d.m p:ℝ) := by
  by_cases hp:p∈d.Z
  · exact if_pos hp
  rw [Erdos104C4.Bridge.centerShift,if_neg hp,d.med.off d.cov D p hp,Int.cast_zero]

variable {X Y Z:Type} [Fintype Y] [Fintype Z] {H:X→Y→Z→Prop} {S:RealSlice ℂ}
  {l:Seats V A s H} {fee:ℕ→ℕ} {I:Finset ℕ} {u v:ℕ}

theorem Panel.rotate (b:Panel S P C l γ fee I u v) (a:Separate l) (sh:M1.sharp s A P) :
    D2.Off (rotateR b.J) ∧ D2.Off (rotateR (rotateR b.J)) := by
  constructor
  · intro y z x t
    change H x y z at t
    change dist2 (b.J.r z) (b.J.p x) ≠ 4
    rw [←b.ground.r z,←b.ground.p x]
    exact (b.base.pairs (l.vertR z) (l.vertP x)).trans_ne
      (sh _ (l.edge x y z t) _ (members l t).2.2 _ (members l t).1 (a.pr x z).symm)
  intro z x y t
  change H x y z at t
  change dist2 (b.J.p x) (b.J.q y) ≠ 4
  rw [←b.ground.p x,←b.ground.q y]
  exact (b.base.pairs (l.vertP x) (l.vertQ y)).trans_ne
    (sh _ (l.edge x y z t) _ (members l t).1 _ (members l t).2.1 (a.pq x y))

end
end Erdos104.Anchor
#print axioms Erdos104.Anchor.Panel.rotate
#print axioms Erdos104.Anchor.Frame.center_shift
