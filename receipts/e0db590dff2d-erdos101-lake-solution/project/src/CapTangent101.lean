import CapIdent101
import CapDiscrepancy101

/-!
# C1 local rigidity from actual angular budgets and positional compactness

Both transposed shear tests use the same selected line-array responses.
All local calibration, finite-to-limit passage, thin-strip decay and
tent-to-physical-area steps are imported as proved theorems.
-/
namespace CapTangent101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101
  CapRoot101 CapRound101 CapUI101 CapTest101 CapProduct101 CapSlice101
  CapSlide101 CapScalar101 CapBump101 CapWindow101 CapJet101 CapAverage101
  CapActive101 CapRegular101 CapHats101 CapPhysical101 CapApproach101
  CapQuadratic101 CapScaled101 CapPeriodic101 CapCalib101 CapIdent101

variable {V I R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
  {r b L η δ ρ A : R} {μ Z : State R} {c : R×R}
  {i j l : Role} {D m m₀ : Nat}
  {p : Setup η δ r b L c} {S : Nat → Batch V I R η A D m m₀}

/-- The diagonal data, with no offset identities or residual convergence assumed. -/
structure Packet (p : Setup η δ r b L c) (S : Nat → Batch V I R η A D m m₀) where
  w : Nat → R
  N : Nat → R
  ε : Nat → R
  e : Nat → R
  picks : Nat → Role → R
  ρ : R
  τ : R
  center : ∀ n, (S n).c=c
  depth : ∀ n, (S n).depth=δ
  pos : 0 < ρ
  localMass : ∀ n, ρ*counts (S n).p (S n).root ≤ localCount (S n).p (S n).root c r
  chosen : ∀ n, Chosen (S n) (w n) (N n) r ρ τ (picks n)
  angular : ∀ n, budget (allowance r L b (ε n))
    (counts (S n).p (S n).root) ((S n).G (S n).root)
    (w n) (N n) r ρ τ (S n).scale (e n)
  probes : ∀ n i, (S n).test i=CapRegular101.approx r (p.a i) (p.k i) (ε n)
  smooth : ∀ n, 0 < ε n
  accurate : ∀ n, 0 < e n
  small : Tends ε 0
  cost : Tends e 0
  width : Tends w 0
  slopes : ∀ i, Tends (fun n => picks n i) (p.t i)

namespace Packet

variable (h : Packet p S)
include h

theorem tracks : Tracks S c L r b p.a p.k p.t := by
  apply track S p.safe.1 p.safe.2.1 h.chosen h.center h.probes p.gain _ h.slopes
    h.width h.smooth h.small
  intro i
  by_cases hi : i=Role.A
  · exact (p.room i .B (by grind)).left
  · exact (p.room i .A hi).left

theorem safe (n : Nat) : Safe r L b η (S n).depth := by rw [h.depth]; exact p.safe

theorem often (i j : Role) (hb : Before i j) : OftenAccurate S i j b :=
  compatible S hb h.chosen h.angular h.accurate h.cost h.smooth h.small p.gain h.safe h.probes

theorem base_mass (hy : Follows (fun n => CapApproach101.sample (S n)) μ) (i j : Role) :
    0 < anchorValue μ c r p.t i j :=
  CapApproach101.positive S h.tracks hy h.pos h.localMass i j

theorem tangent (ha : Accumulates R) (hm : CapBoxArea101.Law μ)
    (hy : Follows (fun n => CapApproach101.sample (S n)) μ)
    (hz : Follows (corrected S μ) Z)
    (ht : Tends (fun n => (S n).scale) 0)
    (hn : i≠j) (hl : l≠j) (hs : p.Shear i j l) :
    Tangent b (p.projected Z i j (p.jac μ i j))
      (tentValue (CapJet101.left (p.pair μ Z i j)))
      (tentValue (CapJet101.right (p.pair μ Z i j)))
      (tentValue (CapJet101.left (p.pair μ Z l j)))
      (p.pair μ Z i j none none) (p.pair μ Z l j none none) := by
  have he := all_signed S ha hm h.tracks h.safe hy hz h.pos h.localMass h.often
  obtain ⟨_,h₁⟩ := he i j hn
  obtain ⟨_,h₂⟩ := he l j hl
  have hd := (CapFollows101.signed hm.alg hz).1
  have h₃ := p.identifies ha hm hd hn hl hs (h.base_mass hy i j) (h.base_mass hy l j)
  have h₄ : Algebra (p.projected Z i j (p.jac μ i j)) := (p.chart hn).algebra hd c _
  have h₅ (n : Nat) : (S n).scale≠0 := by have := (S n).positive; grind
  exact CapJet101.tangent h₁ h₂ ht h₅ (normal S i) (normal S j) (normal S l) h₃ (sub h₄)

end Packet

namespace Packet

variable (h : Packet p S)
include h

theorem independent (ha : Accumulates R) (hm : CapBoxArea101.Law μ)
    (hy : Follows (fun n => CapApproach101.sample (S n)) μ)
    (hz : Follows (corrected S μ) Z)
    (ht : Tends (fun n => (S n).scale) 0)
    (hx : ∀ n, CapDiscrepancy101.Scaled (S n))
    (hn : i≠j) (hl : l≠j) (hl' : l≠i) (hs : p.Shear i j l) :
    Independent b (p.projected Z i j (p.jac μ i j)) := by
  have hs' : p.Shear j i l := fun x y => by rw [hs x y]; grind
  have hn' : j≠i := fun hz => hn hz.symm
  have h₁ := h.tangent ha hm hy hz ht hn hl hs
  have h₂ := h.tangent ha hm hy hz ht hn' hl' hs'
  have h₃ : p.pair μ Z j i=(fun u v => p.pair μ Z i j v u) :=
    (form_flip μ Z c r p.a p.k p.t j i).symm
  rw [h₃] at h₂
  have h₄ := CapDiscrepancy101.thin_limit ha hm hx ht hz (p.chart hn) c (p.jac μ i j) p.safe.2.1
  have h₅ := CapDiscrepancy101.thin_limit ha hm hx ht hz (p.chart hn') c (p.jac μ j i) p.safe.2.1
  exact of_tangent h₁ h₂ h₄ h₅

theorem local_signed (ha : Accumulates R) (hm : CapBoxArea101.Law μ)
    (hy : Follows (fun n => CapApproach101.sample (S n)) μ)
    (hz : Follows (corrected S μ) Z)
    (ht : Tends (fun n => (S n).scale) 0)
    (hx : ∀ n, CapDiscrepancy101.Scaled (S n))
    (hn : i≠j) (hl : l≠j) (hl' : l≠i) (hs : p.Shear i j l)
    (hr : 4*L*ρ ≤ b) :
    ∃ k, Here Z μ c ρ k := by
  obtain ⟨hd,hv⟩ := CapFollows101.signed hm.alg hz
  have hg := h.base_mass hy i j
  have h₁ := h.independent ha hm hy hz ht hx hn hl hl' hs
  obtain ⟨h₂,h₃⟩ := p.area ha hm hn hg
  have hk := p.jac_pos hg
  exact local_area ha p.safe.2.1 (p.chart hn) hr (by grind : p.jac μ i j≠0)
    hd hv hm.alg (fun s _ => hm.stable s) h₁ h₂ h₃

theorem product (ha : Accumulates R)
    (hz : Follows (fun n => CapApproach101.sample (S n)) Z)
    (ht : ∀ n, (S n).scale=1)
    (hn : i≠j) (hl : l≠j) (hs : p.Shear i j l) :
    CapSlide101.Product b (p.projected Z i j 1)
      (tentValue (fun u => p.pair Z Z i j u none))
      (tentValue (p.pair Z Z i j none))
      (tentValue (fun u => p.pair Z Z l j u none))
      (p.jac Z i j)⁻¹ (p.jac Z l j)⁻¹ := by
  have he := all_plain S ha h.tracks hz ht h.pos h.localMass h.often
  obtain ⟨hd,_,hp⟩ := CapFollows101.positive hz
  have h₃ := p.positive_identifies hd hn hl hs (h.base_mass hz i j) (h.base_mass hz l j)
  have h₄ : Algebra (p.projected Z i j 1) := (p.chart hn).algebra hd c _
  exact CapJet101.product (he i j hn) (he l j hl) (normal S i) (normal S j)
    (normal S l) h₃ (Setup.inv_pos (p.jac_pos (h.base_mass hz i j)))
    (sub h₄) (dom h₄ (p.pos hp hn))

end Packet


end CapTangent101

#print axioms CapTangent101.Packet.tracks
#print axioms CapTangent101.Packet.often
#print axioms CapTangent101.Packet.base_mass
#print axioms CapTangent101.Packet.tangent
#print axioms CapTangent101.Packet.independent
#print axioms CapTangent101.Packet.local_signed
#print axioms CapTangent101.Packet.product
