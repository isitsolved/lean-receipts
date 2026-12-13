import CapAxis101

/-!
# Closing the gap between finite and limiting separation

The original strict 4η separation need not remain strict. Keep η in the
empirical sums and choose η/2 only in the limiting projection chart.
-/
namespace CapBuffer101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101
  CapRoot101 CapRound101 CapUI101 CapTest101 CapProduct101 CapSlice101
  CapSlide101 CapScalar101 CapBump101 CapWindow101 CapJet101 CapAverage101
  CapActive101 CapRegular101 CapHats101 CapPhysical101 CapApproach101
  CapQuadratic101 CapScaled101 CapPeriodic101 CapCalib101 CapIdent101 CapOrder101 CapPattern101 CapAxis101

variable {V I R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
  {r b L η δ ρ A : R} {μ Z : State R} {c : R×R}
  {i j l : Role} {D m m₀ : Nat}
  {p : Setup (η/2) δ r b L c} {S : Nat → Batch V I R η A D m m₀}

/-- The diagonal data, with no offset identities or residual convergence assumed. -/
structure Packet (p : Setup (η/2) δ r b L c) (S : Nat → Batch V I R η A D m m₀) where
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

theorem safe (n : Nat) : Safe r L b η (S n).depth := by
  rw [h.depth]
  have := halve η
  have hη := (S n).v.frame.width
  have hd := (S n).inside.1
  rw [h.depth] at hd
  have h₁ := OrderedRing.mul_pos hη hd
  have h₂ := congrArg (fun a => a*δ) (halve η)
  have h₃ := p.safe
  unfold CapRegular101.Safe at *
  grind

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

theorem positive (ha : Accumulates R)
    (hz : Follows (fun n => CapApproach101.sample (S n)) Z)
    (ht : ∀ n, (S n).scale=1) : PositiveData p Z (responses S) :=
  ⟨(CapFollows101.positive hz).1,(CapFollows101.positive hz).2.2,normal S,
    fun i j _ => h.base_mass hz i j,all_plain S ha h.tracks hz ht h.pos h.localMass h.often⟩

theorem local_positive (ha : Accumulates R) (hc : Complete R) (hm : CapBoxArea101.Law μ)
    (hy : Follows (fun n => CapApproach101.sample (S n)) Z) (ht : ∀ n, (S n).scale=1)
    (q : Model p) (hp : CapPropagation101.Spot Z c)
    {z : R×R} (hz : CapPropagation101.Spot Z z) (hne : c≠z)
    (hclose : Near ρ c z) (hρ : 2*L*ρ ≤ b)
    {β : R} (hβ : 4*L*β ≤ b) :
    ∃ d, Here Z μ c β d := by
  have hd := h.positive ha hy ht
  have h₁ := hd.independent ha hc q.outer q.first q.second q.third q.fourth q.shear
    q.other q.small q.large hp hz hne hclose hρ
  have hg := anchor_area ha hm p q.outer
  obtain ⟨h₂,h₃⟩ := p.area ha hm q.outer hg
  exact local_area ha p.safe.2.1 (p.chart q.outer) hβ (by grind : (1:R)≠0)
    hd.algebra (CapFollows101.positive hy).2.1 hm.alg (fun s _ => hm.stable s) h₁ h₂ h₃

end Packet

/-- Angular selection precedes and is independent of the limiting
normalization. The batch here has only its anchor responses fixed. -/
structure Windows (S : Nat → Batch V I R η A D m m₀) (c : R×R) (δ r b : R) where
  w : Nat → R
  N : Nat → R
  ε : Nat → R
  e : Nat → R
  picks : Nat → Role → R
  t : Role → R
  ρ : R
  τ : R
  center : ∀ n, (S n).c=c
  depth : ∀ n, (S n).depth=δ
  anchors : ∀ n i, (S n).test i none=CapWindow101.anchor r
  pos : 0 < ρ
  localMass : ∀ n, ρ*counts (S n).p (S n).root ≤ localCount (S n).p (S n).root c r
  chosen : ∀ n, Chosen (S n) (w n) (N n) r ρ τ (picks n)
  angular : ∀ n, budget (allowance r (CapAxis101.scale (η/2)) b (ε n))
    (counts (S n).p (S n).root) ((S n).G (S n).root)
    (w n) (N n) r ρ τ (S n).scale (e n)
  smooth : ∀ n, 0 < ε n
  accurate : ∀ n, 0 < e n
  small : Tends ε 0
  cost : Tends e 0
  width : Tends w 0
  slopes : ∀ i, Tends (fun n => picks n i) (t i)

namespace Windows

variable (w : Windows S c δ r b)

noncomputable def tune (w : Windows S c δ r b)
    (p : Setup (η/2) δ r b (CapAxis101.scale (η/2)) c) (n : Nat) :
    Batch V I R η A D m m₀ :=
  { S n with
    test := fun i => CapRegular101.approx r (p.a i) (p.k i) (w.ε n)
    active := fun i => by
      have hh := (S n).active i
      rw [w.anchors] at hh
      exact hh }

include w

theorem packet (hs : Safe r (CapAxis101.scale (η/2)) b (η/2) δ) :
    ∃ p : Setup (η/2) δ r b (CapAxis101.scale (η/2)) c,
      Nonempty (Model p) ∧ Nonempty (Packet p (w.tune p)) := by
  have hη := (S 0).v.frame.width
  have hc := (S 0).inside
  rw [w.depth,w.center] at hc
  have ht := CapAxis101.separated S w.width w.slopes (fun n => (w.chosen n).windows)
  obtain ⟨p,hp,hM⟩ := normalize (by have := halve η; grind) ht hc hs
  refine ⟨p,hM,⟨w.w,w.N,w.ε,w.e,w.picks,w.ρ,w.τ,w.center,w.depth,w.pos,w.localMass,
    ?_,w.angular,fun n i => rfl,w.smooth,w.accurate,w.small,w.cost,w.width,?_⟩⟩
  · intro n
    have h := w.chosen n
    refine ⟨h.width,h.grid,h.mass,h.windows,?_⟩
    intro i j hb
    have he := h.lower i j hb
    unfold Batch.den Batch.read at he
    rw [w.anchors,w.anchors] at he
    exact he
  · rw [hp]
    exact w.slopes

theorem local_signed (ha : Accumulates R) (hm : CapBoxArea101.Law μ)
    (hs : Safe r (CapAxis101.scale (η/2)) b (η/2) δ)
    (hy : Follows (fun n => CapApproach101.sample (S n)) μ)
    (hz : Follows (corrected S μ) Z)
    (ht : Tends (fun n => (S n).scale) 0)
    (hx : ∀ n, CapDiscrepancy101.Scaled (S n))
    (hr : 4*CapAxis101.scale (η/2)*ρ ≤ b) :
    ∃ k, Here Z μ c ρ k := by
  obtain ⟨p,⟨q⟩,⟨h⟩⟩ := w.packet hs
  exact h.local_signed ha hm hy hz ht hx q.outer q.first q.second q.shear hr

theorem local_positive (ha : Accumulates R) (hc : Complete R) (hm : CapBoxArea101.Law μ)
    (hs : Safe r (CapAxis101.scale (η/2)) b (η/2) δ)
    (hy : Follows (fun n => CapApproach101.sample (S n)) Z) (ht : ∀ n, (S n).scale=1)
    (hp : CapPropagation101.Spot Z c)
    {z : R×R} (hz : CapPropagation101.Spot Z z) (hne : c≠z)
    (hclose : Near ρ c z) (hρ : 2*CapAxis101.scale (η/2)*ρ ≤ b)
    {β : R} (hβ : 4*CapAxis101.scale (η/2)*β ≤ b) :
    ∃ d, Here Z μ c β d := by
  obtain ⟨p,⟨q⟩,⟨h⟩⟩ := w.packet hs
  exact h.local_positive ha hc hm hy ht q hp hz hne hclose hρ hβ

end Windows


end CapBuffer101

#print axioms CapBuffer101.Packet.tangent
#print axioms CapBuffer101.Packet.local_signed
#print axioms CapBuffer101.Packet.local_positive
#print axioms CapBuffer101.Windows.packet
#print axioms CapBuffer101.Windows.local_signed
#print axioms CapBuffer101.Windows.local_positive
