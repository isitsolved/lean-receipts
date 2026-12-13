import CapPick101
import CapFirst101

/-!
# Interior rigidity and first-child coercivity on actual finite arrays

The limiting positional premise is bounded-Lipschitz convergence only.
No angular probes, normalized shear, product identity, local invariance,
strip estimate, Jacobian, or interior conclusion is an assumption.
-/
namespace CapGerm101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101
  CapRoot101 CapRound101 CapUI101 CapTest101 CapProduct101 CapSlice101
  CapSlide101 CapScalar101 CapBump101 CapWindow101 CapJet101 CapAverage101
  CapActive101 CapRegular101 CapHats101 CapPhysical101 CapApproach101
  CapIdent101 CapOrder101 CapBuffer101 CapSequential101 CapPick101
variable {V I R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
  {r b η δ ρ τ A : R} {μ Z : State R} {c : R×R}
  {D m m₀ : Nat} {S : Nat → Batch V I R η A D m m₀}

def Small (η δ r b ρ : R) :=
  Safe r (CapAxis101.scale (η/2)) b (η/2) δ ∧ 0 < ρ ∧ 4*CapAxis101.scale (η/2)*ρ ≤ b

theorem radii (hη : 0 < η) (hd : 0 < δ) :
    ∃ r b ρ, Small η δ r b ρ := by
  have h₀ := OrderedRing.mul_pos (by have := halve η; grind : 0 < η/2) hd
  let L := CapAxis101.scale (η/2)
  obtain ⟨r,hr,hr'⟩ := small_pos _ h₀ 9
  obtain ⟨b,hb,hb'⟩ := small_pos _ h₀ (8*L)
  obtain ⟨ρ,hρ,hρ'⟩ := small_pos _ hb (4*L)
  unfold Small CapRegular101.Safe
  unfold L at *
  exact ⟨r,b,ρ,⟨hr,hb,by grind,by grind⟩,hρ,by grind⟩

theorem ordinary (hm : CapBoxArea101.Law μ)
    (hz : Follows (corrected S μ) Z) (ht : Tends (fun n => (S n).scale) 0) :
    Follows (fun n => CapApproach101.sample (S n)) μ := by
  intro C f hf e he
  have := halve e
  have hp : 0 < e/2 := by grind
  obtain ⟨d,hd,N,hN⟩ := hz C f hf 1 (by grind)
  obtain ⟨δ,hδ,hδ',hδ''⟩ := CapPropagation101.common hd hp
  obtain ⟨t,ht',hc⟩ := small_pos _ hp (2+Z f*Z f)
  obtain ⟨P,hP⟩ := ht t ht'
  refine ⟨δ,hδ,N+P,?_⟩
  intro n hn g hg hgf
  have h₁ := hN n (by omega) g hg (fun x y hu => by
    have := hgf x y hu
    unfold Box at *
    grind)
  have h₂ := hm.diff hg hf hgf
  have h₃ : Box t (S n).scale := by
    have := hP n (by omega)
    unfold Box at *
    grind
  have h₄ : Box (2+Z f*Z f) (corrected S μ n g) := by
    have := scalar_box (Z f)
    unfold Box at *
    grind
  have h₅ := box_mul h₄ h₃
  have h₆ : corrected S μ n g*(S n).scale=CapApproach101.sample (S n) g-μ g :=
    Field.div_mul_cancel (by have := (S n).positive;grind)
  rw [h₆] at h₅
  unfold Box at *
  grind

theorem plain (ha : Accumulates R) (hc : Complete R) (hm : CapBoxArea101.Law μ)
    (hτ : 0 < τ) (hf : ∀ n, Full (S n).p τ (S n).root)
    (hg : Tends (fun n => rate (S n)) 0)
    (hz : Follows (corrected S μ) Z)
    (ht : Tends (fun n => (S n).scale) 0)
    (hx : ∀ n, CapDiscrepancy101.Scaled (S n)) :
    CapPropagation101.Plain Z μ := by
  intro δ hd
  obtain ⟨r,b,ρ,hs,hρ,hh⟩ := radii (S 0).v.frame.width hd
  refine ⟨ρ,hρ,?_⟩
  intro c hi
  have hy := ordinary hm hz ht
  obtain ⟨d⟩ := draw ha hc hi hs hτ hf hg hy (CapFollows101.full ha hm hi)
  have ht' : Tends (fun n => (d.Q n).scale) 0 :=
    (reindex ht d.later).congr (fun n => (d.same n).scale.symm)
  exact d.windows.local_signed ha hm hs (d.samples hy) (d.signed hz) ht'
    (fun n => (d.same n).scaled (hx _)) hh

theorem first (ha : Accumulates R) (hc : Complete R) (hm : CapBoxArea101.Law μ)
    (hτ : 0 < τ) (hf : ∀ n, Full (S n).p τ (S n).root)
    (hg : Tends (fun n => rate (S n)) 0)
    (hz : Follows (corrected S μ) Z)
    (ht : Tends (fun n => (S n).scale) 0)
    (hx : ∀ n, CapDiscrepancy101.Scaled (S n)) :
    ∃ N, ∀ n, N ≤ n → 8*swing (counts (S n).p) (S n).root ≤ (S n).L (S n).root := by
  have hp := plain ha hc hm hτ hf hg hz ht hx
  obtain ⟨hd,hs⟩ := CapFollows101.signed hm.alg hz
  obtain ⟨k,hk⟩ := CapInteriorArea101.signed_interior ha hd (hs 2 (by grind))
    hm.alg (hm.stable 2) (CapFollows101.full ha hm) hp
  exact CapFirst101.first_limit ha hm hx ht hz hk


theorem positive_patch (ha : Accumulates R) (hc : Complete R) (hm : CapBoxArea101.Law μ)
    (hτ : 0 < τ) (hf : ∀ n, Full (S n).p τ (S n).root)
    (hg : Tends (fun n => rate (S n)) 0)
    (hy : Follows (fun n => CapApproach101.sample (S n)) Z)
    (ht : ∀ n, (S n).scale=1)
    (h : Small η δ r b ρ) (hi : Inside δ c)
    (hp : CapPropagation101.Spot Z c) {z : R×R}
    (hz : CapPropagation101.Spot Z z) (hne : c ≠ z) (hclose : CapScalar101.Near ρ c z) :
    ∃ k, Here Z μ c ρ k := by
  obtain ⟨d⟩ := draw ha hc hi h.1 hτ hf hg hy hp
  have ht' (n:Nat) : (d.Q n).scale=1 := (d.same n).scale.trans (ht _)
  have hη := (S 0).v.frame.width
  have hl := CapAxis101.scale_low (by have := halve η; grind : 0 < η/2)
  have := OrderedRing.mul_pos (by grind : 0 < CapAxis101.scale (η/2)) h.2.1
  exact d.windows.local_positive ha hc hm h.1 (d.samples hy) ht' hp hz hne hclose
    (by have := h.2.2; grind) h.2.2

theorem trigger (ha : Accumulates R) (hc : Complete R) (hm : CapBoxArea101.Law μ)
    (hτ : 0 < τ) (hf : ∀ n, Full (S n).p τ (S n).root)
    (hg : Tends (fun n => rate (S n)) 0)
    (hy : Follows (fun n => CapApproach101.sample (S n)) Z)
    (ht : ∀ n, (S n).scale=1) : CapPropagation101.Trigger Z μ := by
  intro δ hd
  obtain ⟨r,b,ρ,h⟩ := radii (S 0).v.frame.width hd
  refine ⟨ρ,ρ,h.2.1,h.2.1,?_⟩
  intro c z hi _ hne hclose hp hz
  exact positive_patch ha hc hm hτ hf hg hy ht h hi hp hz hne hclose

theorem positive_interior (ha : Accumulates R) (hc : Complete R) (hm : CapBoxArea101.Law μ)
    (hτ : 0 < τ) (hf : ∀ n, Full (S n).p τ (S n).root)
    (hg : Tends (fun n => rate (S n)) 0)
    (hy : Follows (fun n => CapApproach101.sample (S n)) Z)
    (ht : ∀ n, (S n).scale=1)
    (h : Small η δ r b ρ) (hi : Inside δ c)
    (hp : CapPropagation101.Spot Z c) {z : R×R}
    (hz : CapPropagation101.Spot Z z) (hne : c ≠ z) (hclose : CapScalar101.Near ρ c z) :
    ∃ k, 0<k ∧ CapInteriorArea101.Area Z μ k ∧
      ∀ {ε q}, Inside ε q → CapPropagation101.Spot Z q := by
  have hp' := positive_patch ha hc hm hτ hf hg hy ht h hi hp hz hne hclose
  obtain ⟨hd,hs,hD⟩ := CapFollows101.positive hy
  exact CapInteriorArea101.positive_interior ha hd (hs 2 (by grind))
    hm.alg (hm.stable 2) (CapFollows101.full ha hm) hD (trigger ha hc hm hτ hf hg hy ht)
    hi hp h.2.1 hp'

end CapGerm101

#print axioms CapGerm101.radii
#print axioms CapGerm101.ordinary
#print axioms CapGerm101.plain
#print axioms CapGerm101.first
#print axioms CapGerm101.positive_patch
#print axioms CapGerm101.trigger
#print axioms CapGerm101.positive_interior
