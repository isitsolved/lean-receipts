import CapCollar101
/-!
# A true first-child discrepancy is a clipped compact test plus a sparse error

The sparse error has the same cancellation at the root as the indicator
of a half-open child; no boundary mass convention is assumed of the limit.
-/
namespace CapQuarterError101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101
  CapRoot101 CapRound101 CapUI101 CapTest101 CapProduct101 CapSlice101
  CapSlide101 CapJet101 CapHats101 CapPhysical101 CapApproach101
  CapAverage101 CapStrip101 CapRows101
noncomputable section
open Classical
set_option maxHeartbeats 1000000
variable {V I R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] {η A δ : R} {D d m m₀ k : Nat}
  {v : View V I R η A D d m₀} {p : Prepared v}
  {a b root : Tag} {C E B J r : R} {f g : Fn R} {μ Z : State R}

open CapBoxArea101 CapCellMean101 CapDiscrepancy101 CapCut101 CapCollar101
variable {i j : Digit} {h x y : R} {z : R×R}
  {P : Batch V I R η A D m m₀} {S : Nat → Batch V I R η A D m m₀}
def atom (p : Prepared v) (root : Tag) (i : Digit) (h : R) (e : V×V) :=
  flag p root i e - applyAt p root (cut i h) e

def value (μ : State R) (p : Prepared v) (root : Tag) (i : Digit) (h : R) (a : Tag) :=
  zmark R root i a - CapCellMean101.avg μ p root (cut i h) a

def changeRate (P : Batch V I R η A D m m₀) (i : Digit) :=
  (counts P.p (extend P.root i)/counts P.p P.root - 1/4)/P.scale

theorem regular_cut (hm : Law μ) (p : Prepared v) (hj : Mark root j a)
    (i : Digit) (hh : Fits h) :
    CapTest101.Regular p a (2*h⁻¹*(tile p.J 0 root).side⁻¹)
      (atom p root i h) (value μ p root i h) := by
  intro b hb
  have hmj : Mark root j b := Nest.trans hj hb
  obtain ⟨h₁,h₂,h₃⟩ := CapCellMean101.regular hm p root a (cut_lip hh i) b hb
  refine ⟨?_,?_,?_⟩
  · unfold value follow
    rw [mass_sub]
    have hh' := mark_follow R hmj i
    unfold follow at h₁ hh'
    grind
  · intro c hc
    have hmj' : Mark root j c := Nest.trans hmj (children_nest hc)
    have := h₂ c hc
    unfold value
    rw [constant_mark R hmj' i,constant_mark R hmj i]
    unfold Box at *
    grind
  · intro e he
    have := h₃ e he
    unfold atom value
    rw [flag_mark p hmj i he]
    unfold Box at *
    grind

theorem cell_test (hm : Law μ) (p : Prepared v) (ha : a∈rows (k+1) root)
    (i : Digit) (hh : Fits (CapShift101.width (1:R) (k+1))) :
    CellTest p (atom p root i (CapShift101.width 1 (k+1))) (value μ p root i (CapShift101.width 1 (k+1))) 2 a := by
  obtain ⟨j,hj⟩ := marked ha
  refine ⟨?_,_,regular_cut hm p hj i hh,?_⟩
  · have hg := avg_box hm p root a (cut_lip hh i) (B:=1) (by
      intro z _
      have := cut_bounds hh i (norm (tile p.J 0 root) z).1 (norm (tile p.J 0 root) z).2
      unfold CapCellMean101.read Box
      grind)
    unfold value
    rw [constant_mark R hj i]
    unfold Box at *
    by_cases he : i=j
    · rw [mask_true he];grind
    · rw [mask_false he];grind
  · have := Field.mul_inv_cancel (show CapShift101.width (1:R) (k+1)≠0 from by have := hh.pos;grind)
    have hc : 2*(CapShift101.width (1:R) (k+1))⁻¹*CapShift101.width (1:R) (k+1)=2 := by grind
    rw [size_id p ha,hc]
    grind

theorem no_charge (hm : Law μ) (p : Prepared v) (ha : a∈rows (k+1) root)
    (hh : Fits (CapShift101.width (1:R) (k+1))) (hr : ¬Rim p.J root i (k+1) a) (t : R) :
    cell p (atom p root i (CapShift101.width 1 (k+1))) (value μ p root i (CapShift101.width 1 (k+1))) t a=0 := by
  obtain ⟨j,hj⟩ := marked ha
  have hg (z : R×R) (hz : Closed (tile p.J 0 a) z) :
      CapCellMean101.read (tile p.J 0 root) (cut i (CapShift101.width 1 (k+1))) z=zmark R root i a := by
    rw [constant_mark R hj i]
    exact away hh (at_district p.gauge.pos hj hz) (fun hb => hr ⟨z,hz,hb⟩)
  have h₁ (e : V×V) (he : e∈tileAtoms p a) : atom p root i (CapShift101.width 1 (k+1)) e=0 := by
    unfold atom applyAt
    rw [flag_mark p hj i he,hg _ (mem_atTag.mp he).2.closed]
    grind
  have h₂ : value μ p root i (CapShift101.width 1 (k+1)) a=0 := by
    have h₃ := hm.same
      (pixel_lip (cut_lip hh i) (tile_pos p.gauge.pos 0 root) (tile_pos p.gauge.pos 0 a))
      (lip_const (zmark R root i a))
      (fun _ _ hu => hg _ (embed_mem (tile_pos p.gauge.pos 0 a) hu))
    unfold value CapCellMean101.avg
    rw [h₃,hm.constant]
    grind
  unfold cell
  rw [mass_congr _ h₁,mass_zero,h₂]
  grind

theorem norm_shift (P : Batch V I R η A D m m₀) (k : Nat) (i : Digit) :
    mass (tileAtoms P.p P.root) (flag P.p P.root i)-
      density P (k+1)*mass (rows (k+1) P.root) (zmark R P.root i) =
        counts P.p P.root*P.scale*changeRate P i := by
  let u := counts P.p P.root
  let w := counts P.p (extend P.root i)
  have hp : 0<u := P.populated
  have hq := P.positive
  have he := Field.div_mul_cancel (x:=w/u-1/4) (by grind : P.scale≠0)
  have hf := Field.div_mul_cancel (x:=w) (by grind : u≠0)
  have hc := Field.div_mul_cancel (x:=(1:R)) (by grind : (4:R)≠0)
  have hd := (density_pos P (k+1)).2
  rw [←mark_sum (k:=k) P.root i] at hd
  rw [flag_sum]
  change w-_=u*P.scale*((w/u-1/4)/P.scale)
  change _=u at hd
  grind

theorem sparse_shift (ha : Accumulates R) (hm : Law μ) (hs : Scaled P)
    (ht : Tiny P.scale (k+1)) (hh : Fits (CapShift101.width (1:R) (k+1))) (i : Digit) :
    let x := changeRate P i - signal P μ (cut i (CapShift101.width 1 (k+1)))
    cnt R (3^(k+1))*(x*x)≤36*2*2*cnt R 28*cnt R (2^(k+1)) := by
  refine scaled ha hs ht _ (rim_count P.p.gauge.pos P.root i (k+1))
    (fun _ h _ => cell_test hm P.p h i hh) (fun _ h hr => no_charge hm P.p h hh hr _) ?_
  unfold atom value
  rw [mass_sub,mass_sub]
  have h₁ := norm_signal hm P (k+1) (cut_lip hh i)
  have h₂ := norm_shift P k i
  grind

end
end CapQuarterError101

#print axioms CapQuarterError101.sparse_shift
