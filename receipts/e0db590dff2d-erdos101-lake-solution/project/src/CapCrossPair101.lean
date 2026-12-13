import CapInward101

/-!
# Split-center line products and actual cropped pair counts
-/
namespace CapCrossPair101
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
  CapSigned101 CapWindow101 CapScalar101 CapBump101 CapActive101 
variable {P : Batch V I R η A D m m₀} {S : Nat → Batch V I R η A D m m₀}
  {i j l : Role} {s t x y u v' h w τ ρ ε : R} {z c q : R×R}

open CapInward101
variable {M : R}
def spot (z : R×R) (h : R) := tube CapWindow101.full (anchor h) z

def coeff (P : Batch V I R η A D m m₀) (i : Role) (z : R×R) (h : R) :=
  total P.p P.root i (spot z h)

def raw (P : Batch V I R η A D m m₀) (i j : Role) (z c : R×R) (h r : R) :=
  mass (tileAtoms P.p P.root) (fun u =>
    reading P.v (i,j) (kernel (spot z h) (spot c r) (tile P.p.J 0 P.root)) u u)

def mix (P : Batch V I R η A D m m₀) (i j : Role) (z c : R×R) (h r : R) :=
  baseline P.p P.root i j (spot z h) (spot c r)

def Receipt (ok : Prop) (x y : R) := x≤y ∧ (ok → x=y)

theorem receipt_sum {T : Type} {l : List T} {f g : T → R} {ok : Prop}
    (hh : ∀ i ∈ l, Receipt ok (f i) (g i)) :
    Receipt ok (mass l f) (mass l g) :=
  ⟨mass_le l (fun i hi => (hh i hi).1),fun h => mass_congr l (fun i hi => (hh i hi).2 h)⟩

theorem coeff_pos (P : Batch V I R η A D m m₀) (i : Role) (z : R×R) (hh : 0<h) :
    0≤coeff P i z h :=
  all_nonneg P.p P.root z i hh

theorem cut_position (hh : 0<h) (hd : 9*h≤δ) (hb : Box 1 x)
    (hne : spot z h x (proj x q)≠0) :
    Box δ (proj x q-proj x z) := by
  unfold spot tube CapWindow101.full at hne
  rw [mask_true hb] at hne
  have hu : anchor h (proj x q-proj x z)≠0 := by grind
  have := anchor_support hh hu
  unfold Box at *
  grind

theorem line_receipt (v : View V I R η A D d m₀) (Y : V → R) (hb : Before i j)
    (hh : 0<h) (hr : 0<r) (h₁ : 9*h≤δ) (h₂ : 9*r≤δ) :
    Receipt (SafeMix v i j z c δ)
      (mass (CapBinary101.choose (cart (lines v.input.s η v.z v.X i) (lines v.input.s η v.z v.X j))
        (fun e => Half (CapProduct101.unit R) (point v.X Y e)))
        (fun e => spot z h (v.X e.1) (proj (v.X e.1) (point v.X Y e))*
          spot c r (v.X e.2) (proj (v.X e.2) (point v.X Y e))))
      (weightedLines v i Y (spot z h)*weightedLines v j Y (spot c r)) := by
  rw [mass_choose,mass_cart,weightedLines,weightedLines,← mass_mul]
  apply receipt_sum
  intro b hm
  rw [← mass_mul_right]
  apply receipt_sum
  intro a hm'
  have ha : Band η v.z v.X i a := ((mem_choose _ _).mp hm').2
  have hv : Band η v.z v.X j b := ((mem_choose _ _).mp hm).2
  have hne := slope_ne v.frame.apart v.frame.width
    (p := (a,b)) ⟨i,j,hb,ha,hv⟩
  obtain ⟨h₃,h₄⟩ := point_hits (Y:=Y) (p:=(a,b)) hne
  let u := point v.X Y (a,b)
  change Y a=proj (v.X a) u at h₃
  change Y b=proj (v.X b) u at h₄
  change Receipt _ (mask (Half (CapProduct101.unit R) u)
    (spot z h (v.X a) (proj (v.X a) u)*spot c r (v.X b) (proj (v.X b) u)))
    (spot z h (v.X a) (Y a)*spot c r (v.X b) (Y b))
  rw [h₃,h₄]
  by_cases hit : Half (CapProduct101.unit R) u
  · rw [mask_true hit]
    unfold Receipt
    grind
  rw [mask_false hit]
  constructor
  · unfold spot tube CapWindow101.full
    rw [mask_true ha.1,mask_true hv.1]
    exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) (anchor_nonneg hh _))
      (OrderedRing.mul_nonneg (by grind) (anchor_nonneg hr _))
  intro hs
  by_cases h₅ : spot z h (v.X a) (proj (v.X a) u)=0
  · rw [h₅];grind
  by_cases h₆ : spot c r (v.X b) (proj (v.X b) u)=0
  · rw [h₆];grind
  have hu := hs a b ha hv u (cut_position hh h₁ ha.1 h₅) (cut_position hr h₂ hv.1 h₆)
  apply False.elim
  apply hit
  unfold Inside at hu
  unfold Half CapProduct101.unit
  grind

theorem pair_receipt (P : Batch V I R η A D m m₀) (hb : Before i j) (z c : R×R)
    (hh : 0<h) (hr : 0<r) (h₁ : 9*h≤δ) (h₂ : 9*r≤δ) :
    Receipt (SafeMix P.v i j z c δ) (raw P i j z c h r)
      (coeff P i z h*coeff P j c r) := by
  let T := tile P.p.J 0 P.root
  let Y := moved T P.v.X P.v.Y
  have he := product_mean P.v.frame (tile_pos P.p.gauge.pos 0 P.root) hb
    (fun u t s => spot z h t (proj t u)*spot c r s (proj s u))
  have hv := line_receipt (z:=z) (c:=c) P.v Y hb hh hr h₁ h₂
  generalize hm : mass (CapBinary101.choose
    (cart (lines P.v.input.s η P.v.z P.v.X i) (lines P.v.input.s η P.v.z P.v.X j))
    (fun e => Half (CapProduct101.unit R) (point P.v.X Y e)))
    (fun e => spot z h (P.v.X e.1) (proj (P.v.X e.1) (point P.v.X Y e))*
      spot c r (P.v.X e.2) (proj (P.v.X e.2) (point P.v.X Y e)))=m at hv
  have hu : raw P i j z c h r=m := by
    unfold raw
    rw [← expand_mean]
    have he' : mean (tileAtoms P.p P.root) (fun u =>
        reading P.v (i,j) (kernel (spot z h) (spot c r) T) u u)=m/counts P.p P.root := by
      rw [←hm]
      exact he
    rw [he']
    change counts P.p P.root*(m/counts P.p P.root)=m
    have := P.populated
    have := Field.div_mul_cancel (x:=m) (by grind : counts P.p P.root≠0)
    grind
  rw [hu]
  exact hv

theorem near_unit {T : Tile R} (hz : CapApproach101.unit z.1 z.2) (hu : Half T q) :
    CapScalar101.Near 1 (norm T q) z := by
  have hh := (norm_half hu.pos q).mpr hu
  unfold Half CapProduct101.unit at hh
  unfold CapScalar101.Near Box
  unfold CapApproach101.unit at hz
  grind

theorem split_smooth {f g : R → R} (hf : Shape f M) (hg : Shape g M)
    (hz : CapApproach101.unit z.1 z.2) (hc : CapApproach101.unit c.1 c.2)
    (p : Prepared v) (root : Tag) :
    Smooth p root (2*(5*1*M)*(5*1*M)/(tile p.J 0 root).side)
      (kernel (tube CapWindow101.full f z) (tube CapWindow101.full g c) (tile p.J 0 root)) := by
  intro a ha t ht
  let S := tile p.J 0 a
  let T := tile p.J 0 root
  have hp : 0 < T.side := tile_pos p.gauge.pos 0 root
  have hu : Half S (v.pt t) := (mem_atTag.mp ht).2
  have hs : Half S S.lo := tile_lo p.gauge.pos 0 a
  have h₁ := near_unit hc (ha.half hu)
  have h₂ := near_unit hz (ha.half hs)
  have h₄ := near_unit hc (ha.half hs)
  have h₃ := norm_pair hp hu.closed hs.closed
  have hh := tensor_change (base_sample full_slope hf h₂) (base_sample full_slope hg h₁)
    (sample_change full_slope hf h₂ h₃) (sample_change full_slope hg h₄ h₃)
  have he : size p (2*(5*1*M)*(5*1*M)/T.side) a=2*(5*1*M)*(5*1*M)*(S.side/T.side) := by
    change 2*(5*1*M)*(5*1*M)/T.side*S.side=_
    rw [Field.div_eq_mul_inv,Field.div_eq_mul_inv]
    grind
  rw [he]
  exact hh

def cost (h : R) := 8*h+2*h+8+6/h

def Reserve (P : Batch V I R η A D m m₀) (M ε : R) :=
  expense M*counts P.p P.root*P.G P.root ≤ (ε*counts P.p P.root)*(ε*counts P.p P.root)

theorem cost_pos (hh : 0<h) : 0≤cost h := by
  have := (anchor_shape hh).size 0
  unfold cost
  unfold Box at *
  grind

theorem gap (ha : Accumulates R) (hb : Before i j) (hh : 0<h) (hr : 0<r)
    (hz : CapApproach101.unit z.1 z.2) (hc : CapApproach101.unit c.1 c.2)
    (he : 0<ε) (hs : Reserve P (cost h+cost r) ε) :
    Box (ε*counts P.p P.root) (raw P i j z c h r - mix P i j z c h r) := by
  let M := cost h+cost r
  let U := 2*(5*1*M)*(5*1*M)
  have h₁ : Shape (anchor h) M :=
    CapRegular101.inflate (anchor_shape hh) (by change cost h ≤ cost h + cost r;have := cost_pos hr;grind)
  have h₂ : Shape (anchor r) M :=
    CapRegular101.inflate (anchor_shape hr) (by change cost r ≤ cost h + cost r;have := cost_pos hh;grind)
  have ht := tile_pos P.p.gauge.pos 0 P.root
  have hU : U/(tile P.p.J 0 P.root).side*(tile P.p.J 0 P.root).side=U :=
    Field.div_mul_cancel (by grind)
  have hp : 0 ≤ U/(tile P.p.J 0 P.root).side := by
    have hu : 0 ≤ U := by unfold U;have := sq_nonneg (5*1*M);grind
    exact le_mul_cancel ht (by grind)
  have hm := angular_bound ha P.future hb hp (split_smooth h₁ h₂ hz hc P.p P.root)
  unfold covariance size at hm
  rw [hU,baseline_id] at hm
  change (raw P i j z c h r-mix P i j z c h r)*(raw P i j z c h r-mix P i j z c h r) ≤
    18*U*U*counts P.p P.root*P.G P.root at hm
  have hv : 18*U*U=expense M := by unfold U expense;grind
  rw [hv] at hm
  exact box_of_sq (by have := OrderedRing.mul_pos he P.populated;grind)
    (Std.IsPreorder.le_trans _ _ _ hm hs)

def Quiet (S : Nat → Batch V I R η A D m m₀) :=
  Tends (fun n => (S n).G (S n).root / counts (S n).p (S n).root) 0

theorem reserve_late (hg : Quiet S) (M : R) (he : 0<ε) :
    ∃ N, ∀ n, N≤n → Reserve (S n) M ε := by
  have ht := (tend_const (expense M)).mul hg
  obtain ⟨N,hN⟩ := ht _ (OrderedRing.mul_pos he he)
  refine ⟨N,?_⟩
  intro n hn
  let H := counts (S n).p (S n).root
  let g := (S n).G (S n).root
  have hu := (hN n hn).2
  change expense M*(g/H)-expense M*0 ≤ ε*ε at hu
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hu (sq_nonneg H)
  have hp : 0<H := (S n).populated
  have h₂ : g/H*H=g := Field.div_mul_cancel (by grind)
  have h₃ : expense M*H*g= (expense M*(g/H)-expense M*0)*(H*H) := by
    calc
      _ = expense M*H*(g/H*H) := congrArg (fun x => expense M*H*x) h₂.symm
      _ = _ := by grind
  have hv : expense M*H*g ≤ ε*H*(ε*H) := by
    rw [h₃]
    grind
  exact hv

end
end CapCrossPair101

#print axioms CapCrossPair101.pair_receipt
#print axioms CapCrossPair101.gap
#print axioms CapCrossPair101.reserve_late
