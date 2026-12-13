import CapBounded101
import CapPeriodic101

/-!
# Reframing first-child cutoffs on a fixed physical layer

The support is compact in the original open square, even when the tile
touches the boundary. Translates have equal limiting readings.
-/
namespace CapReframe101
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
open CapInward101 CapCrossPair101 CapCover101
open CapInteriorGrid101 CapBounded101
variable {M K γ : R} {i₀ j₀ n : Nat} {T U : Tile R} {i j : Digit}
def frame (z : R×R) (k : Nat) : Tile R := ⟨z,step R k⟩

def childTest (z : R×R) (k : Nat) (i : Digit) (h x y : R) :=
  CapCellMean101.read (frame z k) (cut i h) (x,y)

def Space (z : R×R) (k : Nat) :=
  0≤z.1 ∧ z.1+step R k≤1 ∧ 0≤z.2 ∧ z.2+step R k≤1

theorem pin_space (hi : i₀<2^k) (hj : j₀<2^k) :
    Space (pin R k i₀ j₀) k := by
  have h₀ := pin_unit (R:=R) hi hj
  have h₁ (a : Nat) (ha : a<2^k) : cnt R a * step R k + step R k≤1 := by
    have he := OrderedRing.mul_le_mul_of_nonneg_right
      (cnt_mono (R:=R) (by omega : a+1≤2^k))
      (by have := CapCover101.step_pos R k;grind : 0≤step R k)
    rw [cnt_succ,two_id] at he
    grind
  exact ⟨h₀.1,h₁ _ hi,h₀.2.2.1,h₁ _ hj⟩

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem mul_chain {u v a b : R}
    (h₁ : x*u=a-b) (h₂ : y*v=x-s) :
    y*(u*v)=a-(b+u*s) := by
  calc
    _ = (y*v)*u := by grind
    _ = _ := by rw [h₂];grind

theorem grid_norm (hg : Grid T U k i₀ j₀) (ht : 0<T.side) (hu : 0<U.side) (q : R×R) :
    norm (frame (pin R k i₀ j₀) k) (norm T q) = norm U q := by
  have hp : 0<(frame (pin R k i₀ j₀) k).side := CapCover101.step_pos R k
  obtain ⟨hx,hy⟩ := norm_id ht q
  obtain ⟨h₁,h₂⟩ := norm_id hp (norm T q)
  obtain ⟨h₃,h₄⟩ := norm_id hu q
  let p := norm (frame (pin R k i₀ j₀) k) (norm T q)
  have e₁ : p.1*U.side=q.1-U.lo.1 := by
    rw [hg.side,hg.x]
    exact mul_chain hx h₁
  have e₂ : p.2*U.side=q.2-U.lo.2 := by
    rw [hg.side,hg.y]
    exact mul_chain hy h₂
  change p=norm U q
  have := Field.mul_inv_cancel (by grind : U.side≠0)
  exact Prod.ext (by grind) (by grind)

theorem test_lip (hh : Fits h) (z : R×R) (k : Nat) (i : Digit) :
    Lip (2*h⁻¹*(step R k)⁻¹) (childTest z k i h) := by
  have ht : 0<(frame z k).side := CapCover101.step_pos R k
  refine ⟨?_,?_⟩
  · have h₀ := CapCover101.step_pos R k
    have h₁ := Field.mul_inv_cancel (by grind : step R k≠0)
    have h₂ : 0≤(step R k)⁻¹ := le_mul_cancel h₀ (by grind)
    exact OrderedRing.mul_nonneg (cut_lip hh i).1 h₂
  · intro x y p q ε hx hy
    exact read_lip (z:=(x,y)) (w:=(p,q)) (cut_lip hh i) ht hx hy

theorem test_inside (hh : Fits h) (hs : Space z k) (i : Digit) :
    CapInteriorArea101.Interior (h*step R k) (childTest z k i h) := by
  intro x y hn
  have ht : 0<(frame z k).side := CapCover101.step_pos R k
  have hv := cut_interior hh i (norm (frame z k) (x,y)).1 (norm (frame z k) (x,y)).2 hn
  obtain ⟨hx,hy⟩ := norm_id ht (x,y)
  obtain ⟨hp,hl,hu,hl',hu'⟩ := hv
  have h₀ : 0≤(frame z k).side := by grind
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hl h₀
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right hu h₀
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_right hl' h₀
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_right hu' h₀
  have hpos := OrderedRing.mul_pos hp ht
  unfold frame Space Inside at *
  grind

theorem test_open (hh : Fits h) (hs : Space z k) (i : Digit) :
    CapPeriodic101.Interior (childTest z k i h) := by
  intro x y hn
  have := test_inside hh hs i x y hn
  unfold Inside at *
  grind

theorem ramp_translate (a b : Bool) (h t z x : R) (ht : 0<t) :
    ramp a h ((x-z)/t) =
      ramp b h ((x+(edge R b-edge R a)*t-z)/t) := by
  have he : (x+(edge R b-edge R a)*t-z)/t=(x-z)/t+(edge R b-edge R a) := by
    have hv := Field.mul_inv_cancel (by grind : t≠0)
    rw [Field.div_eq_mul_inv,Field.div_eq_mul_inv]
    grind
  rw [he]
  unfold ramp
  congr 1
  unfold tent
  grind

theorem event_equal (ha : Accumulates R) (hm : Law μ)
    (hA : CapInteriorArea101.Area Z μ γ) (hh : Fits h) (hs : Space z k) (i j : Digit) :
    Z (childTest z k i h)=Z (childTest z k j h) := by
  have hp := OrderedRing.mul_pos hh.pos (CapCover101.step_pos R k)
  rw [hA hp (test_lip hh z k i) (test_inside hh hs i),
      hA hp (test_lip hh z k j) (test_inside hh hs j)]
  congr 1
  refine CapPeriodic101.translate ha hm (test_lip hh z k j) (test_open hh hs j)
    (test_open hh hs i) ((edge R j.1-edge R i.1)*step R k)
      ((edge R j.2-edge R i.2)*step R k) ?_
  intro x y
  unfold childTest CapCellMean101.read frame norm cut
  simp only
  rw [ramp_translate i.1 j.1 _ _ _ _ (CapCover101.step_pos R k),
      ramp_translate i.2 j.2 _ _ _ _ (CapCover101.step_pos R k)]

theorem root_value (P : Batch V I R η A D m m₀) (h : R) (i : Digit)
    (hg : Grid (tile P.p.J 0 P.root) (tile P.p.J 0 a) k i₀ j₀)
    (e : V×V) :
    applyAt P.p P.root (childTest (pin R k i₀ j₀) k i h) e=applyAt P.p a (cut i h) e := by
  have he := grid_norm hg (tile_pos P.p.gauge.pos _ _) (tile_pos P.p.gauge.pos _ _) (P.v.pt e)
  unfold applyAt childTest CapCellMean101.read
  exact congrArg (fun q:R×R => cut i h q.1 q.2) he

theorem outside (p : Prepared v) (a : Tag) (hh : Fits h) (i : Digit) (e : V×V)
    (hn : ¬Half (tile p.J 0 a) (v.pt e)) :
    applyAt p a (cut i h) e=0 := by
  let T := tile p.J 0 a
  apply Classical.byContradiction
  intro he
  have hc : Inside h (norm T (v.pt e)) :=
    cut_interior hh i (norm T (v.pt e)).1 (norm T (v.pt e)).2 he
  apply hn
  apply (norm_half (tile_pos p.gauge.pos 0 a) _).mp
  change Half (CapProduct101.unit R) (norm T (v.pt e))
  unfold Half CapProduct101.unit
  unfold Inside at hc
  grind

theorem test_sum (P : Batch V I R η A D m m₀) (hh : Fits h) (i : Digit)
    (ha : a∈rows k P.root)
    (hg : Grid (tile P.p.J 0 P.root) (tile P.p.J 0 a) k i₀ j₀) :
    counts P.p P.root*CapApproach101.sample P (childTest (pin R k i₀ j₀) k i h) =
      mass (tileAtoms P.p a) (applyAt P.p a (cut i h)) := by
  have he : tileAtoms P.p a =
      CapBinary101.choose (tileAtoms P.p P.root) (fun e => Half (tile P.p.J 0 a) (P.v.pt e)) :=
    (atTag_of_nest P.p.J P.v.all P.v.pt (nest ha).1).symm
  rw [batch_id,he,mass_choose]
  apply mass_congr
  intro e _
  rw [root_value P h i hg e]
  by_cases hv : Half (tile P.p.J 0 a) (P.v.pt e)
  · rw [mask_true hv]
  rw [mask_false hv,outside P.p a hh i e hv]

end
end CapReframe101

#print axioms CapReframe101.event_equal
#print axioms CapReframe101.test_sum
