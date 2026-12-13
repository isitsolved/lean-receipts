import CapDiscrepancy101

/-!
# Interior cutoffs for the four first children

Each cutoff is a product of two capped, smaller tents. It is supported
strictly inside the chosen quarter, equals one beyond a two-cell collar,
and has the same area for every child by the quarter law alone.
-/
namespace CapCut101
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

open CapBoxArea101
variable {h x y z u w : R} {i j : Digit}
def cap (h t : R) := if t≤h then t/h else 1

def ramp (b : Bool) (h x : R) :=
  cap h (tent (edge R b+1/4) (1/4-h) x)

def cut (i : Digit) (h x y : R) := ramp i.1 h x*ramp i.2 h y

structure Fits (h : R) : Prop where
  pos : 0<h
  small : 8*h≤1

theorem cap_mul (hh : 0<h) (t : R) : h*cap h t=if t≤h then t else h := by
  have he := Field.div_mul_cancel (x:=t) (by grind : h≠0)
  unfold cap
  split <;> grind

theorem cap_lip (hh : 0<h) (hx : Box B (x-y)) :
    Box (h⁻¹*B) (cap h x-cap h y) := by
  have he : h*(h⁻¹*B)=B := by have := Field.mul_inv_cancel (by grind : h≠0);grind
  have hx' := cap_mul hh x
  have hy' := cap_mul hh y
  unfold Box at *
  constructor <;> apply le_mul_cancel hh <;> grind

theorem cap_bounds (hh : 0<h) (hx : 0≤x) :
    0≤cap h x ∧ cap h x≤1 := by
  have he := cap_mul hh x
  constructor <;> apply le_mul_cancel hh <;> grind

theorem ramp_bounds (hh : Fits h) (b : Bool) (x : R) :
    0≤ramp b h x ∧ ramp b h x≤1 := by
  have := hh.pos
  have := hh.small
  have := CapContract101.quarter_width (1:R)
  exact cap_bounds hh.pos (tent_bounds (by grind : 0≤1/4-h) _ _).1

theorem cut_bounds (hh : Fits h) (i : Digit) (x y : R) :
    0≤cut i h x y ∧ cut i h x y≤1 := by
  obtain ⟨h₁,h₂⟩ := ramp_bounds hh i.1 x
  obtain ⟨h₃,h₄⟩ := ramp_bounds hh i.2 y
  exact ⟨OrderedRing.mul_nonneg h₁ h₃,by unfold cut;have := mul_le h₁ h₃ h₂ h₄;grind⟩

theorem ramp_lip (hh : Fits h) (b : Bool) (ht : Box B (x-y)) :
    Box (h⁻¹*B) (ramp b h x-ramp b h y) := cap_lip hh.pos (tent_lip _ _ ht)

theorem cut_lip (hh : Fits h) (i : Digit) : Lip (2*h⁻¹) (cut i h) := by
  have hp := hh.pos
  have he := Field.mul_inv_cancel (by grind : h≠0)
  refine ⟨le_mul_cancel hp (by grind),?_⟩
  intro x y u v b hx hy
  have ht (j : Bool) (p : R) : Box 1 (ramp j h p) := by
    have := ramp_bounds hh j p
    unfold Box
    grind
  have h₁ := box_mul (ramp_lip hh i.1 hx) (ht i.2 y)
  have h₂ := box_mul (ht i.1 u) (ramp_lip hh i.2 hy)
  unfold cut
  unfold Box at *
  grind

theorem ramp_mem (hh : Fits h) {b : Bool} (h₁ : ramp b h x≠0) :
    edge R b+h≤x ∧ x+h≤edge R b+1/2 := by
  have hs : tent (edge R b+1/4) (1/4-h) x≠0 := by
    intro he
    have hp := hh.pos
    unfold ramp cap at h₁
    rw [he] at h₁
    rw [if_pos (by grind : 0≤h),Field.div_eq_mul_inv] at h₁
    grind
  have := tent_mem hs
  have := halve (1:R)
  have := CapContract101.quarter_width (1:R)
  unfold Box at *
  grind

theorem ramp_inside (hh : Fits h) {b : Bool}
    (hx : edge R b+2*h≤x) (hx' : x+2*h≤edge R b+1/2) :
    ramp b h x=1 := by
  have hp := hh.pos
  have hs := hh.small
  have := halve (1:R)
  have := CapContract101.quarter_width (1:R)
  have ht : h≤tent (edge R b+1/4) (1/4-h) x := by
    apply tent_high
    · unfold Box;grind
    · grind
    · unfold Box;grind
  unfold ramp
  have := cap_mul hp (tent (edge R b+1/4) (1/4-h) x)
  have := Field.mul_inv_cancel (by grind : h≠0)
  grind

theorem cut_interior (hh : Fits h) (i : Digit) :
    CapInteriorArea101.Interior h (cut i h) := by
  intro x y hx
  unfold cut at hx
  obtain ⟨h₁,h₂⟩ := ramp_mem (x:=x) (b:=i.1) hh (by grind)
  obtain ⟨h₃,h₄⟩ := ramp_mem (x:=y) (b:=i.2) hh (by grind)
  have := halve (1:R)
  have := hh.pos
  have he (b : Bool) : 0≤edge R b ∧ edge R b+1/2≤1 := by
    unfold edge
    split <;> grind
  have := he i.1
  have := he i.2
  unfold Inside
  grind

def District (i : Digit) (x y : R) :=
  edge R i.1≤x ∧ x≤edge R i.1+1/2 ∧ edge R i.2≤y ∧ y≤edge R i.2+1/2

theorem chosen_bit (hh : Fits h) {a b : Bool}
    (h₁ : edge R a≤x) (h₂ : x≤edge R a+1/2) (hz : ramp b h x≠0) : b=a := by
  have := hh.pos
  have := ramp_mem hh hz
  cases a <;> cases b <;> simp only [edge,Bool.false_eq_true,if_true,if_false] at * <;> grind

theorem selected (hh : Fits h) (hc : District j x y) (hf : cut i h x y≠0) : i=j := by
  unfold District at hc
  unfold cut at hf
  exact Prod.ext (chosen_bit hh hc.1 hc.2.1 (by grind)) (chosen_bit hh hc.2.2.1 hc.2.2.2 (by grind))

theorem district (i : Digit) (hu : CapApproach101.unit x y) :
    District i (edge R i.1+x/2) (edge R i.2+y/2) := by
  have := halve x
  have := halve y
  have := halve (1:R)
  unfold CapApproach101.unit at hu
  unfold District
  grind

theorem shift (a b : Bool) (h x : R) :
    ramp a h (edge R a+x/2)=ramp b h (edge R b+x/2) := by
  unfold ramp
  congr 1
  unfold tent
  grind

theorem equal_quarter (i j : Digit) (h : R) :
    CapBoxArea101.quarter i (cut i h) = CapBoxArea101.quarter j (cut j h) := by
  funext x y
  unfold CapBoxArea101.quarter cut
  rw [shift i.1 j.1,shift i.2 j.2]

theorem split_cut (hm : Law μ) (hh : Fits h) (i : Digit) :
    4*μ (cut i h)=μ (CapBoxArea101.quarter i (cut i h)) := by
  have hl := cut_lip hh i
  have hz (j : Digit) (hne : i≠j) : μ (CapBoxArea101.quarter j (cut i h))=0 := by
    rw [←hm.constant 0]
    apply hm.same (lip_quarter j hl) (lip_const 0)
    intro x y hu
    apply Classical.byContradiction
    intro hn
    exact hne (selected hh (district j hu) hn)
  have hs := hm.split hl
  simp only [digits,mass_cons,mass_nil] at hs
  rcases i with ⟨a,b⟩
  cases a <;> cases b
  · rw [hz (false,true) (by decide),hz (true,false) (by decide),hz (true,true) (by decide)] at hs
    grind
  · rw [hz (false,false) (by decide),hz (true,false) (by decide),hz (true,true) (by decide)] at hs
    grind
  · rw [hz (false,false) (by decide),hz (false,true) (by decide),hz (true,true) (by decide)] at hs
    grind
  · rw [hz (false,false) (by decide),hz (false,true) (by decide),hz (true,false) (by decide)] at hs
    grind

theorem equal_area (hm : Law μ) (hh : Fits h) (i j : Digit) :
    μ (cut i h)=μ (cut j h) := by
  have h₁ := split_cut hm hh i
  rw [equal_quarter i j] at h₁
  have := split_cut hm hh j
  grind

theorem interior_equal (hm : Law μ) (hh : Fits h) (i j : Digit)
    {c : R} (hl : CapInteriorArea101.Area Z μ c) :
    Z (cut i h)=Z (cut j h) := by
  rw [hl hh.pos (cut_lip hh i) (cut_interior hh i),
      hl hh.pos (cut_lip hh j) (cut_interior hh j),equal_area hm hh i j]

def Border (i : Digit) (h x y : R) := Box (2*h) (x-edge R i.1) ∨
  Box (2*h) (x-(edge R i.1+1/2)) ∨ Box (2*h) (y-edge R i.2) ∨
  Box (2*h) (y-(edge R i.2+1/2))

theorem away (hh : Fits h) (hd : District j x y) (hb : ¬Border i h x y) :
    cut i h x y=mask (i=j) 1 := by
  by_cases he : i=j
  · subst j
    rw [mask_true rfl]
    unfold cut
    unfold Border Box at hb
    unfold District at hd
    have := hh.pos
    rw [ramp_inside hh (by grind) (by grind),ramp_inside hh (by grind) (by grind)]
    grind
  · rw [mask_false he]
    exact Classical.byContradiction (fun hn => he (selected hh hd hn))

end
end CapCut101

#print axioms CapCut101.interior_equal
#print axioms CapCut101.away
