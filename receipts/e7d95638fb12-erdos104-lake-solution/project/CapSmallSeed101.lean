import CapDyad101
/-!
# Positive location-energy startup for generic descendants

The cost of a small parent forces every child to be occupied on the parent
scale. Two fixed positive tests in that parent have a uniform response,
without assuming a convergence rate for positive limiting laws.
-/
namespace CapSmallSeed101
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


open CapBoxArea101 CapCover101 CapDiscrepancy101
variable {C E b₀ : R} {f g : Fn R} {k n : Nat}


open CapStrip101 CapCellMean101
set_option maxHeartbeats 950000
variable {P : Batch V I R η A D m m₀} {κ β w B : R} {a u : Tag}

theorem term {l : List Tag} {F : Tag → R} (hn : ∀ a, 0≤F a) (hu : u∈l) :
    F u ≤ mass l F := by
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp hu
  rw [mass_append,mass_cons]
  have := mass_nonneg s (fun a _ => hn a)
  have := mass_nonneg t (fun a _ => hn a)
  grind

theorem eighth {x y z : R} (hx : 0<x) (hy : stepCost x y ≤ z)
    (hl : z ≤ κ*x) (hk : 128*κ≤1) : x≤8*y := by
  apply Classical.byContradiction
  intro h
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hk (by grind : 0≤x)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right
    (by grind : 128*stepCost x y ≤ x) (by grind : 0≤x)
  have h₃ := (CapBarrier101.step_pos hx y).2
  have h₄ := mul_le (by grind : 0≤x) (by grind : 0≤x)
    (by grind : x≤2*(x-4*y)) (by grind : x≤2*(x-4*y))
  have := OrderedRing.mul_pos hx hx
  grind

theorem child (P : Batch V I R η A D m m₀) (hl : P.L P.root≤κ*counts P.p P.root)
    (hk : 128*κ≤1) (hc : u∈children P.root) :
    counts P.p P.root≤8*counts P.p u ∧ 3*P.L u≤4*P.L P.root := by
  have h₁ : stepCost (counts P.p P.root) (counts P.p u) ≤ swing (counts P.p) P.root :=
    term (F:=fun b => stepCost (counts P.p P.root) (counts P.p b))
      (fun b => (CapBarrier101.step_pos P.populated _).1) hc
  have h₂ := CapCoerce101.swing_le P.future P.root
  have h₃ : P.L u ≤ follow P.L P.root := term (fun b => (P.future.posBound b).1) hc
  have h₄ := (swing_bounds P.future.conserved P.root).1
  have h₅ := P.future.posRec P.root
  exact ⟨eighth P.populated (by grind) hl hk,by grind⟩

theorem response_error (ha : Accumulates R) (hm : Law μ)
    (hf : Lip C f) (hc : C≤B) (hb : ∀ x y, Box B (f x y))
    (hl : P.L P.root≤κ*counts P.p P.root) (hk : 6*κ≤1) :
    let e := CapApproach101.sample P f-μ f
    e*e≤36*B*B*κ := by
  let H := counts P.p P.root
  have hp := P.populated
  have hu : cnt R 1=1 := by rw [cnt_succ,cnt_zero];grind
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hk (by grind : 0≤counts P.p P.root)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right (by grind : 6*P.L P.root ≤ counts P.p P.root)
    (by grind : 0≤counts P.p P.root)
  have h₃ := CapStrip101.thin (root:=P.root) (k:=0) (t:=H) (B:=B)
    ha P.future (by unfold H;grind)
    (by rw [Nat.pow_zero,hu];unfold H;grind)
    (by rw [Nat.pow_zero,hu];unfold H;grind)
    (fun _ => True)
    (fun a h _ => tested hm P.p h hf (by change C*1≤B;grind) (fun _ _ => hb _ _))
    (fun _ _ hn => False.elim (hn trivial))
  have h₄ : (CapBinary101.choose (rows 0 P.root) (fun _=>True)).length≤1 :=
    (sub_choose _ _).length_le
  have h₅ := cnt_mono (R:=R) h₄
  have h₆ := OrderedRing.mul_nonneg (by have := sq_nonneg B;grind : 0≤36*B*B*1)
    (OrderedRing.mul_nonneg (by grind : 0≤counts P.p P.root) (P.future.posBound P.root).1)
  have h₇ := OrderedRing.mul_le_mul_of_nonneg_right h₅ h₆
  have h₈ := OrderedRing.mul_le_mul_of_nonneg_left hl
    (OrderedRing.mul_nonneg (sq_nonneg B) (by grind : 0≤counts P.p P.root))
  rw [←batch_id,avg_sum hm P.p P.root 0 hf,Nat.pow_zero,hu] at h₃
  unfold H at h₃
  rw [hu] at h₇
  apply le_mul_cancel (OrderedRing.mul_pos hp hp)
  grind

theorem positive_tent (ha : Accumulates R) (hm : Law μ)
    (hw : 0<w) (hw' : 4*w≤1) (hβ : 0<β) (hmass : 2*β≤μ (xy c.1 (2*w) c.2 (2*w)))
    (hl : P.L P.root≤κ*counts P.p P.root) (hk : 6*κ≤1) (hk' : 36*κ ≤ β*β) :
    β ≤ CapApproach101.sample P (xy c.1 (2*w) c.2 (2*w)) := by
  have hp : 0≤2*w := by grind
  have hs := response_error ha hm (lip_xy hp hp c.1 c.2) (by grind : 2*w+2*w≤1) (by
    intro x y
    unfold xy
    have h₁ := tent_bounds hp c.1 x
    have h₂ := tent_bounds hp c.2 y
    have := mul_le h₁.1 h₂.1 (by grind : tent c.1 (2*w) x≤1) (by grind : tent c.2 (2*w) y≤1)
    have := OrderedRing.mul_nonneg h₁.1 h₂.1
    unfold Box
    grind) hl hk
  let e := CapApproach101.sample P (xy c.1 (2*w) c.2 (2*w))-μ (xy c.1 (2*w) c.2 (2*w))
  have hb : Box β e := box_of_sq (by grind) (by unfold e;grind)
  unfold Box e at hb
  grind

theorem window (hρ : 0<ρ) :
    ∃ w:R,∃ c d:R×R, 0<w ∧ 4*w≤1 ∧ Inside (1/16) c ∧ Inside (1/16) d ∧
      ∀ x y, CapScalar101.Near (2*w) c x → CapScalar101.Near (2*w) d y →
        Inside (1/16) x ∧ x≠y ∧ CapScalar101.Near ρ x y := by
  obtain ⟨u,hu,hu₁,hu₂⟩ := CapPropagation101.common hρ (by grind : (0:R)<1)
  have hd := Field.div_mul_cancel (x:=u) (by grind : (32:R)≠0)
  have hm := Field.div_mul_cancel (x:=(1:R)) (by grind : (16:R)≠0)
  have hh := halve (1:R)
  let w := u/32
  have h : 0<w := by unfold w;grind
  have h₁ : 32*w≤1 := by unfold w;grind
  have h₂ : 32*w≤ρ := by unfold w;grind
  refine ⟨w,(1/2,1/2),(1/2+8*w,1/2),h,by grind,?_,?_,?_⟩
  · unfold Inside;dsimp only;grind
  · unfold Inside;dsimp only;grind
  intro x y hx hy
  unfold CapScalar101.Near Box at *
  unfold Inside
  dsimp only at *
  grind

theorem seeds_zero (ha : Accumulates R) (hm : Law μ) (hρ : 0<ρ) :
    ∃ w β κ : R, ∃ c d : R×R, 0<w ∧ 0<β ∧ 0<κ ∧ 128*κ≤1 ∧
      (∀ x y, CapScalar101.Near (2*w) c x → CapScalar101.Near (2*w) d y →
        Inside (1/16) x ∧ x≠y ∧ CapScalar101.Near ρ x y) ∧
      ∀ P : Batch V I R η A D m m₀, P.L P.root≤κ*counts P.p P.root →
        β ≤ CapApproach101.sample P (xy c.1 (2*w) c.2 (2*w)) ∧
        β ≤ CapApproach101.sample P (xy d.1 (2*w) d.2 (2*w)) := by
  obtain ⟨w,c,d,hw,hw',hc,hd,hxy⟩ := window hρ
  have h₀ : 0<2*w := by grind
  have hf : CapPropagation101.Full μ := CapFollows101.full ha hm
  obtain ⟨t,ht,h₁,h₂⟩ := CapPropagation101.common (hf hc _ h₀) (hf hd _ h₀)
  have he := halve t
  let β := t/2
  have hβ : 0<β := by unfold β;grind
  obtain ⟨u,hu,hu₁,hu₂⟩ := CapPropagation101.common
    (OrderedRing.mul_pos hβ hβ) (show (0:R)<1 by grind)
  obtain ⟨κ,hκ,hκ'⟩ := small_pos _ hu 128
  refine ⟨w,β,κ,c,d,hw,hβ,hκ,by grind,hxy,?_⟩
  intro P hl
  exact ⟨positive_tent (c:=c) ha hm hw hw' hβ (by unfold β;grind) hl (by grind) (by grind),
    positive_tent (c:=d) ha hm hw hw' hβ (by unfold β;grind) hl (by grind) (by grind)⟩

theorem seeds (ha : Accumulates R) (hm : Law μ) (hρ : 0<ρ) :
    ∃ w β κ : R, ∃ c d : R×R, 0<w ∧ 0<β ∧ 0<κ ∧
      (∀ x y, CapScalar101.Near (2*w) c x → CapScalar101.Near (2*w) d y →
        Inside (1/16) x ∧ x≠y ∧ CapScalar101.Near ρ x y) ∧
      ∀ P : Batch V I R η A D m m₀, 0<P.L P.root → P.L P.root≤κ*counts P.p P.root →
        β ≤ CapApproach101.sample P (xy c.1 (2*w) c.2 (2*w)) ∧
        β ≤ CapApproach101.sample P (xy d.1 (2*w) d.2 (2*w)) := by
  obtain ⟨w,β,κ,c,d,hw,hβ,hκ,_,hxy,hp⟩ :=
    seeds_zero (V:=V) (I:=I) (η:=η) (A:=A) (D:=D) (m:=m) (m₀:=m₀) ha hm hρ
  exact ⟨w,β,κ,c,d,hw,hβ,hκ,hxy,fun P _ => hp P⟩

end CapSmallSeed101
