import CapActive101

/-!
# Regularizing the actual common-role probes on scaled coordinates

For each fixed Lipschitz tent probe, scale the coordinate first and smooth
in the scaled coordinate. The resulting empirical error budget is uniform
in all scales with an a priori two-sided bound. These scales can thus be
chosen only after the limiting slopes are known.
-/
namespace CapRegular101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101
  CapRoot101 CapRound101 CapUI101 CapTest101 CapProduct101 CapSlice101
  CapSlide101 CapScalar101 CapBump101 CapWindow101 CapJet101 CapAverage101
  CapActive101

variable {V I R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
  {a k L x y r b s h M N ε η δ A : R} {u : Probe R} {f : R → R}

structure Gain (L a k : R) : Prop where
  big : 1 ≤ L
  pos : 0 < k
  abs : k=a ∨ k= -a
  low : 1 ≤ L*k
  upper : k ≤ L

theorem Gain.bound (g : Gain L a k) : Box L a := by
  obtain ⟨_,_,h,_,_⟩ := g
  unfold Box
  grind

theorem Gain.reverse (g : Gain L a k) (hx : Box b (a*x)) : Box (L*b) x := by
  have h₀ := g.big
  have h₁ := g.low
  have h₂ := g.abs
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left hx.1 (by grind : 0 ≤ L)
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_left hx.2 (by grind : 0 ≤ L)
  by_cases h : 0 ≤ x
  · have h₅ := OrderedRing.mul_le_mul_of_nonneg_right h₁ h
    rcases h₂ with he|he <;> rw [he] at h₅ <;> unfold Box <;> grind
  · have h₅ := OrderedRing.mul_le_mul_of_nonneg_right h₁ (by grind : 0 ≤ -x)
    rcases h₂ with he|he <;> rw [he] at h₅ <;> unfold Box <;> grind

theorem inflate (hh : Shape f M) (hm : M ≤ N) : Shape f N := by
  constructor
  · intro x
    have := hh.size x
    unfold Box at *
    grind
  · intro x y b hb
    have h₁ := hh.diff x y b hb
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_right hm (by unfold Box at hb; grind : 0 ≤ b)
    unfold Box at *
    grind
  · intro x u v b d hb hd
    have h₁ := hh.mixed x u v b d hb hd
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_right hm (by unfold Box at hb; grind : 0 ≤ b)
    have h₃ := OrderedRing.mul_le_mul_of_nonneg_right h₂ (by unfold Box at hd; grind : 0 ≤ d)
    unfold Box at *
    grind

theorem linear (hh : Shape f M) {B : R} (hB : Box N B)
    (hl : 1 ≤ L) (ha : Box L a) :
    Shape (fun x => B*f (a*x)) (N*M*L*L) := by
  have hm : 0 ≤ M := by have hh' := hh.size 0; unfold Box at hh'; grind
  have hn : 0 ≤ N := by unfold Box at hB; grind
  have h₁ := OrderedRing.mul_nonneg hn hm
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hl h₁
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left hl (by grind : 0 ≤ N*M*L)
  constructor
  · intro x
    have := box_mul hB (hh.size (a*x))
    unfold Box at *
    grind
  · intro x y b hb
    have hx : Box (L*b) (a*x-a*y) := by
      have := box_mul ha hb
      unfold Box at *
      grind
    have h₄ := box_mul hB (hh.diff (a*x) (a*y) (L*b) hx)
    have h₅ := OrderedRing.mul_le_mul_of_nonneg_right h₃ (by unfold Box at hb; grind : 0 ≤ b)
    unfold Box at *
    grind
  · intro x u v b d hb hd
    have h₄ := box_mul hB (hh.mixed (a*x) (a*u) (a*v) (L*b) (L*d)
      (box_mul ha hb) (box_mul ha hd))
    rw [show a*(x+u)=a*x+a*u by grind,show a*(x+v)=a*x+a*v by grind,
      show a*(x+u+v)=a*x+a*u+a*v by grind]
    unfold Box at *
    grind

def weight (r : R) := (8*r)*(8*r)

noncomputable def approx (r a k ε : R) : Probe R → R → R
  | none => CapWindow101.anchor r
  | some p => fun x => weight r*k*bump ε p.1 p.2 (a*x)

noncomputable def target (r a k : R) : Probe R → R → R
  | none => CapWindow101.anchor r
  | some p => fun x => weight r*k*tent p.1 p.2 (a*x)

def allowance (r L b ε : R) :=
  (8*r+2*r+8+6/r)+(weight r*L)*(5*b+2*ε+8+6/ε)*L*L

def Safe (r L b η δ : R) := 0 < r ∧ 0 < b ∧ 9*r ≤ η*δ ∧ L*(8*b) ≤ η*δ

def SmoothAt (ε : R) : Probe R → Prop
  | none => True
  | some p => 4*ε ≤ p.2

theorem coefficient (g : Gain L a k) (r : R) : Box (weight r*L) (weight r*k) := by
  have hm : 0 ≤ weight r := sq_nonneg _
  have h₁ := OrderedRing.mul_nonneg hm (by have := g.pos; grind : 0 ≤ k)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left g.upper hm
  unfold Box
  grind

theorem anchor_allow (hr : 0 < r) (hl : 1 ≤ L) (hb : 0 < b) (he : 0 < ε) :
    8*r+2*r+8+6/r ≤ allowance r L b ε ∧
    (weight r*L)*(5*b+2*ε+8+6/ε)*L*L ≤ allowance r L b ε := by
  have hm : 0 ≤ weight r := sq_nonneg _
  have hL : 0 ≤ L := by grind
  have hx : 0 ≤ 6/ε := by
    apply le_mul_cancel he
    have := Field.div_mul_cancel (x := 6) (by grind : ε≠0)
    grind
  have hy : 0 ≤ 6/r := by
    apply le_mul_cancel hr
    have := Field.div_mul_cancel (x := 6) (by grind : r≠0)
    grind
  have h₁ := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hm hL)
    (by grind : 0 ≤ 5*b+2*ε+8+6/ε)
  have h₂ := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg h₁ hL) hL
  unfold allowance
  grind

theorem allowed (g : Gain L a k) (hs : Safe r L b η δ)
    (he : 0 < ε) (he' : ε ≤ b) (hu : fits b u) (hu' : SmoothAt ε u) :
    Shape (approx r a k ε u) (allowance r L b ε) ∧
      ∀ x, approx r a k ε u x≠0 → Box (η*δ) x := by
  obtain ⟨hr,hb,hr',hb'⟩ := hs
  obtain ⟨h₁,h₂⟩ := anchor_allow hr g.big hb he
  cases u with
  | none =>
    refine ⟨inflate (anchor_shape hr) h₁,?_⟩
    intro x hx
    have := anchor_support hr hx
    unfold Box at *
    grind
  | some p =>
    obtain ⟨h₃,h₄,h₅⟩ := hu
    have h₆ := shape_upto he hu' h₅ p.1
    refine ⟨inflate (linear h₆ (coefficient g r) g.big g.bound) h₂,?_⟩
    intro x hx
    have hx' : bump ε p.1 p.2 (a*x)≠0 := by
      intro hz
      simp only [approx,hz] at hx
      grind
    have hp := bump_support he (by grind : 0 ≤ p.2) hx'
    have h₇ : Box (8*b) (a*x) := by unfold Box at *; grind
    have := g.reverse h₇
    unfold Box at *
    grind

theorem eventually_smooth {εs : Nat → R} (he : Tends εs 0) (hu : fits b u) :
    ∃ K, ∀ n, K ≤ n → SmoothAt (εs n) u := by
  cases u with
  | none => exact ⟨0, fun _ _ => True.intro⟩
  | some p =>
    obtain ⟨_,hp,_⟩ := hu
    have := halve p.2
    have := halve (p.2/2)
    obtain ⟨K,hK⟩ := he (p.2/2/2) (by grind)
    refine ⟨K,?_⟩
    intro n hn
    have := hK n hn
    change 4*εs n ≤ p.2
    unfold Box at *
    grind

variable {D m m₀ : Nat} {i j : Role} {ρ τ : R}

theorem compatible (S : Nat → Batch V I R η A D m m₀) {w N ε e : Nat → R}
    {picks : Nat → Role → R} {a k : Role → R} (hb : Before i j)
    (hc : ∀ n, Chosen (S n) (w n) (N n) r ρ τ (picks n))
    (hg : ∀ n, budget (allowance r L b (ε n)) (counts (S n).p (S n).root) ((S n).G (S n).root)
      (w n) (N n) r ρ τ (S n).scale (e n))
    (he : ∀ n, 0 < e n) (he' : Tends e 0)
    (hf : ∀ n, 0 < ε n) (hf' : Tends ε 0)
    (ha : ∀ i, Gain L (a i) (k i))
    (hs : ∀ n, Safe r L b η (S n).depth)
    (ht : ∀ n i, (S n).test i=approx r (a i) (k i) (ε n)) :
    OftenAccurate S i j b := by
  refine often S hb hc hg he he' ?_
  intro u z hz
  obtain ⟨P,hP⟩ := eventually_smooth hf' hz
  obtain ⟨Q,hQ⟩ := hf' b (hs 0).2.1
  refine ⟨P+Q,?_⟩
  intro n hn
  have := hQ n (by omega)
  unfold Batch.Allowed
  rw [ht]
  exact allowed (ha u) (hs n) (hf n) (by unfold Box at *; grind) hz (hP n (by omega))

/-- Unlike the Shape budget, the following common bounds stay fixed
as the smoothing parameter tends to zero. -/
structure Bound (U : R) (f : R → R) : Prop where
  size : ∀ x, Box U (f x)
  diff : ∀ x y d, Box d (x-y) → Box (U*d) (f x-f y)

def envelope (r L b : R) := (10*r+8)+weight r*L*(7*b+8*L)

theorem envelope_bounds (hr : 0 < r) (hl : 1 ≤ L) (hb : 0 < b) :
    10*r ≤ envelope r L b ∧ 8 ≤ envelope r L b ∧
    weight r*L*(7*b) ≤ envelope r L b ∧ weight r*L*(8*L) ≤ envelope r L b := by
  have hm : 0 ≤ weight r := sq_nonneg _
  have hL : 0 ≤ L := by grind
  have h₁ := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hm hL) (by grind : 0 ≤ 7*b)
  have h₂ := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hm hL) (by grind : 0 ≤ 8*L)
  unfold envelope
  grind

theorem Bound.anchor (hr : 0 < r) (hl : 1 ≤ L) (hb : 0 < b) :
    Bound (envelope r L b) (CapWindow101.anchor r) := by
  obtain ⟨h₁,h₂,_⟩ := envelope_bounds hr hl hb
  constructor
  · intro x
    have := anchor_nonneg hr x
    have := anchor_size hr x
    unfold Box
    grind
  · intro x y d hd
    have := bump_diff hr hd 0 (8*r)
    have := OrderedRing.mul_le_mul_of_nonneg_right h₂ (by unfold Box at hd; grind : 0 ≤ d)
    unfold CapWindow101.anchor Box at *
    grind

theorem scaled_bound (hr : 0 < r) (g : Gain L a k) (hb : 0 < b)
    (hf : ∀ x, Box (7*b) (f x)) (hf' : ∀ x y d, Box d (x-y) → Box (8*d) (f x-f y)) :
    Bound (envelope r L b) (fun x => weight r*k*f (a*x)) := by
  obtain ⟨_,_,h₁,h₂⟩ := envelope_bounds hr g.big hb
  constructor
  · intro x
    have := box_mul (coefficient g r) (hf (a*x))
    unfold Box at *
    grind
  · intro x y d hd
    have hh : Box (L*d) (a*x-a*y) := by
      have := box_mul g.bound hd
      unfold Box at *
      grind
    have := box_mul (coefficient g r) (hf' (a*x) (a*y) _ hh)
    have := OrderedRing.mul_le_mul_of_nonneg_right h₂ (by unfold Box at hd; grind : 0 ≤ d)
    unfold Box at *
    grind

theorem finite_bound (hr : 0 < r) (g : Gain L a k) (hb : 0 < b)
    (he : 0 < ε) (he' : ε ≤ b) (hu : fits b u) :
    Bound (envelope r L b) (approx r a k ε u) := by
  cases u with
  | none => exact Bound.anchor hr g.big hb
  | some p =>
    obtain ⟨_,hp,hp'⟩ := hu
    refine scaled_bound (f := bump ε p.1 p.2) hr g hb ?_
      (fun _ _ _ hd => bump_diff he hd _ _)
    intro x
    have := bump_approx he (by grind : 0 ≤ p.2) p.1 x
    have := tent_bounds (by grind : 0 ≤ p.2) p.1 x
    unfold Box at *
    grind

theorem target_bound (hr : 0 < r) (g : Gain L a k) (hb : 0 < b) (hu : fits b u) :
    Bound (envelope r L b) (target r a k u) := by
  cases u with
  | none => exact Bound.anchor hr g.big hb
  | some p =>
    obtain ⟨_,hp,hp'⟩ := hu
    refine scaled_bound (f := tent p.1 p.2) hr g hb ?_ ?_
    · intro x
      have := tent_bounds (by grind : 0 ≤ p.2) p.1 x
      unfold Box at *
      grind
    · intro x y d hd
      have := tent_lip p.1 p.2 hd
      unfold Box at *
      grind

theorem closeness (g : Gain L a k) (he : 0 < ε) (hu : fits b u) (r x : R) :
    Box (weight r*L*(2*ε)) (approx r a k ε u x-target r a k u x) := by
  cases u with
  | none =>
    have hh : 0 ≤ weight r*L := by have := coefficient g r; unfold Box at *; grind
    have := OrderedRing.mul_nonneg hh (by grind : 0 ≤ 2*ε)
    simp only [approx,target]
    unfold Box
    grind
  | some p =>
    obtain ⟨_,hp,_⟩ := hu
    have := box_mul (coefficient g r) (bump_approx he (by grind : 0 ≤ p.2) p.1 (a*x))
    simp only [approx,target]
    unfold Box at *
    grind


end CapRegular101

#print axioms CapRegular101.linear
#print axioms CapRegular101.allowed
#print axioms CapRegular101.compatible
#print axioms CapRegular101.finite_bound
#print axioms CapRegular101.target_bound
#print axioms CapRegular101.closeness
