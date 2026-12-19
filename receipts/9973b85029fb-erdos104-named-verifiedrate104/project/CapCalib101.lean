import CapScaled101
import CapPeriodic101

/-!
# Calibrating the real position law at every moving slope

The four equal quarters, positive linearity and actual band separation
suffice. No convergence rate of the angular centers, and no inverse
determinant formula for the area of a parallelogram, are needed.
-/
namespace CapCalib101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101
  CapRoot101 CapRound101 CapUI101 CapTest101 CapProduct101 CapSlice101
  CapSlide101 CapScalar101 CapBump101 CapWindow101 CapJet101 CapAverage101
  CapActive101 CapRegular101 CapHats101 CapPhysical101 CapApproach101
  CapQuadratic101 CapScaled101 CapPeriodic101

variable {V I R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
  {a k L r b s h M N ε η δ A t d U : R} {u v : Probe R} {f g : R → R}
  {D m m₀ : Nat} {i j : Role} {ρ τ : R} {c : R×R} {μ : State R}

structure Room (η δ : R) (c : R×R) (t s : R) : Prop where
  width : 0 < η
  inside : Inside δ c
  left : Box 1 t
  right : Box 1 s
  gap : ¬ Box (4*η) (t-s)

theorem Room.flip (h : Room η δ c t s) : Room η δ c s t := by
  refine ⟨h.width,h.inside,h.right,h.left,?_⟩
  have := h.gap
  unfold Box at *
  grind

theorem Room.admit (h : Room η δ c t s) (hf : Rim (η*δ) f) (hg : Rim (η*δ) g) :
    Interior (profile c t s f g) := by
  intro x y hz
  unfold profile at hz
  have h₁ := hf (CapApproach101.offset c t x y) (by intro hn; rw [hn] at hz; grind)
  have h₂ := hg (CapApproach101.offset c s x y) (by intro hn; rw [hn] at hz; grind)
  have h₃ := box_mul h.left h₂
  have h₄ := box_mul h.right h₁
  have hm := close (w := x-c.1) h.width h.inside.1 h.gap (by
    unfold CapApproach101.offset Box proj at h₁ h₂
    unfold Box
    grind)
  have hb := close (w := y-c.2) h.width h.inside.1 h.gap (by
    unfold CapApproach101.offset Box proj at h₃ h₄
    unfold Box
    grind)
  have := h.inside
  unfold Inside at *
  grind

theorem enlarge (h : Bound M f) (hm : M ≤ N) : Bound N f := by
  constructor
  · intro x
    have := h.size x
    unfold Box at *
    grind
  · intro x y d hxy
    have := h.diff x y d hxy
    have := OrderedRing.mul_le_mul_of_nonneg_right hm (by unfold Box at *; grind : 0 ≤ d)
    unfold Box at *
    grind

theorem Room.lip (h : Room η δ c t s) (hf : Good f) (hg : Good g) :
    ∃ C, Lip C (profile c t s f g) := by
  obtain ⟨M,hM⟩ := hf
  obtain ⟨N,hN⟩ := hg
  have := hM.size 0
  have := hN.size 0
  refine ⟨_,profile_lip c h.left h.right (enlarge hM (N := M+N) ?_) (enlarge hN ?_)⟩
  all_goals unfold Box at *; grind

theorem Room.func (ha : Accumulates R) (hm : CapBoxArea101.Law μ)
    (h : Room η δ c t s) (hg : Bound M g) (hr : Rim (η*δ) g) :
    Func (η*δ) M (fun f => μ (profile c t s f g)) := by
  have hg' : Good g := ⟨M,hg⟩
  refine ⟨by have := hg.size 0; unfold Box at *; grind,?_,?_,?_,?_⟩
  · intro f q hf hq
    obtain ⟨_,h₁⟩ := h.lip hf hg'
    obtain ⟨_,h₂⟩ := h.lip hq hg'
    rw [← hm.alg.add h₁ h₂]
    congr 1
    funext x y
    unfold profile
    grind
  · intro f hf z
    obtain ⟨_,h₁⟩ := h.lip hf hg'
    rw [← hm.alg.scale h₁]
    congr 1
    funext x y
    unfold profile
    grind
  · intro f q e hf hq he
    obtain ⟨_,h₁⟩ := h.lip hf hg'
    obtain ⟨_,h₂⟩ := h.lip hq hg'
    apply hm.diff h₁ h₂
    intro x y _
    have := box_mul (hg.size (CapApproach101.offset c s x y)) (he (CapApproach101.offset c t x y))
    unfold profile
    unfold Box at *
    grind
  · intro f q hf hq hf' hq' u hu
    obtain ⟨_,h₁⟩ := h.lip hq hg'
    have hne : t-s≠0 := by have := h.gap; have := h.width; unfold Box at *; grind
    let z := u/(t-s)
    have he : z*(t-s)=u := Field.div_mul_cancel hne
    apply translate ha hm h₁ (h.admit hq' hr) (h.admit hf' hr) z (-(z*s))
    intro x y
    have h₂ : CapApproach101.offset c t (x+z) (y+ -(z*s))=
        CapApproach101.offset c t x y+u := by unfold CapApproach101.offset proj; grind
    have h₃ : CapApproach101.offset c s (x+z) (y+ -(z*s))=
        CapApproach101.offset c s x y := by unfold CapApproach101.offset proj; grind
    unfold profile
    rw [h₂,h₃,hu]

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem exchange (c : R×R) (t s : R) (f g : R → R) :
    profile c t s f g=profile c s t g f := by
  funext x y
  unfold profile
  grind

theorem finite (ha : Accumulates R) (hm : CapBoxArea101.Law μ)
    (h : Room η δ c t s) (hs : Safe r L b η δ)
    {d l : R} (hg : Gain L a k) (hg' : Gain L d l)
    (he : 0 < ε) (he' : ε ≤ b) (hu : fits b u) (hv : fits b v) :
    μ (profile c t s (CapRegular101.approx r a k ε u) (CapRegular101.approx r d l ε v))=
    μ (profile c t s (CapWindow101.anchor r) (CapWindow101.anchor r))*(integral u*integral v) := by
  have h₁ := h.func ha hm (finite_bound hs.1 hg' hs.2.1 he he' hv) (probe_rim hs hg' he he' hv)
  have h₂ := h.flip.func ha hm (Bound.anchor hs.1 hg.big hs.2.1)
    (probe_rim hs hg he he' (u := none) True.intro)
  have h₃ := calibrated ha h₁ hs hg he he' hu
  have h₄ := calibrated ha h₂ hs hg' he he' hv
  rw [h₃,exchange c t s (CapWindow101.anchor r) (CapRegular101.approx r d l ε v),h₄,
    exchange c s t]
  grind

theorem limiting (ha : Accumulates R) (hm : CapBoxArea101.Law μ)
    (h : Room η δ c t s) (hs : Safe r L b η δ)
    {d l : R} (hg : Gain L a k) (hg' : Gain L d l)
    (hu : fits b u) (hv : fits b v) :
    μ (profile c t s (target r a k u) (target r d l v))=
    μ (profile c t s (CapWindow101.anchor r) (CapWindow101.anchor r))*(integral u*integral v) := by
  have h₁ := h.func ha hm (target_bound hs.1 hg' hs.2.1 hv) (target_rim hs hg' hv)
  have h₂ := h.flip.func ha hm (Bound.anchor hs.1 hg.big hs.2.1)
    (target_rim hs hg (u := none) True.intro)
  have h₃ := tent_calibrated ha h₁ hs hg hu
  have h₄ := tent_calibrated ha h₂ hs hg' hv
  rw [h₃,exchange c t s (CapWindow101.anchor r) (target r d l v),h₄,
    exchange c s t]
  grind

variable (S : Nat → Batch V I R η A D m m₀)
  {a k t : Role → R} {Z : State R}

noncomputable def adjustment (μ : State R) (r : R) (n : Nat) (z : V×V) :=
  μ (profile (S n).c ((S n).v.X z.1) ((S n).v.X z.2)
    (CapWindow101.anchor r) (CapWindow101.anchor r))

theorem calibration (ha : Accumulates R) (hm : CapBoxArea101.Law μ)
    (h : Tracks S c L r b a k t) (hb : Before i j)
    (hs : ∀ n, Safe r L b η (S n).depth) :
    Calibration S μ i j b (adjustment S μ r) := by
  intro u v hu hv
  obtain ⟨P,hP⟩ := h.tracking b h.localRadius
  refine ⟨P,?_⟩
  intro n hn z hz _
  obtain ⟨ε,he,he',ht,_⟩ := hP n hn
  have h₁ : Family η (S n).v.z (S n).v.X i j z := ((mem_choose _ _).mp hz).2
  have h₂ : Room η (S n).depth (S n).c ((S n).v.X z.1) ((S n).v.X z.2) :=
    ⟨(S n).v.frame.width,(S n).inside,h₁.1.1,h₁.2.1,
      band_sep (S n).v.frame.apart (S n).v.frame.width h₁.1 h₁.2 (distinct hb)⟩
  unfold CapApproach101.actual
  rw [ht,ht]
  exact finite ha hm h₂ (hs n) (h.gains i) (h.gains j) he he' hu hv

theorem signed_limit (ha : Accumulates R) (hm : CapBoxArea101.Law μ)
    (h : Tracks S c L r b a k t) (hb : Before i j)
    (hs : ∀ n, Safe r L b η (S n).depth)
    (hy : Follows (fun n => CapApproach101.sample (S n)) μ)
    (hz : Follows (corrected S μ) Z)
    (hρ : 0 < ρ) (hf : ∀ n, ρ*counts (S n).p (S n).root ≤ localCount (S n).p (S n).root c r)
    (he : OftenAccurate S i j b) :
    LimitPair b (fun n => (S n).scale) (fun n => (S n).correction i j (adjustment S μ r n))
      (responses S i) (responses S j) (form Z (anchorValue μ c r t i j) c r a k t i j) :=
  to_limit_pair S ha hb he (CapApproach101.transfer S h hy hz (calibration S ha hm h hb hs)
    (CapApproach101.positive S h hy hρ hf i j))

theorem plain_limit (ha : Accumulates R)
    (h : Tracks S c L r b a k t) (hb : Before i j)
    (hy : Follows (fun n => CapApproach101.sample (S n)) Z)
    (ht : ∀ n, (S n).scale=1)
    (hρ : 0 < ρ) (hf : ∀ n, ρ*counts (S n).p (S n).root ≤ localCount (S n).p (S n).root c r)
    (he : OftenAccurate S i j b) :
    PositivePair b (responses S i) (responses S j)
      (form Z (anchorValue Z c r t i j) c r a k t i j) :=
  to_positive_pair S ha hb ht he (plain S h hy ht (CapApproach101.positive S h hy hρ hf i j))

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem form_flip (Y Z : State R) (c : R×R) (r : R) (a k t : Role → R) (i j : Role) :
    (fun u v => form Z (anchorValue Y c r t j i) c r a k t j i v u) =
    form Z (anchorValue Y c r t i j) c r a k t i j := by
  funext u v
  unfold form fixed anchorValue
  rw [exchange c (t j) (t i),exchange c (t j) (t i) (CapWindow101.anchor r)]

theorem order {i j : Role} (h : i≠j) : Before i j ∨ Before j i := by
  cases i <;> cases j <;> simp [Before] at *

theorem all_signed (ha : Accumulates R) (hm : CapBoxArea101.Law μ)
    (h : Tracks S c L r b a k t) (hs : ∀ n, Safe r L b η (S n).depth)
    (hy : Follows (fun n => CapApproach101.sample (S n)) μ)
    (hz : Follows (corrected S μ) Z)
    (hρ : 0 < ρ) (hf : ∀ n, ρ*counts (S n).p (S n).root ≤ localCount (S n).p (S n).root c r)
    (he : ∀ i j, Before i j → OftenAccurate S i j b)
    (i j : Role) (hne : i≠j) :
    ∃ B, LimitPair b (fun n => (S n).scale) B
      (responses S i) (responses S j) (form Z (anchorValue μ c r t i j) c r a k t i j) := by
  rcases order hne with hb|hb
  · exact ⟨_,signed_limit S ha hm h hb hs hy hz hρ hf (he i j hb)⟩
  · have hh := limit_flip (signed_limit S ha hm h hb hs hy hz hρ hf (he j i hb))
    rw [form_flip] at hh
    exact ⟨_,hh⟩

theorem all_plain (ha : Accumulates R) (h : Tracks S c L r b a k t)
    (hy : Follows (fun n => CapApproach101.sample (S n)) Z)
    (ht : ∀ n, (S n).scale=1)
    (hρ : 0 < ρ) (hf : ∀ n, ρ*counts (S n).p (S n).root ≤ localCount (S n).p (S n).root c r)
    (he : ∀ i j, Before i j → OftenAccurate S i j b)
    (i j : Role) (hne : i≠j) :
    PositivePair b (responses S i) (responses S j)
      (form Z (anchorValue Z c r t i j) c r a k t i j) := by
  rcases order hne with hb|hb
  · exact plain_limit S ha h hb hy ht hρ hf (he i j hb)
  · have hh := positive_flip (plain_limit S ha h hb hy ht hρ hf (he j i hb))
    rw [form_flip] at hh
    exact hh


end CapCalib101

#print axioms CapCalib101.Room.admit
#print axioms CapCalib101.Room.func
#print axioms CapCalib101.finite
#print axioms CapCalib101.limiting
#print axioms CapCalib101.calibration
#print axioms CapCalib101.signed_limit
#print axioms CapCalib101.plain_limit
#print axioms CapCalib101.all_signed
#print axioms CapCalib101.all_plain
