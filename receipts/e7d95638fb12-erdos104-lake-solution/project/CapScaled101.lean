import CapQuadratic101

/-!
# Calibrated probes on arbitrary signed coordinates

The common anchor and the scaled smoothed tent have a fixed scalar
ratio against every admissible local translation-invariant functional.
-/
namespace CapScaled101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101
  CapRoot101 CapRound101 CapUI101 CapTest101 CapProduct101 CapSlice101
  CapSlide101 CapScalar101 CapBump101 CapWindow101 CapJet101 CapAverage101
  CapActive101 CapRegular101 CapHats101 CapPhysical101 CapApproach101
  CapQuadratic101
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
  {x y z r s d B K h ε a k L η δ b : R}
  {f g : R → R} {T : (R → R) → R} {u : Probe R}

theorem good_compose (hf : Good f) (ha : Gain L a k) :
    Good (fun x => f (a*x)) := by
  obtain ⟨M,hM⟩ := hf
  have h₀ : 0 ≤ M := by have := hM.size 0; unfold Box at *; grind
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left ha.big h₀
  refine ⟨M*L,?_,?_⟩
  · intro x
    have := hM.size (a*x)
    unfold Box at *
    grind
  · intro x y d hd
    have h₂ := box_mul ha.bound hd
    have h₃ := hM.diff (a*x) (a*y) (L*d) (by unfold Box at *; grind)
    unfold Box at *
    grind

theorem rim_compose (hf : Rim b f) (ha : Gain L a k) (hb : L*b ≤ r) :
    Rim r (fun x => f (a*x)) := by
  intro x hx
  have := ha.reverse (hf (a*x) hx)
  unfold Box at *
  grind

theorem scaled (H : Func r K T) (ha : Gain L a k) (hb : L*b ≤ r) :
    Func b K (fun f => T (fun x => f (a*x))) := by
  refine ⟨H.nonneg,?_,?_,?_,?_⟩
  · intro f g hf hg
    exact H.add (good_compose hf ha) (good_compose hg ha)
  · intro f hf u
    exact H.scale (good_compose hf ha) u
  · intro f g M hf hg h
    exact H.bound (good_compose hf ha) (good_compose hg ha) (fun x => h (a*x))
  · intro f g hf hg h₁ h₂ s he
    apply H.move (good_compose hf ha) (good_compose hg ha)
      (rim_compose h₁ ha hb) (rim_compose h₂ ha hb) (s/a)
    intro x
    have hn : a≠0 := by have := ha.pos; have := ha.abs; grind
    have := Field.div_mul_cancel (x := s) hn
    rw [show a*(x+s/a)=a*x+s by grind]
    exact he (a*x)

theorem tent_reflect (h x : R) : tent 0 h (-x)=tent 0 h x := by
  unfold tent
  split <;> split <;> split <;> split <;> grind

theorem tent_dilate (hk : 0 < k) (h x : R) :
    tent 0 (k*h) (k*x)=k*tent 0 h x := by
  have hm (a b : R) : k*a ≤ k*b ↔ a ≤ b :=
    ⟨fun h => le_mul_cancel hk h,
      fun h => OrderedRing.mul_le_mul_of_nonneg_left h (by grind)⟩
  have h₁ : k*x ≤ 0 ↔ x ≤ 0 := by have := hm x 0; grind
  have h₂ : 0 ≤ k*x+k*h ↔ 0 ≤ x+h := by have := hm 0 (x+h); grind
  have h₃ : k*x ≤ 0+k*h ↔ x ≤ 0+h := by have := hm x h; grind
  unfold tent
  split <;> split <;> split <;> split <;> grind

theorem cancel {a x y : R} (ha : 0 < a) (he : a*x=a*y) : x=y := by
  have := congrArg (fun z => a⁻¹*z) he
  have := Field.mul_inv_cancel (by grind : a≠0)
  grind

theorem homogeneity (ha : Accumulates R) (H : Func r K T) (hr : 0 < r)
    (hg : Gain L a k) (hb : 0 < b) (hb' : L*b ≤ r) :
    r*r*k*T (fun x => tent 0 b (a*x))=b*b*T (tent 0 r) := by
  let h := b/k
  have hk := hg.pos
  have hq : h*k=b := Field.div_mul_cancel (by grind)
  have h₀ : 0 ≤ h := by apply le_mul_cancel hk; grind
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hg.low h₀
  have h₂ := congrArg (fun u => L*u) hq
  have h₃ : h ≤ r := by grind
  have hf : (fun x => tent 0 b (a*x))=(fun x => k*tent 0 h x) := by
    funext x
    rw [show b=k*h by grind]
    rcases hg.abs with hh|hh
    · rw [← hh]
      exact tent_dilate hk h x
    · rw [show a*x= -(k*x) by rw [hh]; grind,tent_reflect]
      exact tent_dilate hk h x
  rw [hf,H.scale (good_tent 0 h₀)]
  have h₄ := H.tent_value ha hr h₀ (by unfold Box; grind : Box (r-h) 0)
  have h₅ := congrArg (fun x => k*k*x) h₄
  rw [← hq]
  grind

theorem smooth_value (ha : Accumulates R) (H : Func r K T) (hr : 0 < r)
    (hg : Gain L a k) (hb : 0 < b) (hb' : L*b ≤ r)
    (he : 0 < ε) (hh : 0 ≤ h) (hs : Box (b-h-ε) s) :
    r*r*k*T (fun x => bump ε s h (a*x))=h*h*T (tent 0 r) := by
  have h₁ := (scaled H hg hb').bump_value ha hb he hh hs
  have h₂ := homogeneity ha H hr hg hb hb'
  apply cancel (OrderedRing.mul_pos hb hb)
  have := congrArg (fun z => r*r*k*z) h₁
  have := congrArg (fun z => h*h*z) h₂
  grind

theorem calibrated (ha : Accumulates R) (H : Func (η*δ) K T)
    (hs : Safe r L b η δ) (hg : Gain L a k)
    (he : 0 < ε) (he' : ε ≤ b) (hu : fits b u) :
    T (CapRegular101.approx r a k ε u)=integral u*T (CapWindow101.anchor r) := by
  obtain ⟨hr,hb,hr',hb'⟩ := hs
  have hp : 0 < η*δ := by grind
  cases u with
  | none =>
    rw [integral]
    change T (CapWindow101.anchor r)=_
    grind
  | some p =>
    obtain ⟨h₀,h₁,h₂⟩ := hu
    have h₃ := H.bump_value ha hp hr (by grind : 0 ≤ 8*r)
      (by unfold Box; grind : Box (η*δ-8*r-r) 0)
    have h₄ := smooth_value ha H hp hg (by grind : 0 < 8*b) hb' he (by grind : 0 ≤ p.2)
      (by unfold Box at *; grind : Box (8*b-p.2-ε) p.1)
    have h₅ := congrArg (fun x => p.2*p.2*x) h₃
    have h₆ := congrArg (fun x => (8*r)*(8*r)*x) h₄
    have hf := good_compose (good_bump p.1 he (by grind : 0 ≤ p.2)) hg
    simp only [CapRegular101.approx,integral]
    rw [H.scale hf]
    apply cancel (OrderedRing.mul_pos hp hp)
    unfold CapRegular101.weight CapWindow101.anchor
    grind

theorem tent_calibrated (ha : Accumulates R) (H : Func (η*δ) K T)
    (hs : Safe r L b η δ) (hg : Gain L a k) (hu : fits b u) :
    T (target r a k u)=integral u*T (CapWindow101.anchor r) := by
  obtain ⟨hr,hb,hr',hb'⟩ := hs
  have hp : 0 < η*δ := by grind
  cases u with
  | none =>
    rw [integral]
    change T (CapWindow101.anchor r)=_
    grind
  | some p =>
    obtain ⟨h₀,h₁,h₂⟩ := hu
    have h₃ := H.bump_value ha hp hr (by grind : 0 ≤ 8*r)
      (by unfold Box; grind : Box (η*δ-8*r-r) 0)
    have h₄ := (scaled H hg hb').tent_shift (by grind : 0 ≤ p.2)
      (by unfold Box at *; grind : Box (8*b-p.2) p.1)
    have h₅ := congrArg (fun x => p.2*p.2*x) h₃
    have h₆ := OrderedRing.mul_le_mul_of_nonneg_left
      (by grind : p.2 ≤ 8*b) (by have := hg.big; grind : 0 ≤ L)
    have h₇ := homogeneity ha H hp hg h₁ (by grind)
    have h₈ := congrArg (fun x => (8*r)*(8*r)*x) h₇
    have hf := good_compose (good_tent p.1 (by grind : 0 ≤ p.2)) hg
    simp only [target,integral]
    rw [H.scale hf,h₄]
    apply cancel (OrderedRing.mul_pos hp hp)
    unfold CapRegular101.weight CapWindow101.anchor
    grind

theorem probe_rim (hs : Safe r L b η δ) (hg : Gain L a k)
    (he : 0 < ε) (he' : ε ≤ b) (hu : fits b u) :
    Rim (η*δ) (CapRegular101.approx r a k ε u) := by
  obtain ⟨hr,_,hr',hb'⟩ := hs
  cases u with
  | none =>
    exact rim_bump hr (by grind) (by unfold Box; grind)
  | some p =>
    obtain ⟨h₀,h₁,h₂⟩ := hu
    have hf := rim_compose
      (rim_bump he (by grind : 0 ≤ p.2)
        (by unfold Box at *; grind : Box (8*b-p.2-ε) p.1)) hg hb'
    intro x hx
    apply hf
    intro heq
    simp only [CapRegular101.approx] at hx
    change bump ε p.1 p.2 (a*x)=0 at heq
    rw [heq] at hx
    grind

theorem target_rim (hs : Safe r L b η δ) (hg : Gain L a k) (hu : fits b u) :
    Rim (η*δ) (target r a k u) := by
  obtain ⟨hr,_,hr',hb'⟩ := hs
  cases u with
  | none => exact rim_bump hr (by grind) (by unfold Box; grind)
  | some p =>
    obtain ⟨h₀,h₁,h₂⟩ := hu
    have hf := rim_compose
      (rim_tent (by unfold Box at *; grind : Box (8*b-p.2) p.1)) hg hb'
    intro x hx
    apply hf
    intro heq
    simp only [target] at hx
    change tent p.1 p.2 (a*x)=0 at heq
    rw [heq] at hx
    grind


end CapScaled101

#print axioms CapScaled101.scaled
#print axioms CapScaled101.homogeneity
#print axioms CapScaled101.smooth_value
#print axioms CapScaled101.calibrated
#print axioms CapScaled101.tent_calibrated
#print axioms CapScaled101.probe_rim
#print axioms CapScaled101.target_rim
