import CapScalar101

/-!
# Elementary admissible offset tests approximating a triangular tent

Positive-part quadratics provide a compact C¹ regularization with an
explicit rectangular difference estimate, using no analytic library.
-/
namespace CapBump101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101
  CapRoot101 CapRound101 CapUI101 CapTest101 CapProduct101 CapSlice101
  CapSlide101 CapScalar101

variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
  {s w ε b d x y u v : R}

noncomputable def pos (x : R) := by
  classical
  exact if 0 ≤ x then x else 0

noncomputable def quad (x : R) := pos x * pos x

theorem pos_lip (h : Box b (x-y)) : Box b (pos x-pos y) := by
  unfold Box pos at *
  split <;> split <;> grind

theorem approx (x t : R) :
    0 ≤ quad (x+t)-quad x-2*pos x*t ∧ quad (x+t)-quad x-2*pos x*t ≤ t*t := by
  have h₁ := sq_nonneg x
  have h₂ := sq_nonneg t
  have h₃ := sq_nonneg (x+t)
  unfold quad pos
  split
  · rename_i h
    split
    · grind
    · rename_i h'
      have := OrderedRing.mul_nonneg (show 0 ≤ -x by grind) h
      grind
  · rename_i h
    split
    · rename_i h'
      have := OrderedRing.mul_nonneg h' (by grind : 0 ≤ -(x+t))
      grind
    · grind

theorem quad_mixed_small (hu : Box b u) (hv : Box d v) (hb : b ≤ d) (x : R) :
    Box (3*b*d) (quad x-quad (x+u)-(quad (x+v)-quad (x+u+v))) := by
  have h₁ := approx x u
  have h₂ := approx (x+v) u
  have he : x+v+u=x+u+v := by grind
  rw [he] at h₂
  have h₃ := pos_lip (show Box d ((x+v)-x) by unfold Box at hv ⊢; grind)
  have h₄ := box_mul h₃ hu
  have h₅ := box_sq hu
  have h₆ := OrderedRing.mul_le_mul_of_nonneg_left hb (by unfold Box at hu; grind : 0 ≤ b)
  unfold Box at *
  grind

theorem quad_mixed (hu : Box b u) (hv : Box d v) (x : R) :
    Box (3*b*d) (quad x-quad (x+u)-(quad (x+v)-quad (x+u+v))) := by
  by_cases h : b ≤ d
  · exact quad_mixed_small hu hv h x
  have hh := quad_mixed_small hv hu (by grind) x
  rw [show x+v+u=x+u+v by grind] at hh
  unfold Box at *
  grind

noncomputable def smooth (ε x : R) := (quad (x+ε)-quad (x-ε))/(4*ε)

theorem smooth_id (he : 0 < ε) (x : R) :
    4*ε*smooth ε x=quad (x+ε)-quad (x-ε) := by
  have := Field.div_mul_cancel (x := quad (x+ε)-quad (x-ε)) (by grind : 4*ε ≠ 0)
  unfold smooth
  grind

theorem smooth_left (he : 0 < ε) (hx : x ≤ -ε) : smooth ε x=0 := by
  have hh := smooth_id he x
  unfold quad pos at hh
  have h₁ : 4*ε*smooth ε x=0 := by
    split at hh
    · have he' : x+ε=0 := by grind
      rw [he'] at hh
      split at hh <;> grind
    · split at hh <;> grind
  have hi := Field.mul_inv_cancel (by grind : ε≠0)
  have := congrArg (fun t => t*ε⁻¹) h₁
  grind

theorem smooth_right (he : 0 < ε) (hx : ε ≤ x) : smooth ε x=x := by
  have hh := smooth_id he x
  unfold quad pos at hh
  have h₁ : 4*ε*smooth ε x=4*ε*x := by split at hh <;> split at hh <;> grind
  have hi := Field.mul_inv_cancel (by grind : ε≠0)
  have := congrArg (fun t => t*ε⁻¹) h₁
  grind

theorem smooth_approx (he : 0 < ε) (x : R) :
    0 ≤ smooth ε x-pos x ∧ smooth ε x-pos x ≤ ε := by
  have h₁ := approx x ε
  have h₂ := approx x (-ε)
  rw [show x+ -ε=x-ε by grind] at h₂
  have h₃ := smooth_id he x
  have h₄ := sq_nonneg ε
  have hu : smooth ε x-pos x ≤ ε := le_mul_cancel he (by grind)
  refine ⟨?_,hu⟩
  apply le_mul_cancel he
  by_cases hl : x ≤ -ε
  · rw [smooth_left he hl]
    unfold pos
    split <;> grind
  by_cases hr : ε ≤ x
  · rw [smooth_right he hr]
    unfold pos
    split <;> grind
  have h₅ := sq_nonneg (x+ε)
  have h₆ := sq_nonneg (x-ε)
  have h₇ : 4*ε*smooth ε x=(x+ε)*(x+ε) := by
    unfold quad pos at h₃
    split at h₃ <;> split at h₃ <;> grind
  unfold pos
  split <;> grind

theorem smooth_diff (he : 0 < ε) (hx : Box b (x-y)) :
    Box (2*b) (smooth ε x-smooth ε y) := by
  have h₁ := quad_mixed hx (show Box (2*ε) (2*ε) by unfold Box; grind) (y-ε)
  rw [show y-ε+(x-y)=x-ε by grind,show y-ε+2*ε=y+ε by grind,show x-ε+2*ε=x+ε by grind] at h₁
  have h₂ := smooth_id he x
  have h₃ := smooth_id he y
  have hp := OrderedRing.mul_nonneg (by unfold Box at hx; grind : 0 ≤ b) (by grind : 0 ≤ ε)
  unfold Box at *
  constructor <;> apply le_mul_cancel he <;> grind

theorem smooth_mixed (he : 0 < ε) (hu : Box b u) (hv : Box d v) (x : R) :
    Box (6*b*d) (4*ε*(smooth ε x-smooth ε (x+u)-
      (smooth ε (x+v)-smooth ε (x+u+v)))) := by
  have h₁ := quad_mixed hu hv (x+ε)
  have h₂ := quad_mixed hu hv (x-ε)
  rw [show x+ε+u=x+u+ε by grind,show x+ε+v=x+v+ε by grind,
      show x+u+ε+v=x+u+v+ε by grind] at h₁
  rw [show x-ε+u=x+u-ε by grind,show x-ε+v=x+v-ε by grind,
      show x+u-ε+v=x+u+v-ε by grind] at h₂
  have := smooth_id he x
  have := smooth_id he (x+u)
  have := smooth_id he (x+v)
  have := smooth_id he (x+u+v)
  unfold Box at *
  grind

noncomputable def bump (ε s w x : R) :=
  smooth ε (x-s+w)-2*smooth ε (x-s)+smooth ε (x-s-w)

theorem tent_pos (hw : 0 ≤ w) (s x : R) :
    tent s w x=pos (x-s+w)-2*pos (x-s)+pos (x-s-w) := by
  unfold tent pos
  split <;> split <;> split <;> split <;> split <;> grind

theorem bump_approx (he : 0 < ε) (hw : 0 ≤ w) (s x : R) :
    Box (2*ε) (bump ε s w x-tent s w x) := by
  have := smooth_approx he (x-s+w)
  have := smooth_approx he (x-s)
  have := smooth_approx he (x-s-w)
  rw [tent_pos hw]
  unfold bump Box
  grind

theorem bump_nonneg (he : 0 < ε) (hw : 4*ε ≤ w) (s x : R) :
    0 ≤ bump ε s w x := by
  have ha := bump_approx he (by grind : 0 ≤ w) s x
  have h₁ := smooth_approx he (x-s+w)
  have h₂ := smooth_approx he (x-s-w)
  have h₃ := tent_pos (by grind : 0 ≤ w) s x
  have h₄ := (tent_bounds (by grind : 0 ≤ w) s x).1
  by_cases h : ε ≤ x-s
  · unfold bump
    rw [smooth_right he h]
    have h₅ : pos (x-s)=x-s := by unfold pos; split <;> grind
    grind
  by_cases h' : x-s ≤ -ε
  · unfold bump
    rw [smooth_left he h']
    have hp (x : R) : 0 ≤ pos x := by unfold pos; split <;> grind
    have := hp (x-s+w)
    have := hp (x-s-w)
    grind
  have h₅ : 2*ε ≤ tent s w x := by
    apply tent_high <;> try unfold Box
    all_goals grind
  unfold Box at ha
  grind

theorem bump_support (he : 0 < ε) (hw : 0 ≤ w) (h : bump ε s w x ≠ 0) :
    Box (w+ε) (x-s) := by
  unfold bump at h
  unfold Box
  constructor
  · apply Classical.byContradiction
    intro hn
    rw [smooth_left he (by grind : x-s+w ≤ -ε),smooth_left he (by grind : x-s ≤ -ε),
      smooth_left he (by grind : x-s-w ≤ -ε)] at h
    grind
  · apply Classical.byContradiction
    intro hn
    rw [smooth_right he (by grind : ε ≤ x-s+w),smooth_right he (by grind : ε ≤ x-s),
      smooth_right he (by grind : ε ≤ x-s-w)] at h
    grind

theorem bump_diff (he : 0 < ε) (hx : Box b (x-y)) (s w : R) :
    Box (8*b) (bump ε s w x-bump ε s w y) := by
  have h₁ := smooth_diff he (by unfold Box at hx ⊢; grind : Box b ((x-s+w)-(y-s+w)))
  have h₂ := smooth_diff he (by unfold Box at hx ⊢; grind : Box b ((x-s)-(y-s)))
  have h₃ := smooth_diff he (by unfold Box at hx ⊢; grind : Box b ((x-s-w)-(y-s-w)))
  unfold Box bump at *
  grind

theorem bump_mixed (he : 0 < ε) (hu : Box b u) (hv : Box d v) (x s w : R) :
    Box (24*b*d) (4*ε*(bump ε s w x-bump ε s w (x+u)-
      (bump ε s w (x+v)-bump ε s w (x+u+v)))) := by
  have h₁ := smooth_mixed he hu hv (x-s+w)
  have h₂ := smooth_mixed he hu hv (x-s)
  have h₃ := smooth_mixed he hu hv (x-s-w)
  rw [show x-s+w+u=x+u-s+w by grind,show x-s+w+v=x+v-s+w by grind,
      show x+u-s+w+v=x+u+v-s+w by grind] at h₁
  rw [show x-s+u=x+u-s by grind,show x-s+v=x+v-s by grind,
      show x+u-s+v=x+u+v-s by grind] at h₂
  rw [show x-s-w+u=x+u-s-w by grind,show x-s-w+v=x+v-s-w by grind,
      show x+u-s-w+v=x+u+v-s-w by grind] at h₃
  unfold Box bump at *
  grind

theorem shape (he : 0 < ε) (hw : 4*ε ≤ w) (s : R) :
    Shape (bump ε s w) (w+2*ε+8+6/ε) := by
  have h₁ := Field.div_mul_cancel (x := (6:R)) (by grind : ε≠0)
  have h₂ : 0 ≤ 6/ε := le_mul_cancel he (by grind)
  refine ⟨?_,?_,?_⟩
  · intro x
    have := bump_approx he (by grind : 0 ≤ w) s x
    have := tent_bounds (by grind : 0 ≤ w) s x
    unfold Box at *
    grind
  · intro x y b hx
    have := bump_diff he hx s w
    have := OrderedRing.mul_nonneg (by grind : 0 ≤ w+2*ε+6/ε) (by unfold Box at hx; grind : 0 ≤ b)
    unfold Box at *
    grind
  · intro x u v b d hu hv
    have hp := OrderedRing.mul_nonneg (by unfold Box at hu; grind : 0 ≤ b)
      (by unfold Box at hv; grind : 0 ≤ d)
    have h₃ := OrderedRing.mul_nonneg (by grind : 0 ≤ w+2*ε+8) hp
    have h₄ := OrderedRing.mul_nonneg (by grind : 0 ≤ ε) h₃
    have h₅ := congrArg (fun x => x*(b*d)) h₁
    have := bump_mixed he hu hv x s w
    unfold Box at *
    constructor <;> apply le_mul_cancel he <;> grind

theorem shape_upto {W : R} (he : 0 < ε) (hw : 4*ε ≤ w) (hw' : w ≤ W) (s : R) :
    Shape (bump ε s w) (W+2*ε+8+6/ε) := by
  have hs := shape he hw s
  refine ⟨?_,?_,?_⟩
  · intro x
    have := hs.size x
    unfold Box at *
    grind
  · intro x y b hx
    have := hs.diff x y b hx
    have := OrderedRing.mul_le_mul_of_nonneg_right hw' (by unfold Box at hx; grind : 0 ≤ b)
    unfold Box at *
    grind
  · intro x u v b d hu hv
    have := hs.mixed x u v b d hu hv
    have := OrderedRing.mul_le_mul_of_nonneg_right hw'
      (OrderedRing.mul_nonneg (by unfold Box at hu; grind : 0 ≤ b)
        (by unfold Box at hv; grind : 0 ≤ d))
    unfold Box at *
    grind

noncomputable def window (s w x : R) := mask (Box 1 x) (tent s (2*w) x)

theorem window_slope (s : R) (hw : 0 < w) (hw' : 2*w ≤ 1) : Slope (window s w) 1 := by
  refine ⟨?_,?_,?_⟩
  · rw [window,mask_false (by unfold Box; grind : ¬Box 1 (2:R))]
  · intro x hx
    rw [window,mask_true hx]
    have := tent_bounds (by grind : 0 ≤ 2*w) s x
    unfold Box
    grind
  · intro x y hx hy h
    rw [window,window,mask_true hx,mask_true hy]
    exact tent_lip _ _ (by unfold Box; grind)

theorem window_nonneg (s : R) (hw : 0 < w) (x : R) : 0 ≤ window s w x := by
  by_cases hx : Box 1 x
  · rw [window,mask_true hx]
    exact (tent_bounds (by grind) _ _).1
  · rw [window,mask_false hx]
    grind

theorem window_support (h : window s w x ≠ 0) : Box (2*w) (x-s) := by
  by_cases hx : Box 1 x
  · rw [window,mask_true hx] at h
    exact tent_mem h
  · rw [window,mask_false hx] at h
    exact False.elim (h rfl)

theorem window_high (hw : 0 < w) (hx : Box 1 x) (h : Box w (x-s)) : w ≤ window s w x := by
  rw [window,mask_true hx]
  apply tent_high <;> try unfold Box at *
  all_goals grind

end CapBump101

#print axioms CapBump101.quad_mixed
#print axioms CapBump101.bump_approx
#print axioms CapBump101.bump_nonneg
#print axioms CapBump101.bump_support
#print axioms CapBump101.bump_diff
#print axioms CapBump101.shape_upto
#print axioms CapBump101.window_slope
#print axioms CapBump101.window_support
#print axioms CapBump101.window_high
