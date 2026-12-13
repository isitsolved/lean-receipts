import CapStrip101

/-!
# Local translations in both the first-order and positive pair model

Only triangular test functions are needed. At shift s supported by Y,
compare ψ(X+Y) and ψ(X+s), weighted by a tent of radius h about s in
the Y coordinate. For the first-order model this test has size h² and
Lipschitz constant ≤4h on an h-strip. In the positive model dominate
its absolute value by a single larger product. No differentiation or
signed-measure convergence is assumed here.
-/
namespace CapSlide101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101
  CapRoot101 CapRound101 CapUI101 CapTest101 CapStrip101

variable {R P : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
  {s h a w r : R}

noncomputable def tent (s h x : R) := by
  classical
  exact if x ≤ s then (if s ≤ x+h then x+h-s else 0)
    else (if x ≤ s+h then s+h-x else 0)

theorem tent_bounds (hh : 0 ≤ h) (s x : R) :
    0 ≤ tent s h x ∧ tent s h x ≤ h := by
  unfold tent
  split <;> split <;> grind

theorem tent_high {x : R} (hh : Box h (x-s)) :
    r ≤ h → Box (h-r) (x-s) → r ≤ tent s h x := by
  unfold tent Box at *
  split <;> split <;> grind

theorem tent_mem {x : R} (hh : tent s h x ≠ 0) : Box h (x-s) := by
  unfold tent at hh
  unfold Box
  split at hh <;> split at hh <;> grind

theorem tent_lip (s h : R) {x y d : R} (hd : Box d (x-y)) :
    Box d (tent s h x-tent s h y) := by
  unfold tent Box at *
  split <;> split <;> split <;> split <;> grind

noncomputable def error (a w s h x y : R) :=
  (tent a w (x+y)-tent a w (x+s))*tent s h y

theorem small (hh : 0 ≤ h) (a w s x y : R) :
    Box (h*tent s h y) (error a w s h x y) := by
  have hp := (tent_bounds hh s y).1
  by_cases hzero : tent s h y=0
  · rw [error,hzero]
    unfold Box
    grind
  have hb := tent_mem hzero
  have hv := tent_lip a w (show Box h ((x+y)-(x+s)) from by unfold Box at hb ⊢; grind)
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hv.1 hp
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right hv.2 hp
  unfold Box error
  grind

def Narrow (s h : R) (f : R → R → R) :=
  (∀ x y, f x y≠0 → Box h (y-s)) ∧
  (∀ x y, Box (h*h) (f x y)) ∧
  (∀ x y X Y d, Box d (x-X) → Box d (y-Y) → Box (4*h*d) (f x y-f X Y))

theorem small_diff {x y X Y d : R} (hh : 0 ≤ h)
    (hx : Box d (x-X)) (hy : Box d (y-Y)) (hpos : tent s h y≠0) (a w : R) :
    Box (4*h*d) (error a w s h x y-error a w s h X Y) := by
  have h₁ := tent_lip a w (show Box (2*d) ((x+y)-(X+Y)) from by unfold Box at hx hy ⊢; grind)
  have h₂ := tent_lip a w (show Box d ((x+s)-(X+s)) from by unfold Box at hx ⊢; grind)
  have h₃ := tent_lip s h hy
  have h₄ := tent_mem hpos
  have h₅ := tent_lip a w (show Box h ((x+y)-(x+s)) from by unfold Box at h₄ ⊢; grind)
  have h₆ := box_mul h₅ h₃
  have h₇ : Box (3*d) ((tent a w (x+y)-tent a w (x+s))-
      (tent a w (X+Y)-tent a w (X+s))) := by unfold Box at h₁ h₂ ⊢; grind
  have h₈ : Box h (tent s h Y) := by unfold Box; have := tent_bounds hh s Y; grind
  have h₉ := box_mul h₇ h₈
  unfold Box error at *
  grind

theorem narrow (hh : 0 ≤ h) (a w s : R) : Narrow s h (error a w s h) := by
  refine ⟨?_,?_,?_⟩
  · intro x y hy
    exact tent_mem (by intro he; rw [error,he] at hy; grind)
  · intro x y
    have hh' := small hh a w s x y
    have := OrderedRing.mul_le_mul_of_nonneg_left (tent_bounds hh s y).2 hh
    unfold Box at hh' ⊢
    grind
  intro x y X Y d hx hy
  by_cases h₀ : tent s h y=0
  · by_cases h₁ : tent s h Y=0
    · rw [error,error,h₀,h₁]
      have := OrderedRing.mul_nonneg hh (show 0 ≤ d by unfold Box at hx; grind)
      unfold Box
      grind
    · have h₂ := small_diff hh (show Box d (X-x) by unfold Box at hx ⊢; grind)
        (show Box d (Y-y) by unfold Box at hy ⊢; grind) h₁ a w
      unfold Box at h₂ ⊢
      grind
  · exact small_diff hh hx hy h₀ a w

theorem majorize {x y : R} (hr : 0 < r) (hh : 0 ≤ h) (hh' : h ≤ r)
    (ha : Box r a) (hw : w ≤ r) (hs : Box r s) :
    Box (h*(tent 0 (5*r) x*tent s h y)) (r*error a w s h x y) := by
  have h₀ := (tent_bounds hh s y).1
  have h₁ := (tent_bounds (by grind : 0 ≤ 5*r) 0 x).1
  by_cases he : error a w s h x y=0
  · rw [he]
    have := OrderedRing.mul_nonneg hh (OrderedRing.mul_nonneg h₁ h₀)
    unfold Box
    grind
  have h₂ : tent s h y≠0 := by intro he'; rw [error,he'] at he; grind
  have h₃ := tent_mem h₂
  have hx : Box (4*r) x := by
    by_cases hu : tent a w (x+y)=0
    · have h₄ : tent a w (x+s)≠0 := by intro hh; rw [error,hu,hh] at he; grind
      have h₅ := tent_mem h₄
      unfold Box at *
      grind
    · have h₄ := tent_mem hu
      unfold Box at *
      grind
  have ht : r ≤ tent 0 (5*r) x := by
    apply tent_high <;> unfold Box at hx <;> try unfold Box
    all_goals grind
  have hp := OrderedRing.mul_le_mul_of_nonneg_left
    (OrderedRing.mul_le_mul_of_nonneg_right ht h₀) hh
  have hu := small hh a w s x y
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_left hu.1 (by grind : 0 ≤ r)
  have h₅ := OrderedRing.mul_le_mul_of_nonneg_left hu.2 (by grind : 0 ≤ r)
  unfold Box
  grind

noncomputable def xy (a w s h x y : R) := tent a w x * tent s h y

noncomputable def zy (a w s h x y : R) := tent a w (x+y) * tent s h y

theorem error_id (a w s h : R) :
    error a w s h = fun x y => zy a w s h x y-xy (a-s) w s h x y := by
  funext x y
  have he : tent a w (x+s)=tent (a-s) w x := by
    unfold tent
    split <;> split <;> split <;> split <;> grind
  unfold error zy xy
  rw [he]
  grind

/-- Actual normalized tangent in XY coordinates on two intersecting patches:
the Y factor is identical in the two pair products. X,Y,Z below are the
residual responses to tents parameterized by center and radius. -/
structure Tangent (r : R) (D : (R → R → R) → R) (X Y Z : R → R → R)
    (L M : R) : Prop where
  sub : ∀ a w s h, D (fun x y => zy a w s h x y-xy (a-s) w s h x y)=
    D (zy a w s h)-D (xy (a-s) w s h)
  first : ∀ a w s h, Box (2*r) a → 0<w → w≤r → Box r s → 0<h → h≤r →
    D (xy a w s h)=X a w*(h*h)+(w*w)*Y s h+L*(w*w)*(h*h)
  second : ∀ a w s h, Box r a → 0<w → w≤r → Box r s → 0<h → h≤r →
    D (zy a w s h)=Z a w*(h*h)+(w*w)*Y s h+M*(w*w)*(h*h)

def Thin (r : R) (D : (R → R → R) → R) :=
  ∀ s, Box r s → ∀ b : R, 0 < b →
    ∃ h, 0 < h ∧ h ≤ r ∧ ∀ f, Narrow s h f → Box (b*(h*h)) (D f)

variable {D : (R → R → R) → R} {X Y Z : R → R → R} {L M : R}

theorem zero_box {x : R} (h : ∀ b : R, 0 < b → Box b x) : x=0 := by
  by_cases h₁ : 0 < x
  · have := halve x
    have h₂ := h (x/2) (by grind)
    unfold Box at h₂
    grind
  by_cases h₁ : x < 0
  · have := halve (-x)
    have h₂ := h (-x/2) (by grind)
    unfold Box at h₂
    grind
  grind

theorem tangent_id (hm : Tangent r D X Y Z L M) (ht : Thin r D)
    (ha : Box r a) (hw : 0 < w) (hw' : w ≤ r) (hs : Box r s) :
    X (a-s) w=Z a w+(M-L)*(w*w) := by
  suffices hh : Z a w+(M-L)*(w*w)-X (a-s) w=0 by grind
  apply zero_box
  intro b hb
  obtain ⟨h,hh,hh',ht'⟩ := ht s hs b hb
  have hp := ht' (error a w s h) (narrow (by grind) a w s)
  have he := hm.first (a-s) w s h (by unfold Box at ha hs ⊢; grind) hw hw' hs hh hh'
  have he' := hm.second a w s h ha hw hw' hs hh hh'
  unfold Box at hp
  rw [error_id,hm.sub,he,he'] at hp
  have hpos := OrderedRing.mul_pos hh hh
  unfold Box
  constructor <;> apply le_mul_cancel hpos <;> grind

theorem tangent_slide (hm : Tangent r D X Y Z L M) (ht : Thin r D)
    (ha : Box r a) (hw : 0 < w) (hw' : w ≤ r) (hs : Box r s) :
    X (a-s) w=X a w := by
  have h₁ := tangent_id hm ht ha hw hw' hs
  have h₂ := tangent_id hm ht ha hw hw' (by unfold Box; grind : Box r (0:R))
  have h₃ : a-0=a := by grind
  rw [h₃] at h₂
  exact h₁.trans h₂.symm

/-- Positive local product. The weighted dominance field below follows
from positivity and real linearity of the limiting location functional.
Only the shared Y test, not any regularity of a conditional law, is used. -/
structure Product (r : R) (D : (R → R → R) → R) (X Y Z : R → R → R)
    (L M : R) : Prop where
  pos : 0 < L
  sub : ∀ a w s h, D (fun x y => zy a w s h x y-xy (a-s) w s h x y)=
    D (zy a w s h)-D (xy (a-s) w s h)
  dom : ∀ a w s h, (∀ x y, Box (h*xy 0 (5*r) s h x y) (r*error a w s h x y)) →
    Box (h*D (xy 0 (5*r) s h)) (r*D (error a w s h))
  first : ∀ a w s h, Box (2*r) a → 0<w → w≤5*r → Box r s → 0<h → h≤r →
    D (xy a w s h)=L*X a w*Y s h
  second : ∀ a w s h, Box r a → 0<w → w≤r → Box r s → 0<h → h≤r →
    D (zy a w s h)=M*Z a w*Y s h

def Support (r : R) (Y : R → R → R) (s : R) := ∀ h : R, 0 < h → h ≤ r → 0 < Y s h

theorem arbitrarily_small (hr : 0 < r) (b : R) (hb : 0 < b) (C : R) :
    ∃ h : R, 0 < h ∧ h ≤ r ∧ h*C ≤ b*r := by
  by_cases hc : C ≤ b
  · exact ⟨r,hr,by grind,by have := OrderedRing.mul_le_mul_of_nonneg_left hc (by grind : 0 ≤ r); grind⟩
  have hp : 0 < C := by grind
  let h := b*r/C
  have he : h*C=b*r := Field.div_mul_cancel (by grind)
  have hi : 0 < h := by
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_le_mul_of_nonneg_right (by grind : h ≤ 0) (by grind : 0 ≤ C)
    have := OrderedRing.mul_pos hb hr
    grind
  have hh := OrderedRing.mul_le_mul_of_nonneg_right (by grind : b ≤ C) (by grind : 0 ≤ r)
  exact ⟨h,hi,cancel_right (by grind) hp,by grind⟩

theorem product_id (hm : Product r D X Y Z L M) (hy : Support r Y s)
    (ha : Box r a) (hw : 0 < w) (hw' : w ≤ r) (hs : Box r s) :
    L*X (a-s) w=M*Z a w := by
  suffices hh : M*Z a w-L*X (a-s) w=0 by grind
  apply zero_box
  intro b hb
  have hr : 0 < r := by grind
  obtain ⟨h,hh,hh',hsmall⟩ := arbitrarily_small hr b hb (L*X 0 (5*r))
  have hp := hm.dom a w s h
    (fun _ _ => majorize hr (by grind) hh' ha hw' hs)
  have he := hm.first (a-s) w s h (by unfold Box at ha hs ⊢; grind) hw (by grind) hs hh hh'
  have he' := hm.second a w s h ha hw hw' hs hh hh'
  have h₀ := hm.first 0 (5*r) s h (by unfold Box; grind) (by grind) (by grind) hs hh hh'
  unfold Box at hp
  rw [error_id,hm.sub,he,he',h₀] at hp
  have hp' := hy h hh hh'
  have hv := OrderedRing.mul_le_mul_of_nonneg_right hsmall (by grind : 0 ≤ Y s h)
  have hpos := OrderedRing.mul_pos hr hp'
  unfold Box
  constructor <;> apply le_mul_cancel hpos <;> grind

theorem product_slide (hm : Product r D X Y Z L M) (hy : Support r Y s) (hy₀ : Support r Y 0)
    (ha : Box r a) (hw : 0 < w) (hw' : w ≤ r) (hs : Box r s) :
    X (a-s) w=X a w := by
  have h₁ := product_id hm hy ha hw hw' hs
  have h₂ := product_id hm hy₀ ha hw hw' (by unfold Box; grind)
  have h₃ : a-0=a := by grind
  rw [h₃] at h₂
  have he := congrArg (fun x => L⁻¹*x) (h₁.trans h₂.symm)
  have := Field.mul_inv_cancel (by have := hm.pos; grind : L ≠ 0)
  grind

end CapSlide101

#print axioms CapSlide101.tent_lip
#print axioms CapSlide101.narrow
#print axioms CapSlide101.majorize
#print axioms CapSlide101.tangent_id
#print axioms CapSlide101.tangent_slide
#print axioms CapSlide101.product_id
#print axioms CapSlide101.product_slide
