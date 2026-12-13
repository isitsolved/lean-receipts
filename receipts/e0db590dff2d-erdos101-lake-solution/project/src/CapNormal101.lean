import CapInteger101
/-!
# Projected feet in a two-direction pencil

No norm instance or completeness is needed. All distances are squared;
the strip width m will be the integer part of a small fixed fraction
of D. The estimate includes unit pixel errors on both coordinates.
-/
namespace CapNormal101
open Lean.Grind CapChart101 CapRank101 CapBinary101 CapWide101 CapProjection101
  CapRound101 CapInteger101
noncomputable section
set_option maxHeartbeats 800000
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
  {x y u v s t D m g h η : R}

theorem within (hy : 0≤y) (hx : x*x≤y*y) : Box y x := by
  by_cases h₁ : x>y
  · have := OrderedRing.mul_pos (by grind : 0<x-y) (by grind : 0<x+y)
    grind
  by_cases h₂ : x< -y
  · have := OrderedRing.mul_pos (by grind : 0<y-x) (by grind : 0< -x-y)
    grind
  unfold Box
  grind

theorem squared (hx : Box y x) : x*x≤y*y := (box_mul hx hx).2

structure Scale (D m : R) : Prop where
  thick : 1 ≤ m
  wide : 1024*m ≤ D

theorem Scale.le (a : Scale D m) : m≤D := by cases a;grind
theorem Scale.nneg (a : Scale D m) : 0≤m := by cases a;grind
theorem Scale.pos (a : Scale D m) : 0<D := by cases a;grind
theorem Scale.fee (a : Scale D m) : 1024*m*D≤D*D :=
  OrderedRing.mul_le_mul_of_nonneg_right a.wide (by have := a.pos;grind)
theorem Scale.fee₂ (a : Scale D m) : m*m ≤ m*D :=
  OrderedRing.mul_le_mul_of_nonneg_left a.le a.nneg
theorem Scale.unit (a : Scale D m) : D≤m*D := by
  have := OrderedRing.mul_le_mul_of_nonneg_right a.thick (by have := a.pos;grind : 0≤D)
  grind

def foot (t y:R) := y/(1+t*t)
def height (t g:R) := t*g*t+g
def cost (t g:R) := t*g*(t*g)+g*g

theorem foot_eq (t y:R) : height t (foot t y)=y := by
  have he := sq_nonneg t
  have hu := Field.div_mul_cancel (x:=y) (by grind : 1+t*t≠0)
  unfold height foot
  grind

theorem foot_min (hx : height t g = x*t+y) : cost t g ≤ x*x+y*y := by
  have hy : y = g-t*(x-t*g) := by unfold height at hx;grind
  rw [hy]
  have h₁ := sq_nonneg (x-t*g)
  have h₂ := sq_nonneg (t*(x-t*g))
  unfold cost
  grind

theorem rough (ht : Box 1 t) : cost t g≤2*(g*g) := by
  have := OrderedRing.mul_le_mul_of_nonneg_right (squared ht) (sq_nonneg g)
  unfold cost
  grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem weight : height t g*height t g=(1+t*t)*cost t g := by
  unfold height cost
  grind

theorem diff (hx : Box D x) (hy : Box m (y-x)) : y*y≤x*x+2*D*m+m*m := by
  have h := (box_mul hx hy).2
  have := squared hy
  grind

theorem initial (a:Scale D m) (hf : height t g=x*t+y) (hy : Box 1 (y-v))
    (hd : x*x+v*v≤D*D) : cost t g ≤ D*D+3*m*D := by
  have hv := within (by have := a.pos;grind : 0≤D) (by have := sq_nonneg x;grind : v*v≤D*D)
  have := diff hv hy
  have := foot_min hf
  have := a.unit
  have := a.le
  have := a.thick
  grind

theorem bounds (a:Scale D m) (hg : cost t g≤D*D+3*m*D) :
    Box (2*D) (t*g) ∧ Box (2*D) g := by
  have := a.fee
  have := a.pos
  have := sq_nonneg g
  have := sq_nonneg (t*g)
  have := sq_nonneg D
  unfold cost at hg
  exact ⟨within (by grind) (by grind),within (by grind) (by grind)⟩

theorem same (a:Scale D m) (hg : cost t g≤D*D+3*m*D)
    (hx : Box (4*m) (x-t*g)) (hy : Box (4*m) (y-g)) :
    x*x+y*y≤2*D*(2*D) := by
  obtain ⟨ht,hd⟩ := bounds a hg
  have := diff ht hx
  have := diff hd hy
  have := a.fee
  have := a.fee₂
  have := sq_nonneg D
  unfold cost at hg
  grind

/-- The projected normal component has a uniform gain unless the first
foot was already so small that no angular estimate is required. -/
theorem squeeze (a:Scale D m) (hg : cost t g≤D*D+3*m*D)
    (hs : Box 1 s) (ht : Box 1 t) (hc : ¬Box (4*η) (t-s))
    (hw : 1024*m ≤ η*η*D) (hη : 0<η) :
    (t*g*s+g)*(t*g*s+g) + 512*m*D ≤ (1+s*s)*(D*D) := by
  by_cases h : 16*(g*g)≤D*D
  · have hh := box_mul ht hs
    have hi : Box 2 (t*s+1) := by unfold Box at *; grind
    have := OrderedRing.mul_le_mul_of_nonneg_right (squared hi) (sq_nonneg g)
    have := sq_nonneg (s*D)
    have := a.fee
    have := sq_nonneg D
    grind
  have hd : 0≤D := by have := a.pos;grind
  have h₁ : 16*(η*η)≤(t-s)*(t-s) := by
    by_cases hn : 16*(η*η)≤(t-s)*(t-s)
    · exact hn
    exact False.elim (hc (within (by grind) (by grind)))
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right h₁ (sq_nonneg g)
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left (by grind : D*D≤16*(g*g)) (sq_nonneg η)
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_right hw hd
  have h₅ := OrderedRing.mul_le_mul_of_nonneg_left hg (by have := sq_nonneg s;grind : 0≤1+s*s)
  have hn := OrderedRing.mul_nonneg a.nneg hd
  have h₆ := OrderedRing.mul_le_mul_of_nonneg_right (squared hs) hn
  unfold cost at h₅
  grind

/-- Moving up to 3m horizontally from the source foot and projecting again
still saves much more squared radius than a unit pixel can spend. -/
theorem advance (a:Scale D m) (hg : cost t g≤D*D+3*m*D)
    (hs : Box 1 s) (ht : Box 1 t) (hc : ¬Box (4*η) (t-s))
    (hw : 1024*m ≤ η*η*D) (hη : 0<η)
    (hx : Box (3*m) (x-t*g)) (hy : height t g=x*t+y) (hu : height s h=x*s+y) :
    cost s h+128*m*D≤D*D := by
  have hq := squeeze a hg hs ht hc hw hη
  obtain ⟨hp,hv⟩ := bounds a hg
  have he : Box (4*D) (t*g*s+g) := by
    have := box_mul hp hs
    unfold Box at *
    grind
  have hi : Box (6*m) (height s h-(t*g*s+g)) := by
    have hr := box_mul hx (by unfold Box at *;grind : Box 2 (s-t))
    have hid : height s h-(t*g*s+g)=(x-t*g)*(s-t) := by unfold height at *;grind
    rw [hid]
    unfold Box at *
    grind
  have hd := diff he hi
  have hm := a.fee₂
  have hn := OrderedRing.mul_nonneg a.nneg (by have := a.pos;grind : 0≤D)
  have hs₁ := OrderedRing.mul_le_mul_of_nonneg_right (squared hs) hn
  have hs₂ := weight (t:=s) (g:=h)
  apply le_mul_cancel (by have := sq_nonneg s;grind : 0<1+s*s)
  grind

theorem delivered (a:Scale D m) (hh : cost s h+128*m*D≤D*D)
    (hx : Box (2*m) (x-s*h)) (hy : Box (2*m) (y-h)) :
    x*x+y*y≤(D-m)*(D-m) := by
  have hn := OrderedRing.mul_nonneg a.nneg (by have := a.pos;grind : 0≤D)
  obtain ⟨hu,hv⟩ := bounds a (by grind : cost s h≤D*D+3*m*D)
  have := diff hu hx
  have := diff hv hy
  have := a.fee₂
  unfold cost at hh
  grind

theorem vertical (ht : Box 1 t) (hy : height t g=x*t+y) {a : R}
    (hx : Box a (x-t*g)) : Box a (y-g) := by
  have h := box_mul hx ht
  have hi : y-g= -((x-t*g)*t) := by unfold height at hy;grind
  rw [hi]
  unfold Box at *
  grind

/-- Error after rounding a tick on the source, or a mark in the same column. -/
theorem local_pixel (a:Scale D m) (hg : cost t g≤D*D+3*m*D) (ht : Box 1 t)
    (hy : height t g=x*t+y) (hx : Box (3*m) (x-t*g))
    (hu : Box 1 (x-u)) (hv : Box 1 (y-v)) :
    u*u+v*v ≤ 2*D*(2*D) := by
  have := vertical ht hy hx
  have := a.thick
  apply same a hg <;> unfold Box at * <;> grind

theorem foot_pixel (a:Scale D m) (hh : cost s h+128*m*D≤D*D) (hs : Box 1 s)
    (hy : height s h=x*s+y) (hx : Box 1 (x-s*h)) (hv : Box 1 (y-v)) :
    x*x+v*v≤(D-m)*(D-m) := by
  have := vertical hs hy hx
  have := a.thick
  apply delivered a hh <;> unfold Box at * <;> grind

end
end CapNormal101

