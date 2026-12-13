import CapHats101

/-!
# Triangular interpolation using a finite equally spaced row

There are n intervals and n+1 nodes, starting at a. Endpoints are included.
For functions vanishing outside the open row, the same explicit hat sum
interpolates globally; the Lipschitz constant in one coordinate is unchanged.
-/
namespace CapMesh101
open Lean.Grind CapChart101 CapRank101 CapBinary101 CapWide101 CapProjection101
  CapShift101 CapSupport101 CapSlide101 CapJet101
noncomputable section
open Classical
set_option maxHeartbeats 950000
variable {R : Type} [Field R] [LE R] [LT R]
  [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

open CapHats101
variable {a h C E x y u v b r : R} {n : Nat} {f g : R → R}

def stop (a h : R) (n : Nat) := a+cnt R n*h

def draw (a h : R) : Nat → (R → R) → R → R
  | 0, f, x => h⁻¹*(tent a h x * f a)
  | n+1, f, x => h⁻¹*(tent a h x * f a)+draw (a+h) h n f x

def Step (C : R) (f : R → R) :=
  ∀ x y, x≤y → Box (C*(y-x)) (f x-f y)

def Off (a u : R) (f : R → R) := ∀ x, x≤a ∨ u≤x → f x=0

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem stop_zero (a h : R) : stop a h 0=a := by
  unfold stop
  rw [cnt_zero]
  grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem stop_succ (a h : R) (n : Nat) : stop a h (n+1)=stop (a+h) h n := by
  unfold stop
  rw [cnt_succ]
  grind

theorem stop_le (hh : 0<h) (a : R) (n : Nat) : a≤stop a h n := by
  have := OrderedRing.mul_nonneg (cnt_nonneg (R:=R) n) (by grind : 0≤h)
  unfold stop
  grind

theorem hat_left (hl : x+h≤a) : tent a h x=0 := by
  unfold tent
  split <;> split <;> grind

theorem hat_right (hr : a+h≤x) : tent a h x=0 := by
  unfold tent
  split <;> split <;> grind

theorem draw_none (hh : 0<h) (hl : x+h≤a) (n : Nat) (f : R → R) :
    draw a h n f x=0 := by
  induction n generalizing a with
  | zero => rw [draw,hat_left hl];grind
  | succ n ih =>
    rw [draw,hat_left hl,ih (a:=a+h) (by grind)]
    grind

theorem draw_left (hh : 0<h) (hl : x≤a) (n : Nat) (f : R → R) :
    draw a h n f x=h⁻¹*(tent a h x*f a) := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [draw,draw_none hh (a:=a+h) (by grind)]
    grind

theorem draw_tail (hr : a+h≤x) (n : Nat) (f : R → R) :
    draw a h (n+1) f x=draw (a+h) h n f x := by
  rw [draw,hat_right hr]
  grind

theorem draw_head (hl : a≤x) (hr : x≤a+h) (hh : 0<h) (n : Nat) (f : R → R) :
    draw a h (n+1) f x =
      (h⁻¹*(a+h-x))*f a+(h⁻¹*(x-a))*f (a+h) := by
  have h₁ : tent a h x=a+h-x := by unfold tent;grind
  have h₂ : tent (a+h) h x=x-a := by unfold tent;grind
  rw [draw,draw_left hh hr,h₁,h₂]
  grind

theorem draw_at (hh : 0<h) (a : R) (n : Nat) (f : R → R) :
    draw a h n f a=f a := by
  have he := Field.mul_inv_cancel (by grind : h≠0)
  rw [draw_left hh (by grind : a≤a),show tent a h a=h by unfold tent;grind]
  grind

theorem draw_off (hh : 0<h) (hf : Off a (stop a h n) f) :
    Off a (stop a h n) (draw a h n f) := by
  intro x hx
  rcases hx with hl|hr
  · rw [draw_left hh hl,hf a (Or.inl (by grind))]
    grind
  · generalize ht : stop a h n=t at hf hr
    have ht' : f t=0 := hf t (Or.inr (by grind))
    clear hf
    induction n generalizing a with
    | zero =>
      rw [stop_zero] at ht
      rw [draw,ht,ht']
      grind
    | succ n ih =>
      rw [stop_succ] at ht
      have := stop_le hh (a+h) n
      rw [draw_tail (by grind : a+h≤x)]
      exact ih ht

theorem blend (hh : 0<h) (hl : a≤x) (hr : x≤a+h) :
    0≤h⁻¹*(a+h-x) ∧ 0≤h⁻¹*(x-a) ∧ h⁻¹*(a+h-x)+h⁻¹*(x-a)=1 := by
  have he := Field.mul_inv_cancel (by grind : h≠0)
  have hi : 0≤h⁻¹ := by
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_le_mul_of_nonneg_left (by grind : h⁻¹≤0) (by grind : 0≤h)
    grind
  exact ⟨OrderedRing.mul_nonneg hi (by grind),OrderedRing.mul_nonneg hi (by grind),by grind⟩

theorem local_cell (hh : 0<h) (hn : 0<n) (hl : a≤x) (hr : x≤stop a h n) :
    ∃ l p q : R, l≤x ∧ x≤l+h ∧ 0≤p ∧ 0≤q ∧ p+q=1 ∧
      ∀ f, draw a h n f x=p*f l+q*f (l+h) := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    rw [stop_succ] at hr
    by_cases h₁ : x≤a+h
    · obtain ⟨u,w,j⟩ := blend hh hl h₁
      exact ⟨a,_,_,hl,h₁,u,w,j,draw_head hl h₁ hh n⟩
    have h₂ : 0<n := by
      by_cases hn : n=0
      · rw [hn,stop_zero] at hr
        grind
      · omega
    obtain ⟨l,p,q,h₃,h₄,h₅,h₆,h₇,h₈⟩ := ih h₂ (a:=a+h) (by grind) hr
    refine ⟨l,p,q,h₃,h₄,h₅,h₆,h₇,?_⟩
    intro f
    rw [draw_tail (by grind : a+h≤x),h₈]

theorem mix {p q : R} (hp : 0≤p) (hq : 0≤q) (hs : p+q=1)
    (hx : Box b x) (hy : Box b y) : Box b (p*x+q*y) := by
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left hx.1 hp
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hx.2 hp
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left hy.1 hq
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_left hy.2 hq
  have hu := congrArg (fun z => z*b) hs
  unfold Box
  grind

theorem stay (hh : 0<h) (hn : 0<n) (hf : Off a (stop a h n) f)
    (hg : Off a (stop a h n) g) (hb : 0≤b) (hs : ∀ u, Box b (f u-g u)) (x : R) :
    Box b (draw a h n f x-draw a h n g x) := by
  by_cases hx : x≤a ∨ stop a h n≤x
  · rw [draw_off hh hf x hx,draw_off hh hg x hx]
    unfold Box
    grind
  obtain ⟨l,p,q,_,_,hp,hq,he,hj⟩ := local_cell (x:=x) (a:=a) hh hn (by grind) (by grind)
  have hm := mix hp hq he (hs l) (hs (l+h))
  rw [hj,hj]
  unfold Box at *
  grind

theorem approx (hh : 0<h) (hn : 0<n) (hf : Off a (stop a h n) f)
    (hc : 0≤C) (hs : Step C f) (x : R) :
    Box (C*h) (draw a h n f x-f x) := by
  by_cases hx : x≤a ∨ stop a h n≤x
  · rw [draw_off hh hf x hx,hf x hx]
    have := OrderedRing.mul_nonneg hc (by grind : 0≤h)
    unfold Box
    grind
  obtain ⟨l,p,q,hl,hr,hp,hq,he,hj⟩ := local_cell (x:=x) (a:=a) hh hn (by grind) (by grind)
  have h₁ : Box (C*h) (f l-f x) := by
    have := hs l x hl
    have := OrderedRing.mul_le_mul_of_nonneg_left (by grind : x-l≤h) hc
    unfold Box at *
    grind
  have h₂ : Box (C*h) (f (l+h)-f x) := by
    have := hs x (l+h) hr
    have := OrderedRing.mul_le_mul_of_nonneg_left (by grind : l+h-x≤h) hc
    unfold Box at *
    grind
  have hu := congrArg (fun z => z*f x) he
  have hm := mix hp hq he h₁ h₂
  rw [hj]
  unfold Box at *
  grind

theorem inner_step (hh : 0<h) (hs : Step C f)
    (hl : a≤x) (hxy : x≤y) (hr : y≤stop a h n) :
    Box (C*(y-x)) (draw a h n f x-draw a h n f y) := by
  induction n generalizing a x with
  | zero =>
    rw [stop_zero] at hr
    rw [show x=y by grind]
    unfold Box
    grind
  | succ n ih =>
    rw [stop_succ] at hr
    have hi {z : R} (hz : x≤z) (hz' : z≤a+h) :
        Box (C*(z-x)) (draw a h (n+1) f x-draw a h (n+1) f z) := by
      have h₁ := hs a (a+h) (by grind)
      have h₂ := box_mul (by unfold Box;grind : Box (z-x) (z-x)) h₁
      have he := Field.mul_inv_cancel (by grind : h≠0)
      rw [draw_head hl (by grind) hh,draw_head (by grind) hz' hh]
      unfold Box at *
      constructor <;> apply le_mul_cancel hh <;> grind
    by_cases hy : y≤a+h
    · exact hi hxy hy
    have hy' : a+h≤y := by grind
    by_cases hx : a+h≤x
    · rw [draw_tail hx,draw_tail hy']
      exact ih hx hxy hr
    have h₁ := hi (by grind : x≤a+h) (by grind)
    have h₂ := ih (a:=a+h) (x:=a+h) (by grind) hy' hr
    rw [draw_tail (by grind : a+h≤a+h)] at h₁
    rw [draw_tail hy']
    unfold Box at *
    grind

theorem extend_step (hc : 0≤C) (hf : Off a u f)
    (hs : ∀ x y, a≤x → x≤y → y≤u → Box (C*(y-x)) (f x-f y)) : Step C f := by
  intro x y hxy
  have hl : f a=0 := hf _ (Or.inl (by grind))
  have hr : f u=0 := hf _ (Or.inr (by grind))
  have hn := OrderedRing.mul_nonneg hc (by grind : 0≤y-x)
  by_cases hx : x≤a ∨ u≤x
  · rw [hf _ hx]
    by_cases hy : y≤a ∨ u≤y
    · rw [hf _ hy]
      unfold Box
      grind
    have := hs a y (by grind) (by grind) (by grind)
    have := OrderedRing.mul_le_mul_of_nonneg_left (by grind : y-a≤y-x) hc
    unfold Box at *
    grind
  by_cases hy : y≤a ∨ u≤y
  · rw [hf _ hy]
    have := hs x u (by grind) (by grind) (by grind)
    have := OrderedRing.mul_le_mul_of_nonneg_left (by grind : u-x≤y-x) hc
    unfold Box at *
    grind
  exact hs x y (by grind) hxy (by grind)

theorem draw_step (hh : 0<h) (hf : Off a (stop a h n) f)
    (hc : 0≤C) (hs : Step C f) : Step C (draw a h n f) :=
  extend_step hc (draw_off hh hf) (fun _ _ => inner_step hh hs)

theorem Step.lip (h : Step C f) (hc : 0≤C) (hb : Box b (x-y)) :
    Box (C*b) (f x-f y) := by
  by_cases hxy : x≤y
  · have := h _ _ hxy
    have := OrderedRing.mul_le_mul_of_nonneg_left
      (by unfold Box at hb;grind : y-x≤b) hc
    unfold Box at *
    grind
  have := h y x (by grind)
  have := OrderedRing.mul_le_mul_of_nonneg_left hb.2 hc
  unfold Box at *
  grind

def count (n : Nat) := 2*2^n

theorem count_pos (n : Nat) : 0<count n := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))

theorem mesh_length (r : R) (n : Nat) : cnt R (count n)*width r n=2*r := by
  induction n with
  | zero =>
    rw [show count 0=2 by rfl,CapShift101.width, cnt_succ, cnt_succ,cnt_zero]
    grind
  | succ n ih =>
    have h : count (n+1)=count n+count n := by unfold count;rw [Nat.pow_succ];omega
    rw [h,cnt_add,CapShift101.width]
    have := halve (width r n)
    grind

theorem mesh_stop (r : R) (n : Nat) : stop (-r) (width r n) (count n)=r := by
  unfold stop
  rw [mesh_length]
  grind

end
end CapMesh101

#print axioms CapMesh101.approx
#print axioms CapMesh101.stay
#print axioms CapMesh101.draw_step
#print axioms CapMesh101.mesh_stop
