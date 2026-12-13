import CapVolumeIX101

/- Rank-one residual update of squared volumes, without determinants. -/
namespace CapProjectionIX101
open Lean.Grind Classical CapVal101 CapWindowIX101 CapAD101
open CapWide101 (cnt cnt_zero cnt_succ cnt_add cnt_mul cnt_nonneg cnt_pos cnt_mono)
noncomputable section
set_option maxHeartbeats 2200000
variable {R β γ α : Type} [Field R] {s : List β} {t : List γ}
  {x y u h : γ → R} {S B : List (γ → R)} {k a w : R}


theorem residual_scalar {a a' x y z X Y Z p q P u v r w W : R}
    (ha : a≠0) (hw : w≠0) (hd : a'*w=a*W) (he : a*(w-W)=u*u)
    (hx : w*X=w*x-v*u) (hy : w*Y=w*y-r*u) (hz : w*Z=w*z-v*r)
    (hp : p*a=x) (hq : q*a=y) (hP : P*a'=X) :
    W*(Z-P*Y)=W*(z-p*y)-(v-p*u)*(r-q*u) := by
  have h1 : a*W*P=w*x-v*u := by rw [←hd,←hx,←hP]; grind
  have h2 : a*w*(W*(Z-P*Y))=a*W*(w*Z)-(a*W*P)*(w*Y) := by grind
  rw [hz,h1,hy] at h2
  have h3 : a*w*(W*(Z-P*Y))=a*w*(W*(z-p*y)-(v-p*u)*(r-q*u)) := by
    rw [h2,←hp,←hq]
    have sub : u*u=a*(w-W) := he.symm
    grind
  have hh : a*w≠0 := by grind
  have cancel : ∀ b c : R, a*w*b=a*w*c → b=c := by
    intro b c heq
    have hi := Field.inv_mul_cancel hh
    calc
      b = (a*w)⁻¹*(a*w*b) := by grind
      _ = (a*w)⁻¹*(a*w*c) := by rw [heq]
      _ = c := by grind
  exact cancel _ _ h3

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

theorem drop_dot (t : List γ) (h x y : γ → R) :
    dot t (dropDir t h x) (dropDir t h y)=dot t x y-slope t h x*dot t y h := by
  rw [drop_gram t h x y,←slope_cancel t h y]
  grind


def Shift (t : List γ) (s : List β) (X Y : β → γ → R) (u : γ → R) (w : R) :=
  ∀ i ∈ s, ∀ j ∈ s, w*dot t (Y i) (Y j)=
    w*dot t (X i) (X j)-dot t (X i) u*dot t (X j) u

def nextW (t : List γ) (h u : γ → R) (w : R) :=
  w-dot t (unitRow t h) u*dot t (unitRow t h) u

variable {X Y : β → γ → R} {i : β}

theorem next_ok (root : CapRank101.PositiveRoots R) (hw : dot t u u<w) (hh : 0<dot t h h) :
    dot t (dropDir t h u) (dropDir t h u)<nextW t h u w := by
  have := norm_loss root hh u
  unfold nextW
  grind

theorem next_diff (root : CapRank101.PositiveRoots R) (hh : 0<dot t h h) (u : γ → R) (w : R) :
    dot t h h*(w-nextW t h u w)=dot t h u*dot t h u := by
  rw [nextW,unit_loss root hh,dot_flip t h u,←slope_cancel t h u]
  grind

theorem Shift.head (hxy : Shift t (i::s) X Y u w) (root : CapRank101.PositiveRoots R)
    (hh : 0<dot t (X i) (X i)) :
    dot t (Y i) (Y i)*w=dot t (X i) (X i)*nextW t (X i) u w := by
  have := hxy i (by simp) i (by simp)
  have := next_diff root hh u w
  grind

theorem Shift.tail (hxy : Shift t (i::s) X Y u w) (root : CapRank101.PositiveRoots R)
    (hh : 0<dot t (X i) (X i)) (hw : dot t u u<w) :
    Shift t s (dropDir t (X i) ∘ X) (dropDir t (Y i) ∘ Y)
      (dropDir t (X i) u) (nextW t (X i) u w) := by
  intro j hj k hk
  have hw' : w≠0 := by have := dot_pos t u; grind
  have hh' : dot t (X i) (X i)≠0 := by grind
  have hj' := List.mem_cons_of_mem i hj
  have hk' := List.mem_cons_of_mem i hk
  dsimp only [Function.comp]
  rw [drop_dot,drop_dot,drop_dot,drop_dot,dot_flip t u (X i)]
  exact residual_scalar hh' hw' (hxy.head root hh) (next_diff root hh u w)
    (hxy j hj' i (by simp)) (hxy k hk' i (by simp)) (hxy j hj' k hk')
    (slope_cancel _ _ _) (slope_cancel _ _ _) (slope_cancel _ _ _)

theorem Shift.volume (hxy : Shift t s X Y u w) (root : CapRank101.PositiveRoots R)
    (hv : 0<vol t (s.map X)) (hw : dot t u u<w) :
    w*vol t (s.map Y)=
      (w-projected t (orthoRows t (s.map X)) u)*vol t (s.map X) := by
  induction s generalizing X Y u w with
  | nil =>
    rw [List.map_nil,List.map_nil,ortho_nil,projected,fs_nil]
    grind
  | cons i s ih =>
    rw [List.map_cons] at hv
    obtain ⟨hh,hv'⟩ := vol_pos_cons hv
    have hd := hxy.head root hh
    have htail := hxy.tail root hh hw
    rw [List.map_map] at hv'
    have he := ih htail hv' (next_ok root hw hh)
    rw [List.map_cons,List.map_cons,vol_cons,vol_cons,projected_step,List.map_map,List.map_map]
    unfold nextW at hd he
    grind


def shrink (t : List γ) (u x : γ → R) :=
  fun i => x i-dot t x u/28*u i

theorem shrink_dot (hu : dot t u u=7) (x y : γ → R) :
    16*dot t (shrink t u x) (shrink t u y)=16*dot t x y-dot t x u*dot t y u := by
  have hx : dot t x u/28*28=dot t x u := Field.div_mul_cancel (by grind)
  have hy : dot t y u/28*28=dot t y u := Field.div_mul_cancel (by grind)
  unfold shrink
  rw [dot_sub,dot_subR,dot_subR,dot_flip t u y,hu]
  grind

theorem shrink_volume (root : CapRank101.PositiveRoots R) (hv : 0<vol t S)
    (hu : dot t u u=7) :
    16*vol t (S.map (shrink t u)) =
      (16-projected t (orthoRows t S) u)*vol t S := by
  have hxy : Shift t S id (shrink t u) u 16 := fun x _ y _ => shrink_dot hu x y
  simpa using hxy.volume root (by simpa using hv) (by grind)

theorem shrink_positive (root : CapRank101.PositiveRoots R) (hv : 0<vol t S)
    (hu : dot t u u=7) :
    0<vol t (S.map (shrink t u)) ∧ 9*vol t S ≤ 16*vol t (S.map (shrink t u)) := by
  have hl := projected_le root hv u
  have hw : 9 ≤ 16-projected t (orthoRows t S) u := by grind
  have hc := OrderedRing.mul_le_mul_of_nonneg_right hw (by grind : 0 ≤ vol t S)
  rw [←shrink_volume root hv hu] at hc
  exact ⟨by grind,hc⟩

theorem shrink_contract (hu : dot t u u=7) (x : γ → R) :
    dot t (shrink t u x) (shrink t u x) ≤ dot t x x := by
  have := shrink_dot hu x x
  have := sq_pos101 (dot t x u)
  grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem shrink_linear (t : List γ) (u x y : γ → R) (k : R) :
    shrink t u (fun i => x i-k*y i)=
      (fun i => shrink t u x i-k*shrink t u y i) := by
  funext i
  unfold shrink
  rw [dot_sub]
  grind

theorem normalized_witness (root : CapRank101.PositiveRoots R) {p n : Nat}
    (hn : ¬Balanced t S n p) :
    ∃ u : γ → R, dot t u u=7 ∧ 14*cnt R n < cnt R p*projected t S u := by
  obtain ⟨x,hx⟩ := Classical.not_forall.mp hn
  have pos : 0<dot t x x := by
    apply Classical.byContradiction
    intro h
    have := dot_pos t x
    have hz : dot t x x=0 := by grind
    have all : fs S (fun y => dot t x y * dot t x y)=0 := by
      apply fs_vanish
      intro y _
      rw [dot_flip t x y,dot_vanish hz y]
      grind
    rw [all,hz] at hx
    grind
  have hep : 0<7/dot t x x := by
    have := Field.div_mul_cancel (x:=(7:R)) (y:=dot t x x) (by grind)
    apply Classical.byContradiction
    intro hh
    have := OrderedRing.mul_le_mul_of_nonneg_right (by grind : 7/dot t x x ≤ 0)
      (by grind : 0 ≤ dot t x x)
    grind
  obtain ⟨k,_,hk⟩ := root (7/dot t x x) (by grind)
  have hke : k*k*dot t x x=7 := by rw [hk]; exact Field.div_mul_cancel (by grind)
  have hkp : 0<k*k := by grind
  refine ⟨scale k x,?_,?_⟩
  · rw [dot_scale,dot_scaleR]; grind
  have he : projected t S (scale k x) =
      k*k*fs S (fun y => dot t x y*dot t x y) := by
    unfold projected
    rw [←fs_mul]
    apply fs_congr
    intro y _
    rw [dot_scaleR,dot_flip t y x]
    grind
  rw [he]
  have step := OrderedRing.mul_lt_mul_of_pos_left
    (by grind : 2*cnt R n * dot t x x <
      cnt R p * fs S (fun y => dot t x y*dot t x y)) hkp
  rw [show 14*cnt R n=k*k*(2*cnt R n*dot t x x) by grind]
  grind

end
end CapProjectionIX101
#print axioms CapProjectionIX101.Shift.volume
#print axioms CapProjectionIX101.shrink_volume
#print axioms CapProjectionIX101.normalized_witness
