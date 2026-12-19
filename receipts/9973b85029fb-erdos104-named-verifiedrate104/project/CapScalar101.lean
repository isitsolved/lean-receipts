import CapSlice101

/-!
# Scalar divided differences suffice for actual paired offset tests

The only regularity required of a scalar compactly supported offset bump
is the zeroth, first and rectangular second finite-difference bounds in
Shape. Angular weights need only a first difference. The constants
are uniform over offset centers and over the actual finite meshes.
-/
namespace CapScalar101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101
  CapRoot101 CapRound101 CapUI101 CapTest101 CapProduct101 CapSlice101

variable {V I R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] {η A δ : R} {D d m₀ : Nat}
  {v : View V I R η A D d m₀} {p : Prepared v}
  {a root : Tag} {i j : Role} {B C E M : R} {L G : Tag → R}
  {f g H K : R → R} {u c z : R×R}

structure Slope (f : R → R) (C : R) : Prop where
  terminal : f 2=0
  size : ∀ x, Box 1 x → Box C (f x)
  diff : ∀ x y, Box 1 x → Box 1 y → x ≤ y → Box (C*(y-x)) (f x-f y)

structure Shape (g : R → R) (M : R) : Prop where
  size : ∀ x, Box M (g x)
  diff : ∀ x y b, Box b (x-y) → Box (M*b) (g x-g y)
  mixed : ∀ x u v b d, Box b u → Box d v →
    Box (M*b*d) (g x-g (x+u)-(g (x+v)-g (x+u+v)))

theorem tensor (hf : Slope f C) (hg : Slope g E) :
    Test (fun x y => f x*g y) (C*E) := by
  refine ⟨fun y => by rw [hf.terminal]; grind,fun x => by rw [hg.terminal]; grind,
    fun x y hx hy => box_mul (hf.size _ hx) (hg.size _ hy),?_,?_,?_⟩
  · intro x x' y hx hx' hy h
    have := box_mul (hf.diff _ _ hx hx' h) (hg.size _ hy)
    unfold Box at *
    grind
  · intro x y y' hx hy hy' h
    have := box_mul (hf.size _ hx) (hg.diff _ _ hy hy' h)
    unfold Box at *
    grind
  · intro x x' y y' hx hx' hy hy' h h'
    have := box_mul (hf.diff _ _ hx hx' h) (hg.diff _ _ hy hy' h')
    unfold Box at *
    grind

theorem tensor_change {F G : R → R} {t : R}
    (hf : Slope F C) (hg : Slope g E)
    (h₁ : Slope (fun x => f x-F x) (C*t))
    (h₂ : Slope (fun y => g y-G y) (E*t)) :
    Test (fun x y => f x*g y-F x*G y) (2*C*E*t) := by
  have ha := tensor h₁ hg
  have hb := tensor hf h₂
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro y
    have := hf.terminal
    have := h₁.terminal
    grind
  · intro x
    have := hg.terminal
    have := h₂.terminal
    grind
  · intro x y hx hy
    have h := ha.size _ _ hx hy
    have h' := hb.size _ _ hx hy
    unfold Box at *
    grind
  · intro x x' y hx hx' hy h
    have h₃ := ha.dx _ _ _ hx hx' hy h
    have h₄ := hb.dx _ _ _ hx hx' hy h
    unfold Box at *
    grind
  · intro x y y' hx hy hy' h
    have h₃ := ha.dy _ _ _ hx hy hy' h
    have h₄ := hb.dy _ _ _ hx hy hy' h
    unfold Box at *
    grind
  · intro x x' y y' hx hx' hy hy' h h'
    have h₃ := ha.mixed _ _ _ _ hx hx' hy hy' h h'
    have h₄ := hb.mixed _ _ _ _ hx hx' hy hy' h h'
    unfold Box at *
    grind

def tube (H f : R → R) (c : R×R) (x y : R) := H x*f (y-proj x c)
def sample (H f : R → R) (c u : R×R) (x : R) := tube H f c x (proj x u)

def Near (t : R) (u z : R×R) :=
  Box t (u.1-z.1) ∧ Box t (u.2-z.2)

variable {x y t : R}

theorem proj_near (hu : Near t u z) (hx : Box 1 x) :
    Box (2*t) (proj x u-proj x z) := by
  have := box_mul hu.1 hx
  unfold Near Box at hu
  unfold proj Box at *
  grind

theorem proj_slope (hu : Near t u z) (h : x ≤ y) :
    Box (t*(y-x)) ((proj x u-proj x z)-(proj y u-proj y z)) := by
  have := box_mul hu.1 (show Box (y-x) (x-y) by unfold Box; grind)
  unfold Box proj at *
  grind

theorem base_sample (hH : Slope H C) (hf : Shape f M) (hc : Near 1 u c) :
    Slope (sample H f c u) (5*C*M) := by
  have hp := (hH.size 0 (by unfold Box; grind))
  have hq := hf.size 0
  have hn := OrderedRing.mul_nonneg (by unfold Box at hp; grind : 0 ≤ C)
    (by unfold Box at hq; grind : 0 ≤ M)
  refine ⟨?_,?_,?_⟩
  · unfold sample tube
    rw [hH.terminal]
    grind
  · intro x hx
    have := box_mul (hH.size x hx) (hf.size (proj x u-proj x c))
    unfold Box sample tube at *
    grind
  · intro x y hx hy h
    have h₁ := box_mul (hH.diff x y hx hy h) (hf.size (proj x u-proj x c))
    have h₂ := box_mul (hH.size y hy) (hf.diff _ _ _ (proj_slope hc h))
    have := OrderedRing.mul_nonneg hn (by grind : 0 ≤ y-x)
    unfold Box sample tube at *
    grind

theorem shape_change (hf : Shape f M) (hc : Near 1 z c) (hu : Near t u z)
    (hx : Box 1 x) (h : x ≤ y) :
    Box (3*M*t*(y-x)) ((f (proj x u-proj x c)-f (proj x z-proj x c))-
       (f (proj y u-proj y c)-f (proj y z-proj y c))) := by
  let a := proj x z-proj x c
  let b := proj x u-proj x z
  let e := (proj y z-proj y c)-a
  have hb := proj_near hu hx
  have he : Box (y-x) e := by
    have := proj_slope hc h
    unfold Box e a at *
    grind
  have hm := hf.mixed a b e _ _ hb he
  have h₁ : a+b=proj x u-proj x c := by unfold a b; grind
  have h₂ : a+e=proj y z-proj y c := by unfold e; grind
  have h₃ : Box (t*(y-x)) ((a+b+e)-(proj y u-proj y c)) := by
    have := proj_slope hu h
    unfold Box e a b at *
    grind
  have h₄ := hf.diff _ _ _ h₃
  rw [h₁,h₂] at hm
  rw [h₁] at h₄
  unfold Box at hm h₄ ⊢
  unfold a at *
  grind

theorem sample_change (hH : Slope H C) (hf : Shape f M)
    (hc : Near 1 z c) (hu : Near t u z) :
    Slope (fun x => sample H f c u x-sample H f c z x) (5*C*M*t) := by
  refine ⟨?_,?_,?_⟩
  · unfold sample tube
    rw [hH.terminal]
    grind
  · intro x hx
    have h₁ : Box (2*t) ((proj x u-proj x c)-(proj x z-proj x c)) := by
      have := proj_near hu hx
      unfold Box at *
      grind
    have := box_mul (hH.size x hx) (hf.diff _ _ _ h₁)
    unfold Box sample tube at *
    grind
  · intro x y hx hy h
    have h₁ : Box (2*t) ((proj x u-proj x c)-(proj x z-proj x c)) := by
      have := proj_near hu hx
      unfold Box at *
      grind
    have h₂ := box_mul (hH.diff x y hx hy h) (hf.diff _ _ _ h₁)
    have h₃ := box_mul (hH.size y hy) (shape_change hf hc hu hx h)
    unfold Box sample tube at *
    grind

theorem near_norm {T : Tile R} (hc : Inside δ c) (hu : Half T u) :
    Near 1 (norm T u) c := by
  have hh := (norm_half hu.pos u).mpr hu
  unfold Half unit at hh
  simp only at hh
  unfold Near Box
  unfold Inside at hc
  grind

theorem norm_pair {T S : Tile R} (ht : 0 < T.side) (hu : Closed S u)
    (hz : Closed S z) : Near (S.side/T.side) (norm T u) (norm T z) := by
  have hp := closed_distance hu hz
  have he := norm_id ht u
  have he' := norm_id ht z
  have hf := Field.div_mul_cancel (x := S.side) (by grind : T.side ≠ 0)
  unfold square Box at hp
  unfold Near Box
  constructor <;> constructor <;> apply le_mul_cancel ht <;> grind

theorem normalized_test (hH : Slope H C) (hf : Shape f M)
    (hK : Slope K C) (hg : Shape g M)
    (hc : Inside δ c) (p : Prepared v) (root : Tag) :
    Smooth p root (2*(5*C*M)*(5*C*M)/(tile p.J 0 root).side)
      (kernel (tube H f c) (tube K g c) (tile p.J 0 root)) := by
  intro a ha t ht
  let S := tile p.J 0 a
  let T := tile p.J 0 root
  have hp : 0 < T.side := tile_pos p.gauge.pos 0 root
  have hu : Half S (v.pt t) := (mem_atTag.mp ht).2
  have hz : Half S S.lo := tile_lo p.gauge.pos 0 a
  have h₁ := near_norm hc (ha.half hu)
  have h₂ := near_norm hc (ha.half hz)
  have h₃ := norm_pair hp hu.closed hz.closed
  have hh := tensor_change (base_sample hH hf h₂) (base_sample hK hg h₁)
    (sample_change hH hf h₂ h₃) (sample_change hK hg h₂ h₃)
  have he : size p (2*(5*C*M)*(5*C*M)/T.side) a=2*(5*C*M)*(5*C*M)*(S.side/T.side) := by
    change 2*(5*C*M)*(5*C*M)/T.side*S.side=_
    rw [Field.div_eq_mul_inv,Field.div_eq_mul_inv]
    grind
  rw [he]
  exact hh

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem in_tube (H : R → R) (c : R×R)
    (hf : ∀ x, f x ≠ 0 → Box (η*δ) x) :
    Tube η δ c (tube H f c) := by
  intro t y _ h
  apply hf
  intro he
  unfold tube at h
  rw [he] at h
  grind

theorem empirical (ha : Accumulates R)
    (hs : Futures (counts p) p.E (tileScore p) L G)
    (hb : Before i j) (hc : Inside δ c) (hh : 0 < counts p a)
    (hH : Slope H C) (hf : Shape f M) (hf' : ∀ x, f x ≠ 0 → Box (η*δ) x)
    (hK : Slope K C) (hg : Shape g M) (hg' : ∀ x, g x ≠ 0 → Box (η*δ) x) :
    let err := total p a i (tube H f c) * total p a j (tube K g c) -
      baseline p a i j (tube H f c) (tube K g c)
    let U := 2*(5*C*M)*(5*C*M)
    err*err ≤ 18*U*U*counts p a*G a := by
  let U := 2*(5*C*M)*(5*C*M)
  have ht := tile_pos p.gauge.pos 0 a
  have he : U/(tile p.J 0 a).side*(tile p.J 0 a).side=U :=
    Field.div_mul_cancel (by grind)
  have hp : 0 ≤ U/(tile p.J 0 a).side := by
    have hu : 0 ≤ U := by unfold U; have := sq_nonneg (5*C*M); grind
    exact le_mul_cancel ht (by grind)
  have hm := slice ha hs hb hc (in_tube H c hf') (in_tube K c hg') hh hp
    (normalized_test hH hf hK hg hc p a)
  unfold size at hm
  rw [he] at hm
  exact hm

end CapScalar101

#print axioms CapScalar101.tensor_change
#print axioms CapScalar101.shape_change
#print axioms CapScalar101.sample_change
#print axioms CapScalar101.normalized_test
#print axioms CapScalar101.empirical
