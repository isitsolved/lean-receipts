import CapLocal101

/-!
# Local uniformity in the physical chart

The offset coordinates are X = a π_t(z−c), Y = d π_u(z−c).
Inverting the two linear forms transfers the tensor-tent theorem back
to compactly supported physical tests. Independent nonzero scalar
normalizations are allowed for both pullbacks.
-/
namespace CapPhysical101
open Lean.Grind CapChart101 CapRank101 CapBinary101 CapWide101 CapProjection101
  CapShift101 CapSupport101 CapSlide101 CapJet101
noncomputable section
open Classical
set_option maxHeartbeats 950000
variable {R : Type} [Field R] [LE R] [LT R]
  [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

open CapHats101 CapSlice101
variable {f g X Y : R → R → R} {D I : (R → R → R) → R}
  {c : R×R} {C E r t u a d K J L ρ : R}

def axis (c : R×R) (t a m b : R) := a*(proj t (m,b)-proj t c)

def pull (c : R×R) (t u a d K : R) (D : (R → R → R) → R) (F : R → R → R) :=
  K * D (fun m b => F (axis c t a m b) (axis c u d m b))

def Patch (c : R×R) (ρ : R) (f : R → R → R) :=
  ∀ m b, f m b ≠ 0 → Box ρ (m-c.1) ∧ Box ρ (b-c.2)

def Here (D I : (R → R → R) → R) (c : R×R) (ρ k : R) :=
  ∀ {C f}, Lip C f → Patch c ρ f → D f=k*I f

def first (c : R×R) (t u a d x y : R) :=
  c.1+(t-u)⁻¹*(a⁻¹*x-d⁻¹*y)
def second (c : R×R) (t u a d x y : R) :=
  c.2+(a⁻¹*x-t*(first c t u a d x y - c.1))

structure Chart (t u a d L : R) : Prop where
  left : Box 1 t
  right : Box 1 u
  one : Box L a
  two : Box L d
  slope : t≠u
  x : a≠0
  y : d≠0

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Chart.forward (h : Chart t u a d L) (c : R×R) (m b : R) :
    first c t u a d (axis c t a m b) (axis c u d m b)=m ∧
    second c t u a d (axis c t a m b) (axis c u d m b)=b := by
  have he := Field.mul_inv_cancel (by have := h.slope;grind : t-u≠0)
  have hx := Field.mul_inv_cancel h.x
  have hy := Field.mul_inv_cancel h.y
  unfold second first axis proj
  grind

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Chart.back (h : Chart t u a d L) (c : R×R) (x y : R) :
    axis c t a (first c t u a d x y) (second c t u a d x y)=x ∧
    axis c u d (first c t u a d x y) (second c t u a d x y)=y := by
  have he := Field.mul_inv_cancel (by have := h.slope;grind : t-u≠0)
  have hx := Field.mul_inv_cancel h.x
  have hy := Field.mul_inv_cancel h.y
  unfold axis proj second first
  grind

theorem axis_control (ht : Box 1 t) (ha : Box L a) (c : R×R)
    {m b : R} (hm : Box ρ (m-c.1)) (hb : Box ρ (b-c.2)) :
    Box (2*L*ρ) (axis c t a m b) := by
  have h₁ := box_mul ht hm
  have h₂ : Box (2*ρ) (proj t (m,b)-proj t c) := by
    unfold proj
    unfold Box at *
    grind
  have := box_mul ha h₂
  unfold axis
  unfold Box at *
  grind

theorem lip_axis (ht : Box 1 t) (ha : Box L a) (c : R×R) :
    Lip (2*L) (axis c t a) := by
  refine ⟨by unfold Box at ha;grind,?_⟩
  intro m b p q ε hm hb
  have h₁ := axis_control ht ha (p,q) hm hb
  unfold axis proj at *
  unfold Box at *
  grind

theorem lip_first (c : R×R) (t u a d : R) :
    ∃ M, Lip M (first c t u a d) := by
  refine ⟨(1+(t-u)⁻¹*(t-u)⁻¹)*(2+a⁻¹*a⁻¹+d⁻¹*d⁻¹),?_⟩
  have h₁ := sq_nonneg (t-u)⁻¹
  have h₂ := sq_nonneg a⁻¹
  have h₃ := sq_nonneg d⁻¹
  refine ⟨OrderedRing.mul_nonneg (by grind) (by grind),?_⟩
  intro x y p q ε hx hy
  have h₄ := box_mul (scalar_box a⁻¹) hx
  have h₅ := box_mul (scalar_box d⁻¹) hy
  have h₆ : Box ((2+a⁻¹*a⁻¹+d⁻¹*d⁻¹)*ε) (a⁻¹*(x-p)-d⁻¹*(y-q)) := by
    unfold Box at *
    grind
  have := box_mul (scalar_box (t-u)⁻¹) h₆
  unfold first
  unfold Box at *
  grind

theorem lip_second (c : R×R) (t u a d : R) :
    ∃ M, Lip M (second c t u a d) := by
  obtain ⟨M,hM⟩ := lip_first c t u a d
  refine ⟨1+a⁻¹*a⁻¹+(1+t*t)*M,?_⟩
  have := sq_nonneg a⁻¹
  have := OrderedRing.mul_nonneg (by have := sq_nonneg t;grind : 0≤1+t*t) hM.1
  refine ⟨by grind,?_⟩
  intro x y p q ε hx hy
  have h₁ := box_mul (scalar_box a⁻¹) hx
  have h₂ := box_mul (scalar_box t) (hM.2 _ _ _ _ _ hx hy)
  unfold second
  unfold Box at *
  grind

theorem chain {A B : R} (hx : Lip A X) (hy : Lip B Y) (hf : Lip C f) :
    Lip (C*(A+B)) (fun x y => f (X x y) (Y x y)) := by
  have hp := hx.1
  have hq := hy.1
  refine ⟨OrderedRing.mul_nonneg hf.1 (by grind),?_⟩
  intro x y p q ε h₁ h₂
  have h₃ := (hx.weaken (by grind : A≤A+B)).2 _ _ _ _ _ h₁ h₂
  have h₄ := (hy.weaken (by grind : B≤A+B)).2 _ _ _ _ _ h₁ h₂
  have := hf.2 _ _ _ _ _ h₃ h₄
  unfold Box at *
  grind

theorem Chart.algebra (h : Chart t u a d L) (hd : Algebra D) (c : R×R) (K : R) :
    Algebra (pull c t u a d K D) := by
  have hx := lip_axis h.left h.one c
  have hy := lip_axis h.right h.two c
  constructor
  · intro C E f g hf hg
    unfold pull
    rw [hd.add (chain hx hy hf) (chain hx hy hg)]
    grind
  · intro C f hf b
    unfold pull
    rw [hd.scale (chain hx hy hf)]
    grind

theorem Chart.support (h : Chart t u a d L) (c : R×R) (r : R) :
    ∃ s : R, 0<s ∧ ∀ {f}, Local r f →
    Local s (fun m b => f (axis c t a m b) (axis c u d m b)) := by
  obtain ⟨A,hA⟩ := lip_first c t u a d
  obtain ⟨B,hB⟩ := lip_second c t u a d
  let M := (A+B)*(1+r*r)
  have hh : 0≤M :=
    OrderedRing.mul_nonneg (by have := hA.1;have := hB.1;grind)
      (by have := sq_nonneg r;grind)
  have h₁ := sq_nonneg c.1
  have h₂ := sq_nonneg c.2
  refine ⟨M+(2+c.1*c.1+c.2*c.2),by grind,?_⟩
  intro f hf m b hn
  obtain ⟨h₃,h₄⟩ := hf _ _ hn
  have hm := (hA.weaken (by have := hB.1;grind : A≤A+B)).2
    (axis c t a m b) (axis c u d m b) 0 0 (1+r*r)
    (by have := scalar_box r;unfold Box at *;grind)
    (by have := scalar_box r;unfold Box at *;grind)
  have hb := (hB.weaken (by have := hA.1;grind : B≤A+B)).2
    (axis c t a m b) (axis c u d m b) 0 0 (1+r*r)
    (by have := scalar_box r;unfold Box at *;grind)
    (by have := scalar_box r;unfold Box at *;grind)
  rw [(h.forward c m b).1,show first c t u a d 0 0=c.1 by unfold first;grind] at hm
  rw [(h.forward c m b).2,show second c t u a d 0 0=c.2 by unfold second first;grind] at hb
  have := scalar_box c.1
  have := scalar_box c.2
  unfold M
  unfold Box at *
  grind

theorem Chart.stable (h : Chart t u a d L) (hs : ∀ s : R, 0<s → Stable s D)
    (c : R×R) (K r : R) : Stable r (pull c t u a d K D) := by
  intro C f F hf hl hF hL ht
  obtain ⟨s,ps,loc⟩ := h.support c r
  have hx := lip_axis h.left h.one c
  have hy := lip_axis h.right h.two c
  apply (tend_const K).mul
  apply hs s ps (chain hx hy hf) (loc hl) (fun n => chain hx hy (hF n)) (fun n => loc (hL n))
  intro ε hε
  obtain ⟨k,hk⟩ := ht ε hε
  exact ⟨k,fun n hn m b => hk n hn _ _⟩

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem Chart.unwind (h : Chart t u a d L) (c : R×R) (K : R) (D : (R → R → R) → R)
    (f : R → R → R) :
    pull c t u a d K D (fun x y => f (first c t u a d x y) (second c t u a d x y))=K*D f := by
  have he : (fun m b => f
      (first c t u a d (axis c t a m b) (axis c u d m b))
      (second c t u a d (axis c t a m b) (axis c u d m b)))=f := by
    funext m b
    rw [(h.forward c m b).1,(h.forward c m b).2]
  unfold pull
  rw [he]

theorem Chart.localize (h : Chart t u a d L) (hl : Patch c ρ f) (hb : 4*L*ρ ≤ r) :
    Local (r/2) (fun x y => f (first c t u a d x y) (second c t u a d x y)) := by
  intro x y hn
  obtain ⟨hm,hb'⟩ := hl _ _ hn
  have h₁ := axis_control h.left h.one c hm hb'
  have h₂ := axis_control h.right h.two c hm hb'
  rw [(h.back c x y).1] at h₁
  rw [(h.back c x y).2] at h₂
  have := halve r
  unfold Box at *
  grind

theorem local_area (ha : Accumulates R) (hr : 0<r)
    (h : Chart t u a d L) (hb : 4*L*ρ ≤ r) (hk : K≠0)
    (hd : Algebra D) (hs : ∀ s : R, 0<s → Stable s D)
    (hi : Algebra I) (hv : ∀ s : R, 0<s → Stable s I)
    (ht : Independent r (pull c t u a d K D))
    (hu : Independent r (pull c t u a d J I))
    (hn : pull c t u a d J I (xy 0 r 0 r)≠0) :
    ∃ k, Here D I c ρ k := by
  obtain ⟨p,hp⟩ := CapLocal101.proportional ha hr (h.algebra hd c K) ht
    (h.stable hs c K r) (h.algebra hi c J) hu (h.stable hv c J r) hn
  refine ⟨K⁻¹*p*J,?_⟩
  intro C f hf hl
  obtain ⟨A,hA⟩ := lip_first c t u a d
  obtain ⟨B,hB⟩ := lip_second c t u a d
  have he := hp (chain hA hB hf) (h.localize hl hb)
  rw [h.unwind,h.unwind] at he
  have := Field.mul_inv_cancel hk
  grind

theorem Patch.weaken (hf : Patch c ρ f) (h : ρ≤r) : Patch c r f := by
  intro x y hn
  have := hf x y hn
  unfold Box at *
  grind

theorem Here.weaken {k : R} (hf : Here D I c r k) (h : ρ≤r) : Here D I c ρ k :=
  fun hu hl => hf hu (hl.weaken h)

end
end CapPhysical101

#print axioms CapPhysical101.Chart.forward
#print axioms CapPhysical101.Chart.stable
#print axioms CapPhysical101.local_area
