import CapApproach101

/-!
# Exact tent calibration without a Jacobian or integration library

A local translation-invariant scalar functional obeys a parallelogram
identity on centered tent widths. Subtract the calibrated quadratic.
On the left half doubling divides the error bound by four; on the
right half reflection and the same identity divide it by 4/3.
-/
namespace CapQuadratic101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101
  CapRoot101 CapRound101 CapUI101 CapTest101 CapProduct101 CapSlice101
  CapSlide101 CapScalar101 CapBump101 CapWindow101 CapJet101 CapAverage101
  CapActive101 CapRegular101 CapHats101 CapPhysical101 CapApproach101

variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
  {x y z r s d B K h ε : R} {F : R → R}

theorem squeeze (ha : Accumulates R) {P : R → Prop}
    (hp : P B) (step : ∀ b, P b → ∃ d : R, 4*d ≤ 3*b ∧ P d)
    (covers : ∀ b, P b → Box b x) : x=0 := by
  apply zero_box
  intro e he
  apply Classical.byContradiction
  intro hn
  have big (b : R) (hb : P b) : e < b := by
    have := covers b hb
    unfold Box at *
    grind
  have hB := big B hp
  have bound (n : Nat) : ∃ d : R, P d ∧ 4*d+e*cnt R n ≤ 4*B := by
    induction n with
    | zero => exact ⟨B,hp,by rw [cnt_zero]; grind⟩
    | succ n ih =>
      obtain ⟨b,hb,le⟩ := ih
      obtain ⟨d,hd,h⟩ := step b hb
      have := big b hb
      exact ⟨d,h,by rw [cnt_succ]; grind⟩
  have hq := Field.div_mul_cancel (x := e) (by grind : 4*B≠0)
  have h₀ : 0 < e/(4*B) := by
    apply Classical.byContradiction
    intro h
    have := OrderedRing.mul_le_mul_of_nonneg_right
      (by grind : e/(4*B) ≤ 0) (by grind : 0 ≤ 4*B)
    grind
  obtain ⟨n,hN⟩ := ha _ h₀
  rw [← mul_cnt] at hN
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hN (by grind : 0 ≤ 4*B)
  have h₂ := congrArg (fun z => z*cnt R n) hq
  obtain ⟨d,hd,hh⟩ := bound n
  have := big d hd
  grind

def Law (r : R) (F : R → R) :=
  F 0=0 ∧ ∀ x y, 0 ≤ y → y ≤ x → x+y ≤ r →
    F (x+y)+F (x-y)=2*F x+2*F y

def Small (r B : R) (F : R → R) := ∀ x, 0 ≤ x → x ≤ r → Box B (F x)

theorem shrink (h : Law r F) (hf : F r=0) (hr : 0 ≤ r) (hb : Small r B F) :
    Small r (3*B/4) F := by
  have hd : 3*B/4*4=3*B := Field.div_mul_cancel (by grind)
  obtain ⟨h₀,h⟩ := h
  have hB : 0 ≤ B := by have := hb 0 (by grind) hr; unfold Box at *; grind
  have hh {x : R} (hx : 0 ≤ x) (hx' : x+x ≤ r) : Box B (4*F x) := by
    have hm := h x x hx (by grind) hx'
    rw [show x-x=0 by grind,h₀] at hm
    have := hb (x+x) (by grind) hx'
    clear h hb
    unfold Box at *
    grind
  intro x hx hx'
  by_cases hl : x+x ≤ r
  · have := hh hx hl
    clear h hb hh
    unfold Box at *
    grind
  have h₁ := hh (by grind : 0 ≤ r-x) (by grind)
  clear hh
  have h₂ := h x (r-x) (by grind) (by grind) (by grind)
  clear h
  rw [show x+(r-x)=r by grind,hf] at h₂
  have h₃ := hb (x-(r-x)) (by grind) (by grind)
  clear hb
  unfold Box at *
  grind

theorem quadratic (ha : Accumulates R) (hr : 0 < r) (h : Law r F)
    (hb : Small r B F) (hx : 0 ≤ x) (hx' : x ≤ r) :
    r*r*F x=x*x*F r := by
  let G := fun u => r*r*F u-u*u*F r
  have hg : Law r G := by
    constructor
    · unfold G; rw [h.1]; grind
    · intro u v hv hu hu'
      have := congrArg (fun x => r*r*x) (h.2 u v hv hu hu')
      unfold G
      grind
  have hg' : G r=0 := by unfold G; grind
  have hr' : 0 ≤ r := by grind
  have hh : Small r (2*r*r*B) G := by
    intro u hu hu'
    have hx : Box r u := by unfold Box; grind
    have hy : Box r r := by unfold Box; grind
    have := box_mul (box_mul hy hy) (hb u hu hu')
    have := box_mul (box_mul hx hx) (hb r hr' (by grind))
    unfold G
    unfold Box at *
    grind
  have he : G x=0 := by
    apply squeeze ha (P := fun c => Small r c G) hh
    · intro b h₁
      exact ⟨3*b/4,by have := Field.div_mul_cancel (x := 3*b) (by grind : (4:R)≠0); grind,
        shrink hg hg' hr' h₁⟩
    · intro b h₁
      exact h₁ x hx hx'
  unfold G at he
  grind

def Good (f : R → R) := ∃ U, Bound U f

def Rim (r : R) (f : R → R) := ∀ x, f x≠0 → Box r x

structure Func (r K : R) (T : (R → R) → R) : Prop where
  nonneg : 0 ≤ K
  add : ∀ {f g}, Good f → Good g → T (fun x => f x+g x)=T f+T g
  scale : ∀ {f}, Good f → ∀ u, T (fun x => u*f x)=u*T f
  bound : ∀ {f g b}, Good f → Good g → (∀ x, Box b (f x-g x)) → Box (K*b) (T f-T g)
  move : ∀ {f g}, Good f → Good g → Rim r f → Rim r g →
    ∀ s, (∀ x, f x=g (x+s)) → T f=T g

theorem good_tent (s : R) (hh : 0 ≤ h) : Good (tent s h) := by
  refine ⟨1+h,?_,?_⟩
  · intro x
    have := tent_bounds hh s x
    unfold Box
    grind
  · intro x y d hd
    have := tent_lip s h hd
    have := OrderedRing.mul_nonneg hh (by unfold Box at hd; grind : 0 ≤ d)
    unfold Box at *
    grind

theorem good_bump (s : R) (he : 0 < ε) (hh : 0 ≤ h) : Good (bump ε s h) := by
  refine ⟨8+h+2*ε,?_,?_⟩
  · intro x
    have := tent_bounds hh s x
    have := bump_approx he hh s x
    unfold Box at *
    grind
  · intro x y d hd
    have := bump_diff he hd s h
    have := OrderedRing.mul_nonneg (by grind : 0 ≤ h+2*ε) (by unfold Box at hd; grind : 0 ≤ d)
    unfold Box at *
    grind

theorem good_add {f g : R → R} (hf : Good f) (hg : Good g) : Good (fun x => f x+g x) := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  refine ⟨C+D,?_,?_⟩
  · intro x
    have := hC.size x
    have := hD.size x
    unfold Box at *
    grind
  · intro x y d hd
    have := hC.diff x y d hd
    have := hD.diff x y d hd
    unfold Box at *
    grind

theorem rim_tent (hs : Box (r-h) s) : Rim r (tent s h) := by
  intro x hx
  have := tent_mem hx
  unfold Box at *
  grind

theorem rim_bump (he : 0 < ε) (hh : 0 ≤ h) (hs : Box (r-h-ε) s) :
    Rim r (bump ε s h) := by
  intro x hx
  have := bump_support he hh hx
  unfold Box at *
  grind

theorem parallelogram (x y z : R) (hy : 0 ≤ y) (hx : y ≤ x) :
    tent 0 (x+y) z+tent 0 (x-y) z=
      (tent y x z+tent (-y) x z)+(tent 0 y z+tent 0 y z) := by
  rw [tent_pos (by grind : 0 ≤ x+y),tent_pos (by grind : 0 ≤ x-y),
      tent_pos (by grind : 0 ≤ x) y,tent_pos (by grind : 0 ≤ x) (-y),tent_pos hy]
  grind

theorem smooth_half (he : 0 < ε) (x : R) :
    smooth ε x+smooth ε x=smooth (ε/2) (x-ε/2)+smooth (ε/2) (x+ε/2) := by
  have hh := halve ε
  have hp : 0 < ε/2 := by grind
  have h₁ := smooth_id he x
  have h₂ := smooth_id hp (x-ε/2)
  have h₃ := smooth_id hp (x+ε/2)
  rw [show x-ε/2+ε/2=x by grind,show x-ε/2-ε/2=x-ε by grind] at h₂
  rw [show x+ε/2-ε/2=x by grind,show x+ε/2+ε/2=x+ε by grind] at h₃
  have h₄ := Field.mul_inv_cancel (by grind : ε≠0)
  have h₅ := congrArg (fun t => t*ε⁻¹) h₁
  have h₆ := congrArg (fun t => t*ε⁻¹) h₂
  have h₇ := congrArg (fun t => t*ε⁻¹) h₃
  grind

theorem bump_half (he : 0 < ε) (x h : R) :
    bump ε 0 h x+bump ε 0 h x=bump (ε/2) (ε/2) h x+bump (ε/2) (-(ε/2)) h x := by
  have := smooth_half he (x+h)
  have := smooth_half he x
  have := smooth_half he (x-h)
  unfold bump
  grind

namespace Func

variable {T : (R → R) → R} (H : Func r K T)
include H

theorem tent_shift (hh : 0 ≤ h) (hs : Box (r-h) s) : T (tent s h)=T (tent 0 h) := by
  apply H.move (good_tent s hh) (good_tent 0 hh) (rim_tent hs)
    (rim_tent (by unfold Box at *; grind)) (-s)
  intro x
  rw [tent_pos hh,tent_pos hh]
  grind

theorem bump_shift (he : 0 < ε) (hh : 0 ≤ h) (hs : Box (r-h-ε) s) :
    T (bump ε s h)=T (bump ε 0 h) := by
  apply H.move (good_bump s he hh) (good_bump 0 he hh) (rim_bump he hh hs)
    (rim_bump he hh (by unfold Box at *; grind)) (-s)
  intro x
  unfold bump
  grind

theorem tent_law : Law r (fun x => T (tent 0 x)) := by
  constructor
  · have h₀ : (fun x => (0:R)*tent 0 0 x)=tent 0 0 := by
      funext x
      have := tent_bounds (by grind : (0:R) ≤ 0) 0 x
      grind
    have := H.scale (good_tent 0 (by grind : (0:R) ≤ 0)) 0
    rw [h₀] at this
    grind
  · intro x y hy hx hr
    have hx' : 0 ≤ x := by grind
    have h₀ := good_tent 0 hy
    have h₁ := good_tent y hx'
    have h₂ := good_tent (-y) hx'
    have ht := congrArg T (funext (fun z => parallelogram x y z hy hx))
    rw [H.add (good_tent 0 (by grind : 0 ≤ x+y)) (good_tent 0 (by grind : 0 ≤ x-y)),
        H.add (good_add h₁ h₂) (good_add h₀ h₀),H.add h₁ h₂,H.add h₀ h₀,
        H.tent_shift hx' (by unfold Box; grind : Box (r-x) y),
        H.tent_shift hx' (by unfold Box; grind : Box (r-x) (-y))] at ht
    grind

theorem tent_bound : Small r (K*r) (fun x => T (tent 0 x)) := by
  intro x hx hx'
  have h₀ : T (tent 0 0)=0 := H.tent_law.1
  have h := H.bound (good_tent 0 hx) (good_tent 0 (by grind : (0:R) ≤ 0)) (b := r)
    (fun z => by
      have := tent_bounds hx 0 z
      have := tent_bounds (by grind : (0:R) ≤ 0) 0 z
      unfold Box
      grind)
  unfold Box at *
  grind

theorem tent_value (ha : Accumulates R) (hr : 0 < r)
    (hh : 0 ≤ h) (hs : Box (r-h) s) :
    r*r*T (tent s h)=h*h*T (tent 0 r) := by
  rw [H.tent_shift hh hs]
  exact quadratic ha hr H.tent_law H.tent_bound hh (by unfold Box at hs; grind)

theorem bump_halves (he : 0 < ε) (hh : 0 ≤ h) (hr : h+ε ≤ r) :
    T (bump ε 0 h)=T (bump (ε/2) 0 h) := by
  have hd := halve ε
  have hp : 0 < ε/2 := by grind
  have h₀ := good_bump 0 he hh
  have ht := congrArg T (funext (fun x => bump_half he x h))
  rw [H.add h₀ h₀,H.add (good_bump (ε/2) hp hh) (good_bump (-(ε/2)) hp hh),
      H.bump_shift hp hh (by unfold Box; grind : Box (r-h-ε/2) (ε/2)),
      H.bump_shift hp hh (by unfold Box; grind : Box (r-h-ε/2) (-(ε/2)))] at ht
  grind

theorem bump_tent (ha : Accumulates R) (he : 0 < ε) (hh : 0 ≤ h) (hr : h+ε ≤ r) :
    T (bump ε 0 h)=T (tent 0 h) := by
  let P := fun b => ∃ d : R, 0 < d ∧ h+d ≤ r ∧
    T (bump d 0 h)=T (bump ε 0 h) ∧ b=K*(2*d)
  have h₀ : P (K*(2*ε)) := ⟨ε,he,hr,rfl,rfl⟩
  have h₁ (b : R) (hb : P b) : ∃ d : R, 4*d ≤ 3*b ∧ P d := by
    obtain ⟨d,hd,hh',he',hb⟩ := hb
    have := OrderedRing.mul_nonneg H.nonneg (by grind : 0 ≤ d)
    have := halve d
    exact ⟨K*(2*(d/2)),by grind,d/2,by grind,by grind,
      (H.bump_halves hd hh hh').symm.trans he',rfl⟩
  have h₂ (b : R) (hb : P b) : Box b (T (bump ε 0 h)-T (tent 0 h)) := by
    obtain ⟨d,hd,_,he',hb⟩ := hb
    rw [← he',hb]
    exact H.bound (good_bump 0 hd hh) (good_tent 0 hh) (bump_approx hd hh 0)
  have := squeeze ha h₀ h₁ h₂
  grind

theorem bump_value (ha : Accumulates R) (hr : 0 < r)
    (he : 0 < ε) (hh : 0 ≤ h) (hs : Box (r-h-ε) s) :
    r*r*T (bump ε s h)=h*h*T (tent 0 r) := by
  rw [H.bump_shift he hh hs,H.bump_tent ha he hh (by unfold Box at *; grind)]
  exact H.tent_value ha hr hh (by unfold Box at *; grind)

end Func


end CapQuadratic101

#print axioms CapQuadratic101.squeeze
#print axioms CapQuadratic101.quadratic
#print axioms CapQuadratic101.Func.tent_law
#print axioms CapQuadratic101.Func.tent_value
#print axioms CapQuadratic101.Func.bump_halves
#print axioms CapQuadratic101.Func.bump_tent
#print axioms CapQuadratic101.Func.bump_value
