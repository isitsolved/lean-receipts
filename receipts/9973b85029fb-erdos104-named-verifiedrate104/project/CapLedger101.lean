import CapCart101

/-!
# Almost-complete four-way rectangle systems

Two complementary packed rectangle masses u,v control their pointwise
geometric mean w. A quadratic loss in total w allows a linear loss in all
bounded tests. No measurable selection or infinite probability space.
-/
namespace CapLedger101
open Lean.Grind CapCart101 CapRank101 CapBinary101
noncomputable section
open Classical
set_option maxHeartbeats 1100000
variable {V H R : Type} [Field R] [LE R] [LT R]
  [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
variable {L : List H} {A B C D : Slice H V} {w u v : H → R} {t : R}

structure Link (L : List H) (w u v : H → R) : Prop where
  prod : ∀ z∈L, w z * w z = u z * v z
  pos : ∀ z∈L, 0 < u z
  u_le : mass L u ≤ 1
  v_le : mass L v ≤ 1

structure Full (L : List H) (w : H → R) (t : R) : Prop where
  pos : 0 < t
  small : t ≤ 1
  bound : 2 ≤ 2*mass L w + t*t

theorem square {a b c : R} (ha : 0<a) (he : c*c=a*b) (r : R) :
    2*r*c ≤ r*r*a + b := by
  apply le_mul_cancel ha
  have := sq_nonneg (r*a-c)
  grind

theorem quad_test {a b c x : R} (ha : 0<a) (he : c*c=a*b) (hx : 0≤x ∧ x≤1) (t : R) :
    2*c+2*t*(c*x-a*x) ≤ (1+t*t)*a+b ∧
    2*c+2*t*(a*x-c*x) ≤ (1+t*t)*a+b := by
  have h₁ := square ha he 1
  have h₂ := square ha he (1+t)
  have h₃ := square ha he (1-t)
  have hz := OrderedRing.mul_nonneg (sq_nonneg t) (by grind : 0≤a)
  have hb : 2*c ≤ (1+t*t)*a+b := by grind
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_right hb (by grind : 0≤1-x)
  have h₅ := OrderedRing.mul_le_mul_of_nonneg_right h₂ hx.1
  have h₆ := OrderedRing.mul_le_mul_of_nonneg_right h₃ hx.1
  grind

theorem Link.upper (h : Link L w u v) :
    2*mass L w ≤ mass L u + mass L v := by
  rw [←mass_mul,←mass_add]
  exact mass_le _ (fun z hz => by
    have := square (h.pos z hz) (h.prod z hz) 1
    grind)

theorem Link.total (h : Link L w u v) : mass L w ≤ 1 := by
  have := h.upper
  have := h.u_le
  have := h.v_le
  grind

theorem Link.cover (h : Link L w u v) (ht : Full L w t) :
    1 ≤ mass L u+t := by
  have := h.upper
  have := ht.bound
  have := h.v_le
  have := OrderedRing.mul_le_mul_of_nonneg_left ht.small (by have := ht.pos;grind : 0≤t)
  grind

theorem Link.transport (h : Link L w u v) (ht : Full L w t) {f : H → R}
    (hf : ∀ z∈L, 0≤f z ∧ f z≤1) :
    mass L (fun z => w z*f z) ≤ mass L (fun z => u z*f z)+t ∧
    mass L (fun z => u z*f z) ≤ mass L (fun z => w z*f z)+t := by
  have one (g : H → R)
      (hg : ∀ z∈L, 2*w z+2*t*g z ≤ (1+t*t)*u z+v z) :
      mass L g ≤ t := by
    have h₁ := mass_le L (f:=fun z => 2*w z+2*t*g z) (g:=fun z => (1+t*t)*u z+v z) hg
    rw [mass_add,mass_mul,mass_mul,mass_add,mass_mul] at h₁
    have hh := OrderedRing.mul_le_mul_of_nonneg_left h.u_le (by have := sq_nonneg t;grind : 0≤1+t*t)
    have := h.v_le
    have := ht.bound
    apply le_mul_cancel ht.pos
    grind
  have h₁ := one (fun z => w z*f z-u z*f z)
    (fun z hz => (quad_test (h.pos z hz) (h.prod z hz) (hf z hz) t).1)
  have h₂ := one (fun z => u z*f z-w z*f z)
    (fun z hz => (quad_test (h.pos z hz) (h.prod z hz) (hf z hz) t).2)
  rw [mass_sub] at h₁ h₂
  grind

end
end CapLedger101
#print axioms CapLedger101.Link.transport
