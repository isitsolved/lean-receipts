import Mathlib

/-!
# Sharp dimension bounds from Petz overlaps

Source tree adea852dae7b83f2e16bb6fd43adadd630dc578d.
The original modules follow in dependency order with their imports collected above.
-/

/- math/OverlapOrders.lean -/
section
/-!
# Lines adapted to arbitrary distinct overlap orders

The first 2n+1 orders interlace as a₀, b₀, a₁, ..., bₙ₋₁, aₙ.
Only this finite part of a and b enters the construction.
-/
namespace Theory.OverlapDimension.Bands
noncomputable section
set_option autoImplicit false

open Real Finset Filter Topology
open scoped Classical

structure Orders (n : ℕ) where
  a : ℕ → ℝ
  b : ℕ → ℝ
  first : 0 < a 0
  last : a n < 1
  steps : ∀ i < n, a i < b i ∧ b i < a (i+1)

namespace Orders

variable {n i j : ℕ} {s T : ℝ}
variable (R : Orders n)

theorem increasing (h : i ≤ j) (k : j ≤ n) : R.a i ≤ R.a j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    obtain ⟨u,v⟩ := R.steps j k
    exact (ih (by omega)).trans (u.trans v).le

theorem inside (h : i ≤ n) : 0 < R.a i ∧ R.a i < 1 :=
  ⟨R.first.trans_le (R.increasing (Nat.zero_le _) h), (R.increasing h le_rfl).trans_lt R.last⟩

def A : ℕ → ℝ
  | 0 => 4/(1-R.a 0)
  | i+1 => (A i + 4*R.a (i+1))/(1-R.a (i+1))

theorem pos (h : i ≤ n) : 0 < R.A i := by
  induction i with
  | zero => rw [A]; exact div_pos (by norm_num) (sub_pos.mpr (R.inside h).2)
  | succ i ih =>
    obtain ⟨u,v⟩ := R.inside h
    rw [A]
    exact div_pos (add_pos (ih (by omega)) (mul_pos (by norm_num) u)) (sub_pos.mpr v)

theorem start : R.a 0 * (R.A 0+2) < R.A 0 := by
  have k := (R.inside (Nat.zero_le n)).2
  have e : R.A 0 * (1-R.a 0) = 4 := by rw [A,div_mul_cancel₀ _ (sub_pos.mpr k).ne']
  linarith only [e,k]

def D (i : ℕ) : ℝ :=
  2 + (∑ j ∈ range (n-1), (R.A (j+1)+4)) - ∑ j ∈ range i, (R.A (j+1)+4)

theorem next (i : ℕ) : R.D i = R.D (i+1)+R.A (i+1)+4 := by
  unfold D
  rw [sum_range_succ]
  ring

theorem slope (h : i < n) : 2 ≤ R.D i := by
  have m : i ≤ n-1 := by omega
  have e : (∑ j ∈ range i, (R.A (j+1)+4)) ≤ ∑ j ∈ range (n-1), (R.A (j+1)+4) := by
    apply sum_le_sum_of_subset_of_nonneg (range_mono m)
    intro j hj _
    have := mem_range.mp hj
    exact add_nonneg (R.pos (by omega)).le (by norm_num)
  unfold D
  linarith only [e]

def line (i : ℕ) (s : ℝ) := R.A i + R.D i * s

theorem crossing (h : i < n) (s : ℝ) :
    R.line i s - R.line (i+1) s = (R.A (i+1)+4)*(s-R.a (i+1)) := by
  have z : R.A (i+1) * (1-R.a (i+1)) = R.A i + 4*R.a (i+1) := by
    rw [A,div_mul_cancel₀ _ (sub_pos.mpr (R.inside h).2).ne']
  unfold line
  rw [R.next i]
  linarith only [z]

end Orders

end
end Theory.OverlapDimension.Bands
end

/- math/OverlapLines.lean -/
section
/-!
# The lower envelope and the disjoint eigenvalue intervals
-/
namespace Theory.OverlapDimension.Bands
noncomputable section
set_option autoImplicit false

open Real Finset Filter Topology
open scoped Classical

namespace Orders

variable {n i j : ℕ} {s T : ℝ}
variable (R : Orders n)

theorem right_of (h : i ≤ j) (k : j ≤ n) (w : s ≤ R.a (i+1)) :
    R.line i s ≤ R.line j s := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    apply (ih (by omega)).trans
    apply sub_nonpos.mp
    rw [R.crossing k s]
    exact mul_nonpos_of_nonneg_of_nonpos (add_nonneg (R.pos k).le (by norm_num))
      (sub_nonpos.mpr (w.trans (R.increasing (Nat.succ_le_succ hj) k)))

theorem left_of (h : i ≤ j) (k : j ≤ n) (w : R.a j ≤ s) :
    R.line j s ≤ R.line i s := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    have z := ih (by omega) ((R.increasing (Nat.le_succ j) k).trans w)
    apply le_trans _ z
    apply sub_nonneg.mp
    rw [R.crossing k s]
    exact mul_nonneg (add_nonneg (R.pos k).le (by norm_num)) (sub_nonneg.mpr w)

theorem minimum (h : i < n) (k : j < n) (l : R.a i ≤ s) (r : s ≤ R.a (i+1)) :
    R.line i s ≤ R.line j s := by
  rcases le_total i j with m|m
  · exact R.right_of m k.le r
  exact R.left_of m h.le l

theorem separate (h : i < j) (k : j ≤ n) : R.D j + R.A j + 2 < R.D i - 1 := by
  induction j, h using Nat.le_induction with
  | base => rw [R.next i]; linarith
  | succ j hj ih =>
    have o := ih (by omega)
    have p := R.pos (i := j) (by omega)
    rw [R.next j] at o
    linarith only [o,p]

def lowEnd (i : ℕ) (T : ℝ) := exp (-(R.A i+R.D i+2)*T)
def highEnd (i : ℕ) (T : ℝ) := exp (-(R.D i-1)*T)

theorem ordered (h : i < j) (k : j ≤ n) (p : 0 < T) :
    R.highEnd i T ≤ R.lowEnd j T := by
  rw [highEnd,lowEnd,exp_le_exp]
  exact mul_le_mul_of_nonneg_right (neg_le_neg (by linarith only [R.separate h k])) p.le

theorem high_le (h : i < n) (p : 0 < T) : R.highEnd i T ≤ exp (-T) := by
  rw [highEnd,exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_right (R.slope h) p.le]

theorem low_le (h : i < n) (p : 0 < T) : R.lowEnd i T ≤ R.highEnd i T := by
  rw [lowEnd,highEnd,exp_le_exp]
  exact mul_le_mul_of_nonneg_right (by linarith only [R.pos h.le]) p.le

theorem first_le (h : i < n) (p : 0 < T) : R.lowEnd 0 T ≤ R.lowEnd i T := by
  rcases (Nat.zero_le i).eq_or_lt with z|z
  · rw [z]
  exact (R.low_le (z.trans h) p).trans (R.ordered z h.le p)

end Orders

end
end Theory.OverlapDimension.Bands
end

/- math/OverlapDecay.lean -/
section
/-!
# Comparing exponential scales including all sufficiently large parameters
-/
namespace Theory.OverlapDimension.Bands
noncomputable section
set_option autoImplicit false

open Real Finset Filter Topology
open scoped Classical

variable {x y u v : ℝ}

def decay (x T : ℝ) := exp (-x*T)

theorem vanish (p : 0 < x) : Tendsto (decay x) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr p))

theorem smaller (u : ℝ) (h : x < y) (p : 0 < v) :
    ∀ᶠ T in atTop, u*decay y T < v*decay x T := by
  have t := (vanish (sub_pos.mpr h)).const_mul u
  rw [mul_zero] at t
  filter_upwards [t.eventually (gt_mem_nhds p)] with T k
  have i := mul_lt_mul_of_pos_right k (exp_pos (-x*T))
  rwa [mul_assoc,decay,← exp_add,show -(y-x)*T+-x*T = -y*T by ring] at i

theorem power_exp (x T s : ℝ) : decay x T ^ s = decay (x*s) T := by
  rw [decay,decay,← Real.exp_mul]
  congr 1
  ring

theorem increasing_scale {T : ℝ} (p : 0 < T) (h : x ≤ y) : decay y T ≤ decay x T :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) p.le)

theorem mul_decay (a b x y T : ℝ) :
    a * decay x T * (b * decay y T) = a*b * decay (x+y) T := by
  rw [decay,decay,decay,show -(x+y)*T = -x*T+-y*T by ring,Real.exp_add]
  ring

end
end Theory.OverlapDimension.Bands
end

/- math/OverlapBandCells.lean -/
section
/-!
# Localizing eigenvalues using three power sums

The scale X in the tangent inequality is free. A small column is
controlled by this tangent at order a. A large column is controlled
by the higher reading c. Only the interior case 0 < a < b < c < 1
requires no support conventions.
-/
namespace Theory.OverlapDimension.Bands
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

variable {a b c θ p q t H X : ℝ}

def sample (s p q : ℝ) := p^(1-s) * q^s

theorem sample_nn (s : ℝ) (u : 0 ≤ p) (v : 0 ≤ q) : 0 ≤ sample s p q :=
  mul_nonneg (Real.rpow_nonneg u _) (Real.rpow_nonneg v _)

theorem ratio (s : ℝ) (u : 0 ≤ p) (v : 0 < q) :
    sample s p q = q*(p/q)^(1-s) := by
  rw [sample,Real.div_rpow u v.le,← mul_div_assoc,eq_div_iff (Real.rpow_pos_of_pos v _).ne',
    mul_assoc,← Real.rpow_add v,show s+(1-s) = 1 by ring, Real.rpow_one,mul_comm]

theorem tangent (m : a < b) (n : b < 1) (x : 0 < X) (r : 0 ≤ p)
    (e : θ = (1-b)/(1-a)) :
    p^(1-b) ≤ θ*X^(a-b)*p^(1-a)+(1-θ)*X^(1-b) := by
  have j : 0 < 1-a := sub_pos.mpr (m.trans n)
  have l : 0 ≤ θ := by rw [e]; exact (div_pos (sub_pos.mpr n) j).le
  have k : θ ≤ 1 := by rw [e]; exact (div_le_one j).mpr (by linarith)
  have h := Real.geom_mean_le_arith_mean2_weighted l (sub_nonneg.mpr k)
    (Real.rpow_nonneg (div_nonneg r x.le) (1-a)) (zero_le_one' ℝ) (by ring)
  rw [← Real.rpow_mul (div_nonneg r x.le),show (1-a)*θ = 1-b by
    rw [mul_comm]; exact (eq_div_iff j.ne').mp e, Real.one_rpow,mul_one,mul_one] at h
  have ident (s : ℝ) : X^(1-b)*(p/X)^(1-s) = X^(s-b)*p^(1-s) := by
    rw [Real.div_rpow r x.le,← mul_div_assoc,div_eq_iff (Real.rpow_pos_of_pos x _).ne',
      mul_right_comm (X^(s-b)),← Real.rpow_add x,show s-b+(1-s) = 1-b by ring]
  have z := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg x.le (1-b))
  rw [ident b,sub_self,Real.rpow_zero,one_mul,mul_add,mul_left_comm _ θ,
    ident a,← mul_assoc,mul_comm _ (1-θ)] at z
  exact z

theorem low (m : a < b) (n : b < 1) (s : b ≠ 0) (x : 0 < X)
    (u : 0 ≤ p) (v : 0 ≤ q) (w : q ≤ t) (e : θ = (1-b)/(1-a)) :
    sample b p q ≤ θ*X^(a-b)*sample a p q + (1-θ)*X^(1-b)*t := by
  have j : 0 < 1-a := sub_pos.mpr (m.trans n)
  have l : 0 ≤ θ := by rw [e]; exact (div_pos (sub_pos.mpr n) j).le
  have k : 0 ≤ 1-θ := sub_nonneg.mpr (by rw [e]; exact (div_le_one j).mpr (by linarith))
  rcases v.eq_or_lt with z|z
  · subst q
    have f := sample_nn a u (le_refl (0:ℝ))
    rw [sample,Real.zero_rpow s,mul_zero]
    positivity
  have h := mul_le_mul_of_nonneg_left (tangent m n x (div_nonneg u v) e) v
  rw [ratio b u z,ratio a u z]
  refine h.trans ?_
  rw [mul_add,mul_left_comm q,mul_comm q ((1-θ)*X^(1-b))]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left w (by positivity))

theorem high (m : b < c) (n : c ≤ 1) (h : 0 < H)
    (u : 0 ≤ p) (w : p ≤ 1) (v : H ≤ q) :
    sample b p q ≤ (1/H)^(c-b)*sample c p q := by
  have z := h.trans_le v
  have j := Real.rpow_le_rpow (div_nonneg u z.le) (div_le_div₀ zero_le_one w h v) (sub_nonneg.mpr m.le)
  rw [ratio b u z,ratio c u z,show 1-b = c-b+(1-c) by ring,
    Real.rpow_add_of_nonneg (div_nonneg u z.le) (sub_nonneg.mpr m.le) (sub_nonneg.mpr n),
    mul_left_comm ((1/H)^(c-b))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right j (by positivity)) z.le

end
end Theory.OverlapDimension.Bands
end

/- math/SymmetricMomentsTangent.lean -/
section
/-!
# A supporting line for two hyperbolic cosines

For real 0 < a < b the curve (cosh(a t), cosh(b t)) has increasing
slope for t > 0. The resulting linear inequality holds on the whole
real line.
-/
namespace Theory.SymmetricMoments
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical


variable {a b t x y : ℝ}

def wronskian (a b t : ℝ) :=
  b*cosh (b*t)*sinh (a*t) - a*cosh (a*t)*sinh (b*t)

theorem velocity (a t : ℝ) : HasDerivAt (fun x => a*x) a t := by
  simpa using (hasDerivAt_id' t).const_mul a

theorem wronskian_deriv (a b t : ℝ) :
    HasDerivAt (wronskian a b) ((b^2-a^2)*sinh (a*t)*sinh (b*t)) t := by
  convert! ((((velocity b t).cosh.const_mul b).mul (velocity a t).sinh).sub
    (((velocity a t).cosh.const_mul a).mul (velocity b t).sinh)) using 1
  ring

theorem increasing (p : 0 < a) (q : a < b) :
    MonotoneOn (wronskian a b) (Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg
    (f':=fun t => (b^2-a^2)*sinh (a*t)*sinh (b*t)) (convex_Ici _)
    (fun _ _ => (wronskian_deriv _ _ _).continuousAt.continuousWithinAt)
    (fun _ _ => (wronskian_deriv _ _ _).hasDerivWithinAt) ?_
  rw [interior_Ici]
  intro t (u : 0 < t)
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ p.le q.le _))
    (sinh_nonneg_iff.mpr (mul_pos p u).le)) (sinh_nonneg_iff.mpr (mul_pos (p.trans q) u).le)

theorem ratio_increases (p : 0 < a) (q : a < b) :
    MonotoneOn (fun t => sinh (b*t) / sinh (a*t)) (Ioi 0) := by
  have deriv (t : ℝ) (u : 0 < t) :
      HasDerivAt (fun z => sinh (b*z) / sinh (a*z)) (wronskian a b t / sinh (a*t)^2) t := by
    convert! ((velocity b t).sinh.div (velocity a t).sinh
      (sinh_pos_iff.mpr (mul_pos p u)).ne') using 1
    unfold wronskian
    ring
  refine monotoneOn_of_hasDerivWithinAt_nonneg
    (f':=fun t => wronskian a b t / sinh (a*t)^2) (convex_Ioi _)
    (fun _ u => (deriv _ u).continuousAt.continuousWithinAt) ?_ ?_
  · rw [isOpen_Ioi.interior_eq]
    exact fun _ u => (deriv _ u).hasDerivWithinAt
  rw [isOpen_Ioi.interior_eq]
  intro t (u : 0 < t)
  apply div_nonneg _ (sq_nonneg _)
  simpa [wronskian] using increasing p q (mem_Ici.mpr le_rfl) (mem_Ici.mpr u.le) u.le

def slope (a b t : ℝ) := b*sinh (b*t)/(a*sinh (a*t))
def defect (a b t x : ℝ) := cosh (b*x) - slope a b t * cosh (a*x)

theorem slope_pos (p : 0 < a) (q : a < b) (r : 0 < t) : 0 < slope a b t :=
  div_pos (mul_pos (p.trans q) (sinh_pos_iff.mpr (mul_pos (p.trans q) r)))
    (mul_pos p (sinh_pos_iff.mpr (mul_pos p r)))

theorem change (a b t x : ℝ) :
    HasDerivAt (defect a b t) (b*sinh (b*x)-slope a b t*(a*sinh (a*x))) x := by
  convert! (velocity b x).cosh.sub ((velocity a x).cosh.const_mul (slope a b t)) using 1
  ring

theorem slope_mono (p : 0 < a) (q : a < b) : MonotoneOn (slope a b) (Ioi 0) := by
  intro x hx y hy u
  have k := mul_le_mul_of_nonneg_left (ratio_increases p q hx hy u) (div_pos (p.trans q) p).le
  simpa only [slope,div_mul_div_comm] using k

theorem minimum (p : 0 < a) (q : a < b) (r : 0 < t) (u : 0 ≤ x) :
    defect a b t t ≤ defect a b t x := by
  rcases le_total x t with h|h
  · have v : AntitoneOn (defect a b t) (Icc 0 t) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos
        (f':=fun z => b*sinh (b*z)-slope a b t*(a*sinh (a*z))) (convex_Icc _ _)
        (fun _ _ => (change _ _ _ _).continuousAt.continuousWithinAt)
        (fun _ _ => (change _ _ _ _).hasDerivWithinAt) ?_
      rw [interior_Icc]
      intro z hz
      exact sub_nonpos.mpr ((div_le_iff₀ (mul_pos p (sinh_pos_iff.mpr
        (mul_pos p hz.1)))).mp (slope_mono p q hz.1 r hz.2.le))
    exact v ⟨u,h⟩ ⟨r.le,le_rfl⟩ h
  have v : MonotoneOn (defect a b t) (Ici t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f':=fun z => b*sinh (b*z)-slope a b t*(a*sinh (a*z))) (convex_Ici _)
      (fun _ _ => (change _ _ _ _).continuousAt.continuousWithinAt)
      (fun _ _ => (change _ _ _ _).hasDerivWithinAt) ?_
    rw [interior_Ici]
    intro z (hz : t < z)
    exact sub_nonneg.mpr ((le_div_iff₀ (mul_pos p (sinh_pos_iff.mpr
      (mul_pos p (r.trans hz))))).mp (slope_mono p q r (r.trans hz) hz.le))
  exact v (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h

theorem tangent (p : 0 < a) (q : a < b) (r : 0 < t) (x : ℝ) :
    cosh (b*t) + slope a b t * (cosh (a*x) - cosh (a*t)) ≤ cosh (b*x) := by
  have h := minimum p q r (abs_nonneg x)
  unfold defect at h
  rcases le_total 0 x with u|u
  · rw [abs_of_nonneg u] at h
    linarith only [h]
  rw [abs_of_nonpos u,mul_neg,mul_neg,cosh_neg,cosh_neg] at h
  linarith only [h]

end
end Theory.SymmetricMoments
end

/- math/SymmetricMomentsBalance.lean -/
section
/-!
# Balancing exponential moments by a translation

The geometric mean is the least average of the two exponentially
tilted masses as the origin varies. Only the two specified integrals
need be finite.
-/
namespace Theory.SymmetricMoments
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {w X : Ω → ℝ} {a b t L R U V M : ℝ}

structure Sample (μ : Measure Ω) (w X : Ω → ℝ) (t L R : ℝ) : Prop where
  left : Integrable (fun x => w x * exp (-(t * X x))) μ
  right : Integrable (fun x => w x * exp (t * X x)) μ
  low : (∫ x, w x * exp (-(t * X x)) ∂μ) = L
  high : (∫ x, w x * exp (t * X x) ∂μ) = R

def centered (w X : Ω → ℝ) (t z : ℝ) (x : Ω) := w x * cosh (t * (X x-z))

omit [MeasurableSpace Ω] in
theorem split (w X : Ω → ℝ) (t z : ℝ) (x : Ω) :
    centered w X t z x =
      exp (t*z)/2 * (w x*exp (-(t*X x))) + exp (-(t*z))/2 * (w x*exp (t*X x)) := by
  rw [centered,cosh_eq,mul_sub,neg_sub,sub_eq_add_neg,sub_eq_add_neg,exp_add,exp_add]
  ring

theorem Sample.finite (s : Sample μ w X t L R) (z : ℝ) : Integrable (centered w X t z) μ := by
  rw [funext (split w X t z)]
  exact (s.left.const_mul _).add (s.right.const_mul _)

theorem Sample.value (s : Sample μ w X t L R) (z : ℝ) :
    (∫ x, centered w X t z x ∂μ) = (exp (t*z)*L + exp (-(t*z))*R)/2 := by
  rw [funext (split w X t z),integral_add (s.left.const_mul _) (s.right.const_mul _),
    integral_const_mul,integral_const_mul,s.low,s.high]
  ring

theorem Sample.lower (s : Sample μ w X t L R) (l : 0 < L) (r : 0 < R) (z : ℝ) :
    √(L*R) ≤ ∫ x, centered w X t z x ∂μ := by
  rw [s.value,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  have e : exp (t*z) * exp (-(t*z)) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  linarith only [sq_nonneg (exp (t*z)*L-exp (-(t*z))*R),congrArg (· * (L*R)) e]

theorem Sample.attain (s : Sample μ w X t L R) (p : 0 < t) (l : 0 < L) (r : 0 < R) :
    ∃ z, (∫ x, centered w X t z x ∂μ) = √(L*R) := by
  let v := √(L*R)
  have hv : 0 < v := by unfold v; positivity
  have eq : v^2 = L*R := sq_sqrt (by positivity)
  refine ⟨log (v/L)/t,?_⟩
  rw [s.value,mul_div_cancel₀ _ p.ne',exp_neg,exp_log (div_pos hv l),div_mul_cancel₀ _ l.ne']
  change (v + (v/L)⁻¹ * R)/2 = v
  field_simp
  linarith only [eq]

end
end Theory.SymmetricMoments
end

/- math/SymmetricMomentsEnvelope.lean -/
section
/-!
# The sharp inequality at arbitrary real spacings

Write A and B for the geometric means of the two moments at distances
a and b, divided by the central mass. For 0 < a < b the lower envelope
is B ≥ cosh((b/a) arcosh A).
-/
namespace Theory.SymmetricMoments
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {w X : Ω → ℝ} {a b t L R U V M : ℝ}

def boundary (a b x : ℝ) := cosh (b * (arcosh x / a))

theorem Sample.minimum_one (s : Sample μ w X t L R) (p : 0 < t) (l : 0 < L) (r : 0 < R)
    (i : Integrable w μ) (h : 0 ≤ᵐ[μ] w) :
    (∫ x, w x ∂μ) ≤ √(L*R) := by
  obtain ⟨z,e⟩ := s.attain p l r
  rw [← e]
  refine integral_mono_ae i (s.finite z) ?_
  filter_upwards [h] with x hx
  exact le_mul_of_one_le_right hx (one_le_cosh _)

theorem tangent_average (j : Sample μ w X a L R) (k : Sample μ w X b U V)
    (p : 0 < a) (q : a < b) (r : 0 < t)
    (i : Integrable w μ) (h : 0 ≤ᵐ[μ] w) (z : ℝ) :
    cosh (b*t)*(∫ x, w x ∂μ) + slope a b t *
        ((∫ x, centered w X a z x ∂μ) - cosh (a*t)*(∫ x, w x ∂μ)) ≤
      ∫ x, centered w X b z x ∂μ := by
  have d : Integrable (fun x => centered w X a z x - cosh (a*t)*w x) μ :=
    (j.finite z).sub (i.const_mul _)
  rw [← integral_const_mul,← integral_const_mul,← integral_sub (j.finite z)
    (i.const_mul _),← integral_const_mul,← integral_add (i.const_mul _)
    (d.const_mul _)]
  refine integral_mono_ae ((i.const_mul _).add (d.const_mul _)) (k.finite z) ?_
  filter_upwards [h] with x hx
  simp only [centered]
  linarith only [mul_le_mul_of_nonneg_left (tangent p q r (X x-z)) hx]

theorem envelope (j : Sample μ w X a L R) (k : Sample μ w X b U V)
    (p : 0 < a) (q : a < b) (l : 0 < L) (r : 0 < R) (u : 0 < U) (v : 0 < V)
    (i : Integrable w μ) (h : 0 ≤ᵐ[μ] w) (m : 0 < M) (e : (∫ x, w x ∂μ) = M) :
    boundary a b (√(L*R)/M) ≤ √(U*V)/M := by
  have o := j.minimum_one p l r i h
  rw [e] at o
  have y : 1 ≤ √(L*R)/M := (one_le_div m).mpr o
  rcases y.eq_or_lt with f|f
  · have d := k.minimum_one (p.trans q) u v i h
    rw [e] at d
    rw [← f,boundary,arcosh_zero,zero_div,mul_zero,cosh_zero]
    exact (one_le_div m).mpr d
  let t := arcosh (√(L*R)/M)/a
  have pt : 0 < t := div_pos (arcosh_pos f) p
  have c : cosh (a*t)*M = √(L*R) := by
    unfold t
    rw [mul_div_cancel₀ _ p.ne',cosh_arcosh y,div_mul_cancel₀ _ m.ne']
  obtain ⟨z,d⟩ := k.attain (p.trans q) u v
  have g := tangent_average j k p q pt i h z
  rw [e,d,c] at g
  exact (le_div_iff₀ m).mpr ((le_add_of_nonneg_right
    (mul_nonneg (slope_pos p q pt).le (sub_nonneg.mpr (j.lower l r z)))).trans g)

end
end Theory.SymmetricMoments
end

/- math/SymmetricMomentsSeparation.lean -/
section
/-!
# The separation of two intensities

At fixed positive spacings a < b the ratio sinh(b t) / sinh(a t)
takes every value above its starting value on a positive ray.
-/
namespace Theory.SymmetricMoments
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical


variable {a b t s R : ℝ}

theorem large_ratio (p : 0 < a) (q : a < b) (r : 0 < t) (R : ℝ) :
    ∃ s ≥ t, R * sinh (a*s) ≤ sinh (b*s) := by
  let u := max 1 R
  have hu : 1 ≤ u := le_max_left _ _
  let s := max t (arcosh u / (b-a))
  have j : t ≤ s := le_max_left _ _
  have w : arcosh u ≤ (b-a)*s := by
    rw [mul_comm]
    exact (div_le_iff₀ (sub_pos.mpr q)).mp (le_max_right _ _)
  have y : 0 < a*s := mul_pos p (r.trans_le j)
  have z : 0 < (b-a)*s := mul_pos (sub_pos.mpr q) (r.trans_le j)
  have k : R ≤ cosh ((b-a)*s) := by
    have f := cosh_le_cosh.mpr (show |arcosh u| ≤ |(b-a)*s| from by
      rw [abs_of_nonneg (arcosh_nonneg hu),abs_of_pos z]; exact w)
    rw [cosh_arcosh hu] at f
    exact (le_max_right _ _).trans f
  refine ⟨s,j,?_⟩
  rw [show b*s = (b-a)*s+a*s by ring,sinh_add]
  exact le_add_of_nonneg_of_le (mul_nonneg (sinh_pos_iff.mpr z).le (cosh_pos _).le)
    (mul_le_mul_of_nonneg_right k (sinh_pos_iff.mpr y).le)

theorem find_ratio (p : 0 < a) (q : a < b) (r : 0 < t)
    (u : sinh (b*t) ≤ R * sinh (a*t)) :
    ∃ s ≥ t, sinh (b*s) = R * sinh (a*s) := by
  obtain ⟨z,h,v⟩ := large_ratio p q r R
  have c : Continuous fun y => sinh (b*y) - R*sinh (a*y) := by fun_prop
  obtain ⟨w,d,e⟩ := intermediate_value_Icc h c.continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨sub_nonpos.mpr u,sub_nonneg.mpr v⟩)
  exact ⟨w,d.1,sub_eq_zero.mp e⟩

theorem two_weights {d : ℝ} (p : 0 < d) (q : d ≤ 1) :
    ∃ w : ℝ, 0 < w ∧ w < 1 ∧ 4*w*(1-w) = d^2 := by
  have k : 0 ≤ 1-d^2 := sub_nonneg.mpr (pow_le_one₀ p.le q)
  have v : √(1-d^2) < 1 := by
    rw [sqrt_lt (by positivity) (by positivity)]
    linarith only [sq_pos_of_pos p]
  exact ⟨(1+√(1-d^2))/2,by positivity,by linarith,by linarith only [sq_sqrt k]⟩

end
end Theory.SymmetricMoments
end

/- math/SymmetricMomentsBinary.lean -/
section
/-!
# Two support points attain every nondegenerate allowed pair

The centered logarithms can be chosen at opposite locations.
The two probabilities need not be equal.
-/
namespace Theory.SymmetricMoments
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical


variable {a b A B : ℝ}

def mix (p t s : ℝ) := p*exp (s*t) + (1-p)*exp (-(s*t))

theorem product (p t s : ℝ) :
    mix p t s * mix p t (-s) = 1 + 4*p*(1-p)*sinh (s*t)^2 := by
  have u : exp (s*t)*exp (-(s*t)) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  simp only [mix,neg_mul,neg_neg,sinh_eq]
  linear_combination u

theorem mix_pos {p : ℝ} (u : 0 < p) (v : p < 1) (t s : ℝ) : 0 < mix p t s :=
  add_pos (mul_pos u (exp_pos _)) (mul_pos (sub_pos.mpr v) (exp_pos _))

theorem squared_ratio (h : 1 < A) : 0 < A^2-1 := by
  nlinarith only [h,sq_nonneg (A-1)]

theorem boundary_gt (p : 0 < a) (q : a < b) (h : 1 < A) :
    A < boundary a b A := by
  have u : 0 < arcosh A / a := div_pos (arcosh_pos h) p
  have k := cosh_lt_cosh.mpr (show |arcosh A| < |b * (arcosh A / a)| by
    rw [abs_of_pos (arcosh_pos h),abs_of_pos (mul_pos (p.trans q) u)]
    exact (mul_div_cancel₀ (arcosh A) p.ne').symm.trans_lt (mul_lt_mul_of_pos_right q u))
  rwa [cosh_arcosh h.le] at k

theorem binary (p : 0 < a) (q : a < b) (h : 1 < A) (k : boundary a b A ≤ B) :
    ∃ t w : ℝ, 0 < t ∧ 0 < w ∧ w < 1 ∧
      mix w t a * mix w t (-a) = A^2 ∧ mix w t b * mix w t (-b) = B^2 := by
  let x := arcosh A / a
  have px : 0 < x := div_pos (arcosh_pos h) p
  have y := (sinh_pos_iff.mpr (mul_pos p px))
  have i : 1 < B := (h.trans (boundary_gt p q h)).trans_le k
  have j : sinh (b*x) ≤ √(B^2-1)/sinh (a*x) * sinh (a*x) := by
    rw [div_mul_cancel₀ _ y.ne']
    rw [le_sqrt (sinh_pos_iff.mpr (mul_pos (p.trans q) px)).le (squared_ratio i).le]
    rw [sinh_sq]
    exact sub_le_sub_right (pow_le_pow_left₀ (cosh_pos _).le k _) _
  obtain ⟨t,r,v⟩ := find_ratio p q px j
  have u := px.trans_le r
  have pt := sinh_pos_iff.mpr (mul_pos p u)
  obtain ⟨w,hw,hw',e⟩ := two_weights (div_pos y pt)
    ((div_le_one pt).mpr (sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left r p.le)))
  refine ⟨t,w,u,hw,hw',?_,?_⟩
  · rw [product,e,← mul_pow,div_mul_cancel₀ _ pt.ne',sinh_sq,
      show a*x = arcosh A from mul_div_cancel₀ _ p.ne',cosh_arcosh h.le]
    ring
  rw [product,e,← mul_pow,v,
    show sinh (a*x) / sinh (a*t) * (√(B^2-1) / sinh (a*x) * sinh (a*t)) =
      √(B^2-1) by field_simp,sq_sqrt (squared_ratio i).le]
  ring

end
end Theory.SymmetricMoments
end

/- math/SymmetricMomentsEndpoints.lean -/
section
/-!
# Equality at the inner spacing

When the inner normalized geometric mean equals one, the weighted
variable is constant almost everywhere on the positive part of the
weight. Every further finite centered reading is then one.
-/
namespace Theory.SymmetricMoments
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {w X : Ω → ℝ} {a b t L R U V M : ℝ}

def allowed (a b A B : ℝ) := (A = 1 ∧ B = 1) ∨ (1 < A ∧ boundary a b A ≤ B)

theorem collapse (j : Sample μ w X a L R)
    (p : 0 < a) (l : 0 < L) (r : 0 < R)
    (i : Integrable w μ) (h : 0 ≤ᵐ[μ] w) (e : (∫ x, w x ∂μ) = √(L*R)) :
    ∃ z, ∀ᵐ x ∂μ, w x = 0 ∨ X x = z := by
  obtain ⟨z,d⟩ := j.attain p l r
  have g : 0 ≤ᵐ[μ] fun x => centered w X a z x - w x := by
    filter_upwards [h] with x u
    exact sub_nonneg.mpr (le_mul_of_one_le_right u (one_le_cosh _))
  have y : (fun x => centered w X a z x - w x) =ᵐ[μ] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae g ((j.finite z).sub i)).mp
    rw [integral_sub (j.finite z) i,d,e,sub_self]
  refine ⟨z,?_⟩
  filter_upwards [y] with x f
  change w x * cosh (a*(X x-z)) - w x = 0 at f
  rw [← mul_sub_one] at f
  rcases mul_eq_zero.mp f with v|v
  · exact Or.inl v
  right
  by_contra n
  exact (one_lt_cosh.mpr (mul_ne_zero p.ne' (sub_ne_zero.mpr n))).ne' (sub_eq_zero.mp v)

theorem forced (j : Sample μ w X a L R) (k : Sample μ w X b U V)
    (p : 0 < a) (q : a < b) (l : 0 < L) (r : 0 < R) (u : 0 < U) (v : 0 < V)
    (i : Integrable w μ) (h : 0 ≤ᵐ[μ] w) (m : 0 < M) (e : (∫ x, w x ∂μ) = M) :
    allowed a b (√(L*R)/M) (√(U*V)/M) := by
  have y := j.minimum_one p l r i h
  rw [e] at y
  rcases y.eq_or_lt with f|f
  · obtain ⟨z,d⟩ := collapse j p l r i h (e.trans f)
    have eq : (∫ x, centered w X b z x ∂μ) = ∫ x, w x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [d] with x g
      rcases g with g|g <;> simp [centered,g]
    have a₁ := k.lower u v z
    rw [eq] at a₁
    have a₂ := le_antisymm a₁ (k.minimum_one (p.trans q) u v i h)
    exact Or.inl ⟨(div_eq_one_iff_eq m.ne').mpr f.symm,(div_eq_one_iff_eq m.ne').mpr (a₂.trans e)⟩
  exact Or.inr ⟨(one_lt_div m).mpr f,envelope j k p q l r u v i h m e⟩

end
end Theory.SymmetricMoments
end

/- math/SymmetricMomentsRegion.lean -/
section
/-!
# The complete feasible region for two pairs of opposite exponential moments

Every attainable pair of geometric means has a realization on one
or two points. No condition on intermediate exponential moments is
part of the definition.
-/
namespace Theory.SymmetricMoments
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical


variable {a b t w A B : ℝ}

def distribution (w t : ℝ) : Measure ℝ :=
  ENNReal.ofReal w • Measure.dirac t + ENNReal.ofReal (1-w) • Measure.dirac (-t)

theorem distribution_prob (p : 0 ≤ w) (q : w ≤ 1) (t : ℝ) :
    IsProbabilityMeasure (distribution w t) := by
  constructor
  simp only [distribution,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply_of_mem
    (mem_univ _),smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_add p (sub_nonneg.mpr q),show w + (1-w) = 1 by ring,ENNReal.ofReal_one]

theorem atomic_finite (w t : ℝ) (f : ℝ → ℝ) : Integrable f (distribution w t) :=
  ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top)

theorem distribution_integral (p : 0 ≤ w) (q : w ≤ 1) (t s : ℝ) :
    (∫ x, exp (s*x) ∂distribution w t) = mix w t s := by
  unfold distribution
  rw [integral_add_measure
    ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top)]
  simp [integral_smul_measure,mix,ENNReal.toReal_ofReal p,ENNReal.toReal_ofReal
    (sub_nonneg.mpr q),mul_neg]

theorem sample (p : 0 ≤ w) (q : w ≤ 1) (t a : ℝ) :
    Sample (distribution w t) (fun _ => 1) id a (mix w t (-a)) (mix w t a) := by
  refine ⟨atomic_finite _ _ _,atomic_finite _ _ _,?_,?_⟩
  · simpa only [one_mul,id_eq,neg_mul] using distribution_integral p q t (-a)
  simpa only [one_mul,id_eq] using distribution_integral p q t a

def realizes (μ : Measure ℝ) (a A : ℝ) : Prop :=
  ∃ L R, 0 < L ∧ 0 < R ∧ Sample μ (fun _ => 1) id a L R ∧ A = √(L*R)

theorem pair_realizes (p : 0 < w) (q : w < 1) (h : 0 ≤ A)
    (k : mix w t a * mix w t (-a) = A^2) : realizes (distribution w t) a A := by
  refine ⟨_,_,mix_pos p q t (-a),mix_pos p q t a,sample p.le q.le _ _,?_⟩
  rw [mul_comm,k,sqrt_sq h]

theorem two_point (p : 0 < a) (q : a < b) (h : allowed a b A B) :
    ∃ w t : ℝ, 0 < w ∧ w < 1 ∧ realizes (distribution w t) a A ∧
      realizes (distribution w t) b B := by
  rcases h with ⟨rfl,rfl⟩|⟨u,v⟩
  · refine ⟨1/2,0,by norm_num,by norm_num,?_,?_⟩ <;>
      apply pair_realizes (by norm_num) (by norm_num) zero_le_one <;> norm_num [mix]
  obtain ⟨t,w,_,d,e,f,g⟩ := binary p q u v
  have k := (zero_lt_one.trans u).trans_le ((boundary_gt p q u).le.trans v)
  exact ⟨w,t,d,e,pair_realizes d e (zero_lt_one.trans u).le f,pair_realizes d e k.le g⟩

theorem complete (p : 0 < a) (q : a < b) :
    (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ realizes μ a A ∧ realizes μ b B) ↔
      allowed a b A B := by
  constructor
  · rintro ⟨μ,i,⟨L,R,l,r,j,rfl⟩,⟨U,V,u,v,k,rfl⟩⟩
    have e : (∫ _ : ℝ, (1:ℝ) ∂μ) = 1 := by simp
    simpa only [div_one] using forced j k p q l r u v (integrable_const 1)
      (Eventually.of_forall fun _ => zero_le_one) zero_lt_one e
  intro h
  obtain ⟨w,t,d,e,f,g⟩ := two_point p q h
  exact ⟨_,distribution_prob d.le e.le t,f,g⟩

end
end Theory.SymmetricMoments
end

/- math/RenyiProfile.lean -/
section
/-!
# Exponential representation of paired Rényi overlaps

At index s the Rényi order is (1+s)/2. A profile stores the
geometric weights and half the log likelihood ratio. The sums
at indices +1 and -1 are the two normalizations.
-/
namespace Theory.RenyiRange
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set SymmetricMoments
open scoped Classical


def value {ι : Type*} (w x : ι → ℝ) [Fintype ι] (s : ℝ) :=
  ∑ i, w i * exp (s*x i)

structure Profile (ι : Type*) [Fintype ι] where
  weight : ι → ℝ
  score : ι → ℝ
  nn : ∀ i, 0 ≤ weight i
  plus : value weight score 1 = 1
  minus : value weight score (-1) = 1

variable {ι : Type*} [Fintype ι] {a b A B f s t u v w z : ℝ}

namespace Profile

variable (D : Profile ι)

def eval (s : ℝ) := value D.weight D.score s

def affinity := ∑ i, D.weight i

def geom (s : ℝ) := √(D.eval (-s)*D.eval s)

theorem witness : ∃ i, 0 < D.weight i := by
  by_contra! u
  have h : value D.weight D.score 1 = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [le_antisymm (u i) (D.nn i),zero_mul]
  exact one_ne_zero (D.plus.symm.trans h)

theorem eval_pos (s : ℝ) : 0 < D.eval s := by
  obtain ⟨i,h⟩ := D.witness
  exact Finset.sum_pos' (fun j _ => mul_nonneg (D.nn j) (exp_pos _).le)
    ⟨i,Finset.mem_univ _,mul_pos h (exp_pos _)⟩

theorem affinity_pos : 0 < D.affinity := by
  obtain ⟨i,h⟩ := D.witness
  exact Finset.sum_pos' (fun j _ => D.nn j) ⟨i,Finset.mem_univ _,h⟩

theorem geom_pos (s : ℝ) : 0 < D.geom s :=
  sqrt_pos.mpr (mul_pos (D.eval_pos _) (D.eval_pos _))

theorem geom_one : D.geom 1 = 1 := by
  rw [geom,eval,eval,D.plus,D.minus,one_mul,sqrt_one]

theorem geom_zero : D.geom 0 = D.affinity := by
  have e : D.eval 0 = D.affinity := by simp [eval,value,affinity]
  rw [geom,neg_zero,e,← sq,sqrt_sq D.affinity_pos.le]

theorem geom_even (s : ℝ) : D.geom (-s) = D.geom s := by
  rw [geom,geom,neg_neg,mul_comm]

theorem sample [MeasurableSpace ι] [MeasurableSingletonClass ι] (s : ℝ) :
    Sample Measure.count D.weight D.score s (D.eval (-s)) (D.eval s) := by
  refine ⟨Integrable.of_finite,Integrable.of_finite,?_,?_⟩
  · simp only [integral_count,eval,value,neg_mul]
  rw [integral_count]
  rfl

theorem region (p : 0 < a) (q : a < b) :
    allowed a b (D.geom a/D.affinity) (D.geom b/D.affinity) := by
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  exact forced (D.sample a) (D.sample b) p q (D.eval_pos _) (D.eval_pos _)
    (D.eval_pos _) (D.eval_pos _) Integrable.of_finite (ae_of_all _ D.nn) D.affinity_pos
    (integral_count _)

theorem affinity_le_one : D.affinity ≤ 1 := by
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  have h := (D.sample 1).minimum_one one_pos (D.eval_pos _) (D.eval_pos _)
    Integrable.of_finite (ae_of_all _ D.nn)
  rw [integral_count,← geom,D.geom_one] at h
  exact h

end Profile

end
end Theory.RenyiRange
end

/- math/RenyiWindow.lean -/
section
/-!
# Allowed values at a fixed affinity for fully supported pairs

A geometric average of the two directed overlaps has a closed
endpoint given by a hyperbolic cosine. Below order one the opposite
endpoint is open for unequal laws with common support.
-/
namespace Theory.RenyiRange
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set SymmetricMoments
open scoped Classical

variable {ι : Type*} [Fintype ι] {a b A B f s t u v w z : ℝ}

def limitValue (s f : ℝ) := f*cosh (s*arcosh (1/f))

def window (s f v : ℝ) := (f = 1 ∧ v = 1) ∨
  (f < 1 ∧ if s < 1 then f < v ∧ v ≤ limitValue s f else limitValue s f ≤ v)

theorem inner_edge (p : 0 < s) (u : 0 < f) (r : f ≤ 1) (h : f < v) :
  boundary s 1 (v/f) ≤ 1/f ↔ v ≤ limitValue s f := by
  have i := arcosh_pos ((one_lt_div u).mpr h)
  have d := (one_le_div u).mpr r
  have e := arcosh_nonneg d
  have z : 1 < v/f := (one_lt_div u).mpr h
  have c : v/f ≤ cosh (s*arcosh (1/f)) ↔ v ≤ limitValue s f := by
    rw [div_le_iff₀ u,limitValue,mul_comm f]
  rw [← c,boundary,one_mul]
  conv_lhs => rhs; rw [← cosh_arcosh d]
  conv_rhs => lhs; rw [← cosh_arcosh z.le]
  rw [cosh_le_cosh,abs_of_pos (div_pos i p),abs_of_nonneg e,
    div_le_iff₀ p,mul_comm _ s,cosh_le_cosh,abs_of_pos i,abs_of_nonneg (mul_nonneg p.le e)]

theorem inner_iff (p : 0 < s) (q : s < 1) (u : 0 < f) :
    allowed s 1 (v/f) (1/f) ↔ window s f v := by
  rw [window,if_pos q,allowed,div_eq_one_iff_eq u.ne',div_eq_one_iff_eq u.ne',one_lt_div u]
  constructor
  · rintro (⟨e,g⟩|⟨h,d⟩)
    · exact Or.inl ⟨g.symm,e.trans g.symm⟩
    have z := (one_lt_div u).mpr h
    have r := (one_lt_div u).mp (z.trans_le ((boundary_gt p q z).le.trans d))
    exact Or.inr ⟨r,h,(inner_edge p u r.le h).mp d⟩
  rintro (⟨e,g⟩|⟨r,h,d⟩)
  · exact Or.inl ⟨g.trans e.symm,e.symm⟩
  exact Or.inr ⟨h,(inner_edge p u r.le h).mpr d⟩

theorem outer_iff (q : 1 < s) (u : 0 < f) :
    allowed 1 s (1/f) (v/f) ↔ window s f v := by
  rw [window,if_neg q.not_gt,allowed,div_eq_one_iff_eq u.ne',div_eq_one_iff_eq u.ne',
    one_lt_div u,le_div_iff₀ u,boundary,div_one,mul_comm _ f,limitValue]
  constructor
  · rintro (⟨e,g⟩|h)
    · exact Or.inl ⟨e.symm,g.trans e.symm⟩
    exact Or.inr h
  rintro (⟨e,g⟩|h)
  · exact Or.inl ⟨e.symm,g.trans e.symm⟩
  exact Or.inr h

theorem Profile.necessary (D : Profile ι) (p : 0 < s) (q : s ≠ 1) :
    window s D.affinity (D.geom s) := by
  rcases lt_or_gt_of_ne q with h|h
  · apply (inner_iff p h D.affinity_pos).mp
    simpa only [D.geom_one] using D.region p h
  apply (outer_iff h D.affinity_pos).mp
  simpa only [D.geom_one] using D.region one_pos h

end
end Theory.RenyiRange
end

/- math/RenyiBinary.lean -/
section
/-!
# Every permitted pair is attained on two outcomes

After fixing the weights and the distance between log likelihoods,
one translation normalizes both probabilities simultaneously.
-/
namespace Theory.RenyiRange
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set SymmetricMoments
open scoped Classical

variable {ι : Type*} [Fintype ι] {a b A B f s t u v w z : ℝ}

def weights (f w : ℝ) : Fin 2 → ℝ := ![f*w,f*(1-w)]

def scores (t z : ℝ) : Fin 2 → ℝ := ![z+t,z-t]

theorem shifted (f w t z s : ℝ) :
    value (weights f w) (scores t z) s = f * exp (s*z) * mix w t s := by
  simp [value,weights,scores,Fin.sum_univ_two,mix,mul_add,sub_eq_add_neg,exp_add]
  ring

theorem attain_product (p : 0 < a) (q : a < b) (h : allowed a b A B) :
    ∃ w t : ℝ, 0 < w ∧ w < 1 ∧
      √(mix w t (-a)*mix w t a) = A ∧ √(mix w t (-b)*mix w t b) = B := by
  obtain ⟨w,t,u,v,⟨_,_,_,_,d,e⟩,⟨_,_,_,_,g,k⟩⟩ := two_point p q h
  have r (s L R) (i : Sample (distribution w t) (fun _ => 1) id s L R) :
      √(mix w t (-s)*mix w t s) = √(L*R) := by
    rw [← (sample u.le v.le t s).low,← (sample u.le v.le t s).high,i.low,i.high]
  exact ⟨w,t,u,v,(r _ _ _ d).trans e.symm,(r _ _ _ g).trans k.symm⟩

theorem normalize (u : 0 < f) (p : 0 < w) (q : w < 1)
    (d : √(mix w t (-1)*mix w t 1) = 1/f) :
    ∃ D : Profile (Fin 2), (∀ i, 0 < D.weight i) ∧ D.affinity = f ∧
      ∀ s, D.geom s = f * √(mix w t (-s)*mix w t s) := by
  let z := log (f * mix w t (-1))
  have e := mul_pos u (mix_pos p q t (-1))
  have h : exp z = f * mix w t (-1) := exp_log e
  have i := congrArg (fun x : ℝ => x^2) d
  change (√(mix w t (-1)*mix w t 1))^2 = (1/f)^2 at i
  rw [sq_sqrt (mul_pos (mix_pos p q t _) (mix_pos p q t _)).le] at i
  have k : ∀ j, 0 < weights f w j := by
    intro j
    fin_cases j
    · exact mul_pos u p
    exact mul_pos u (sub_pos.mpr q)
  have high : value (weights f w) (scores t z) 1 = 1 := by
    rw [shifted,one_mul,h,show f * (f * mix w t (-1)) * mix w t 1 =
      f^2 * (mix w t (-1)*mix w t 1) by ring,i]
    field_simp
  have low : value (weights f w) (scores t z) (-1) = 1 := by
    rw [shifted,neg_one_mul,exp_neg,h]
    have r := mix_pos p q t (-1)
    field_simp
  refine ⟨⟨weights f w,scores t z,fun j => (k j).le,high,low⟩,k,?_,fun s => ?_⟩
  · change ∑ j, weights f w j = f
    simp [weights,Fin.sum_univ_two]
    ring
  change √(value (weights f w) (scores t z) (-s) * value (weights f w) (scores t z) s) = _
  rw [shifted,shifted,neg_mul,exp_neg,show f * (exp (s*z))⁻¹ * mix w t (-s) *
    (f * exp (s*z) * mix w t s) = f^2 * (mix w t (-s)*mix w t s) by field_simp,
    sqrt_mul (sq_nonneg _),sqrt_sq u.le]

theorem profile_iff (p : 0 < s) (q : s ≠ 1) (u : 0 < f) :
    (∃ D : Profile (Fin 2), (∀ i, 0 < D.weight i) ∧ D.affinity = f ∧ D.geom s = v) ↔
      window s f v := by
  constructor
  · rintro ⟨D,_,rfl,rfl⟩
    exact D.necessary p q
  intro h
  suffices ∃ w t, 0 < w ∧ w < 1 ∧ √(mix w t (-1)*mix w t 1) = 1/f ∧
      √(mix w t (-s)*mix w t s) = v/f by
    obtain ⟨_,_,k,l,i,j⟩ := this
    obtain ⟨D,e,d,g⟩ := normalize u k l i
    exact ⟨D,e,d,(g s).trans (by rw [j,mul_div_cancel₀ _ u.ne'])⟩
  rcases lt_or_gt_of_ne q with r|r
  · obtain ⟨w,t,k,l,i,j⟩ := attain_product p r ((inner_iff p r u).mpr h)
    exact ⟨w,t,k,l,j,i⟩
  exact attain_product one_pos r ((outer_iff r u).mpr h)

end
end Theory.RenyiRange
end

/- math/RenyiPair.lean -/
section
/-!
# Positive probability pairs and the Petz spectral weights

The coefficient W can consist of ones, or of the squared overlaps
between eigenbases. Zero coefficients are allowed.
-/
namespace Theory.RenyiRange
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set SymmetricMoments
open scoped Classical

variable {ι : Type*} [Fintype ι] {a b A B f s t u v w z : ℝ}
variable {W P Q : ι → ℝ} {α : ℝ}

structure Pair (W P Q : ι → ℝ) : Prop where
  nn : ∀ i, 0 ≤ W i
  left : ∀ i, 0 < P i
  right : ∀ i, 0 < Q i
  ptotal : ∑ i, W i*P i = 1
  qtotal : ∑ i, W i*Q i = 1

def directed (W P Q : ι → ℝ) (α : ℝ) := ∑ i, W i*(P i ^ α * Q i ^ (1-α))
def paired (W P Q : ι → ℝ) (α : ℝ) := √(directed W Q P α * directed W P Q α)
def affinity (W P Q : ι → ℝ) := ∑ i, W i*√(P i * Q i)
def divergence (W P Q : ι → ℝ) (α : ℝ) :=
  (log (directed W P Q α)/(α-1) + log (directed W Q P α)/(α-1))/2

def mid (W P Q : ι → ℝ) := fun i => W i * exp ((log (P i) + log (Q i))/2)
def diff (P Q : ι → ℝ) := fun i => (log (P i) - log (Q i))/2

namespace Pair

variable (h : Pair W P Q)
include h

theorem eval_eq (s : ℝ) :
    value (mid W P Q) (diff P Q) s = directed W P Q ((1+s)/2) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [mid,diff,mul_assoc,← exp_add,Real.rpow_def_of_pos (h.left _),
    Real.rpow_def_of_pos (h.right _),← exp_add]
  congr 2
  ring

theorem coeff (i : ι) : mid W P Q i = W i*√(P i * Q i) := by
  rw [mid,← log_mul (h.left i).ne' (h.right i).ne',sqrt_eq_rpow,
    Real.rpow_def_of_pos (mul_pos (h.left _) (h.right _)),div_eq_mul_one_div]

omit h in
def profile (h : Pair W P Q) : Profile ι where
  weight := mid W P Q
  score := diff P Q
  nn i := mul_nonneg (h.nn i) (exp_pos _).le
  plus := by
    rw [h.eval_eq,show (1+1)/2 = (1:ℝ) by norm_num,directed]
    simpa only [sub_self,Real.rpow_zero,Real.rpow_one,mul_one] using
      h.ptotal
  minus := by
    rw [h.eval_eq,show (1+-1)/2 = (0:ℝ) by norm_num,directed]
    simpa only [sub_zero,Real.rpow_zero,Real.rpow_one,one_mul] using
      h.qtotal

theorem affinity_eq : h.profile.affinity = affinity W P Q :=
  Finset.sum_congr rfl fun i _ => h.coeff i

theorem forward (α : ℝ) : h.profile.eval (2*α-1) = directed W P Q α := by
  change value (mid W P Q) (diff P Q) (2*α-1) = _
  rw [h.eval_eq,show (1+(2*α-1))/2 = α by ring]

theorem reverse (α : ℝ) : h.profile.eval (-(2*α-1)) = directed W Q P α := by
  rw [show -(2*α-1) = 2*(1-α)-1 by ring,h.forward,directed,directed,sub_sub_cancel]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm (P i ^ (1-α))]

theorem geom_eq (α : ℝ) : h.profile.geom |2*α-1| = paired W P Q α := by
  have k : h.profile.geom |2*α-1| = h.profile.geom (2*α-1) := by
    rcases le_total 0 (2*α-1) with p|p
    · rw [abs_of_nonneg p]
    rw [abs_of_nonpos p,h.profile.geom_even]
  rw [k,Profile.geom,h.forward,h.reverse,paired]

theorem necessary (p : 0 < |2*α-1|) (q : |2*α-1| ≠ 1) :
    window |2*α-1| (affinity W P Q) (paired W P Q α) := by
  rw [← h.affinity_eq,← h.geom_eq]
  exact h.profile.necessary p q

theorem directed_pos (α : ℝ) : 0 < directed W P Q α :=
  (h.profile.eval_pos _).trans_eq (h.forward α)

theorem divergence_eq (α : ℝ) :
    divergence W P Q α = log (paired W P Q α) / (α-1) := by
  have p := h.directed_pos α
  have q := (h.profile.eval_pos _).trans_eq (h.reverse α)
  rw [divergence,paired,Real.log_sqrt (mul_pos q p).le,log_mul q.ne' p.ne']
  ring

end Pair

end
end Theory.RenyiRange
end

/- math/RenyiRealization.lean -/
section
/-!
# Two-outcome attainability and exact overlap range

The normalized probabilities are strictly positive. At fixed
affinity, every overlap pair compressed to its geometric mean has
a two-outcome model.
-/
namespace Theory.RenyiRange
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set SymmetricMoments
open scoped Classical

variable {ι : Type*} [Fintype ι] {a b A B f s t u v w z : ℝ}
variable {W P Q : ι → ℝ} {α : ℝ}

namespace Profile

theorem same {D E : Profile ι} (h : D.weight = E.weight) (k : D.score = E.score) : D = E := by
  cases D
  cases E
  simp_all

variable (D : Profile ι)
def left (i : ι) := D.weight i * exp (D.score i)
def right (i : ι) := D.weight i * exp (-D.score i)

theorem pair (k : ∀ i, 0 < D.weight i) : Pair (fun _ => 1) D.left D.right where
  nn _ := zero_le_one
  left i := mul_pos (k i) (exp_pos _)
  right i := mul_pos (k i) (exp_pos _)
  ptotal := by simpa only [left,value,one_mul] using D.plus
  qtotal := by simpa only [right,value,neg_one_mul,one_mul] using D.minus

theorem recover (k : ∀ i, 0 < D.weight i) : (D.pair k).profile = D := by
  have x (i : ι) : log (D.left i) = log (D.weight i) + D.score i := by
    rw [left,log_mul (k i).ne' (exp_pos _).ne',log_exp]
  have y (i : ι) : log (D.right i) = log (D.weight i) + -D.score i := by
    rw [right,log_mul (k i).ne' (exp_pos _).ne',log_exp]
  have m : mid (fun _ => 1) D.left D.right = D.weight := by
    funext i
    rw [mid,x,y,one_mul,show (log (D.weight i) + D.score i +
      (log (D.weight i) + -D.score i))/2 = log (D.weight i) by ring,exp_log (k i)]
  have d : diff D.left D.right = D.score := by
    funext i
    rw [diff,x,y]
    ring
  exact Profile.same m d

end Profile

def feasible (α f v : ℝ) :=
  ∃ P Q : Fin 2 → ℝ, Pair (fun _ => 1) P Q ∧
    affinity (fun _ => 1) P Q = f ∧ paired (fun _ => 1) P Q α = v

theorem exact_range (p : 0 < |2*α-1|) (q : |2*α-1| ≠ 1) (u : 0 < f) :
    feasible α f v ↔ window |2*α-1| f v := by
  constructor
  · rintro ⟨_,_,h,rfl,rfl⟩
    exact h.necessary p q
  intro h
  obtain ⟨D,k,e,l⟩ := (profile_iff p q u).mpr h
  refine ⟨_,_,D.pair k,?_,?_⟩
  · rw [← (D.pair k).affinity_eq,D.recover k,e]
  rw [← (D.pair k).geom_eq,D.recover k,l]

theorem compress (h : Pair W P Q) (p : 0 < |2*α-1|) (q : |2*α-1| ≠ 1) :
    feasible α (affinity W P Q) (paired W P Q α) :=
  (exact_range p q (h.profile.affinity_pos.trans_eq h.affinity_eq)).mpr (h.necessary p q)

end
end Theory.RenyiRange
end

/- math/Composite.lean -/
section
/-!
# Pairs of systems: local tomography and no signalling

Alice holds a system with levels `m`. Bob holds a system with levels `n`.
The pair has levels `m × n`. An observable of Alice alone is `A ⊗ₖ 1`.
An observable of Bob alone is `1 ⊗ₖ B`. A joint local measurement is `A ⊗ₖ B`.

This file checks three claims of the page.

* Local tomography holds in quantum theory over the complex numbers.
  The numbers `trace (ρ * (A ⊗ₖ B))`, for Hermitian `A` and `B`, fix the state `ρ` of the pair.
  See `local_tomography_complex` and `states_fixed_by_local_statistics`. This is local tomography in matrix
  form. The cone form `StateCount.LocalTables` used by the count of Step 3 is built for
  quantum theory in `QuantumCone.quantumTables`, which imports this file.
* Local tomography fails in quantum theory over the real numbers.
  Two different states of a pair of real bits give the same statistics
  for every pair of local measurements. See `local_tomography_real_fails`.
* No signalling holds in quantum theory. If Bob does not learn Alice's outcome,
  whatever she does to her half leaves his reduced state the same.
  See `no_signalling`, `no_signalling_unitary` and `no_signalling_probability`.
* `ptraceA` is Bob's reduced state and `ptraceB` is Alice's. Both keep
  positivity and trace. See `ptraceA_posSemidef`, `ptraceB_posSemidef`,
  `ptraceA_trace`, `ptraceB_trace`, `reduced_state` and `reduced_state_alice`.

It also checks that operators acting on separate factors commute (`spacelike_commute`, an
identity of Kronecker products; that measurements in regions no signal can connect are such
operators is a statement about fields, not proved here),
that product states give product statistics (`product_correlations_factorize`),
that local operations keep product vectors product (`local_unitaries_keep_products`),
and that an `N` level system has `N ^ 2` real parameters (`hermitian_count`).
-/

namespace Theory.Composite

open scoped Kronecker Matrix

noncomputable section

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-! ## Local tomography holds over the complex numbers -/

omit [Fintype m] [DecidableEq m] in
/-- Every complex matrix is a Hermitian matrix plus `i` times a Hermitian matrix.
So the observables span all matrices over the complex numbers.
This is the fact that has no analogue over the real numbers. -/
theorem hermitian_decomposition (X : Matrix m m ℂ) :
    ∃ H₁ H₂ : Matrix m m ℂ, H₁.IsHermitian ∧ H₂.IsHermitian ∧ X = H₁ + Complex.I • H₂ :=
  ⟨(realPart X : Matrix m m ℂ), (imaginaryPart X : Matrix m m ℂ),
    Matrix.isHermitian_iff_isSelfAdjoint.mpr (realPart X).property,
    Matrix.isHermitian_iff_isSelfAdjoint.mpr (imaginaryPart X).property,
    (realPart_add_I_smul_imaginaryPart X).symm⟩

omit [DecidableEq m] [DecidableEq n] in
/-- If `M` pairs to zero with every product of Hermitian matrices,
then `M` pairs to zero with every product of matrices.
The proof splits each factor into its two Hermitian parts. -/
theorem trace_mul_kronecker_eq_zero (M : Matrix (m × n) (m × n) ℂ)
    (h : ∀ (A : Matrix m m ℂ) (B : Matrix n n ℂ), A.IsHermitian → B.IsHermitian →
      (M * (A ⊗ₖ B)).trace = 0)
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) : (M * (A ⊗ₖ B)).trace = 0 := by
  obtain ⟨A₁, A₂, hA₁, hA₂, rfl⟩ := hermitian_decomposition A
  obtain ⟨B₁, B₂, hB₁, hB₂, rfl⟩ := hermitian_decomposition B
  simp only [Matrix.add_kronecker, Matrix.kronecker_add, Matrix.smul_kronecker,
    Matrix.kronecker_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    h _ _ hA₁ hB₁, h _ _ hA₁ hB₂, h _ _ hA₂ hB₁, h _ _ hA₂ hB₂, smul_zero, add_zero]

/-- Local tomography holds in quantum theory, in its linear form.
A matrix on the pair that pairs to zero with every product `A ⊗ₖ B`
of Hermitian matrices is the zero matrix.
So products of local observables see every direction in the state space of the pair. -/
theorem local_tomography_complex (M : Matrix (m × n) (m × n) ℂ)
    (h : ∀ (A : Matrix m m ℂ) (B : Matrix n n ℂ), A.IsHermitian → B.IsHermitian →
      (M * (A ⊗ₖ B)).trace = 0) : M = 0 := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  have key := trace_mul_kronecker_eq_zero M h (Matrix.single i' i 1) (Matrix.single j' j 1)
  rw [Matrix.single_kronecker_single, Matrix.trace_mul_single] at key
  simpa using key

/-- Local tomography holds in quantum theory.
If two states of the pair give the same expectation for every pair of local observables,
then they are the same state.
Local measurements and their correlations fix the state of the pair. -/
theorem states_fixed_by_local_statistics (ρ ρ' : Matrix (m × n) (m × n) ℂ)
    (h : ∀ (A : Matrix m m ℂ) (B : Matrix n n ℂ), A.IsHermitian → B.IsHermitian →
      (ρ * (A ⊗ₖ B)).trace = (ρ' * (A ⊗ₖ B)).trace) : ρ = ρ' := by
  rw [← sub_eq_zero]
  apply local_tomography_complex
  intro A B hA hB
  rw [Matrix.sub_mul, Matrix.trace_sub, h A B hA hB, sub_self]

/-! ## Local tomography fails over the real numbers -/

/-- The real matrix of a quarter turn of the plane. It is antisymmetric.
No real symmetric observable of one bit can see it. -/
def Y : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- First state of a pair of real bits: one quarter of `1 + Y ⊗ₖ Y`. -/
def rhoPlus : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := (1 / 4 : ℝ) • (1 + Y ⊗ₖ Y)

/-- Second state of a pair of real bits: one quarter of `1 - Y ⊗ₖ Y`. -/
def rhoMinus : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := (1 / 4 : ℝ) • (1 - Y ⊗ₖ Y)

/-- A real symmetric observable of one bit pairs to zero with the quarter turn `Y`. -/
theorem trace_Y_mul_symm (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsSymm) :
    (Y * A).trace = 0 := by
  have h01 : A 1 0 = A 0 1 := hA.apply 0 1
  have e00 : Y 0 0 = 0 := by simp [Y]
  have e01 : Y 0 1 = -1 := by simp [Y]
  have e10 : Y 1 0 = 1 := by simp [Y]
  have e11 : Y 1 1 = 0 := by simp [Y]
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, e00, e01, e10, e11]
  linarith

/-- The correlation `Y ⊗ₖ Y` is invisible to every pair of local real observables. -/
theorem trace_kronecker_Y_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsSymm) :
    ((Y ⊗ₖ Y) * (A ⊗ₖ B)).trace = 0 := by
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, trace_Y_mul_symm A hA, zero_mul]

/-- The two states of a pair of real bits give the same statistics
for every pair of local real observables. -/
theorem real_pair_same_statistics (A B : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsSymm) :
    (rhoPlus * (A ⊗ₖ B)).trace = (rhoMinus * (A ⊗ₖ B)).trace := by
  have hY := trace_kronecker_Y_mul A B hA
  simp only [rhoPlus, rhoMinus, Matrix.smul_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul,
    Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub, hY, add_zero, sub_zero]

/-- The two states are different. They differ in a corner entry. -/
theorem rhoPlus_ne_rhoMinus : rhoPlus ≠ rhoMinus := by
  intro h
  have h1 : rhoPlus (0, 0) (1, 1) = rhoMinus (0, 0) (1, 1) := by rw [h]
  norm_num [rhoPlus, rhoMinus, Y, Matrix.one_apply] at h1

/-- The quarter turn has zero trace. -/
theorem trace_Y : Y.trace = 0 := by
  simp [Matrix.trace_fin_two, Y]

/-- The first state has unit trace. -/
theorem trace_rhoPlus : rhoPlus.trace = 1 := by
  simp only [rhoPlus, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one,
    Matrix.trace_kronecker, trace_Y]
  norm_num

/-- The second state has unit trace. -/
theorem trace_rhoMinus : rhoMinus.trace = 1 := by
  simp only [rhoMinus, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one,
    Matrix.trace_kronecker, trace_Y]
  norm_num

/-- The correlation matrix `Y ⊗ₖ Y` is symmetric. -/
theorem kronecker_Y_isHermitian : (Y ⊗ₖ Y).IsHermitian := by
  refine Matrix.IsHermitian.ext ?_
  rintro ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [Y]

/-- The first state is a symmetric matrix. -/
theorem rhoPlus_isHermitian : rhoPlus.IsHermitian := by
  unfold rhoPlus
  exact (Matrix.isHermitian_one.add kronecker_Y_isHermitian).smul (IsSelfAdjoint.all _)

/-- The second state is a symmetric matrix. -/
theorem rhoMinus_isHermitian : rhoMinus.IsHermitian := by
  unfold rhoMinus
  exact (Matrix.isHermitian_one.sub kronecker_Y_isHermitian).smul (IsSelfAdjoint.all _)

/-- The quadratic form of the first state is a sum of two squares. -/
theorem rhoPlus_quadratic_form (x : Fin 2 × Fin 2 → ℝ) :
    star x ⬝ᵥ (rhoPlus *ᵥ x) =
      (1 / 4) * ((x (0, 0) + x (1, 1)) ^ 2 + (x (0, 1) - x (1, 0)) ^ 2) := by
  simp [rhoPlus, Y, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.one_apply]
  ring

/-- The quadratic form of the second state is a sum of two squares. -/
theorem rhoMinus_quadratic_form (x : Fin 2 × Fin 2 → ℝ) :
    star x ⬝ᵥ (rhoMinus *ᵥ x) =
      (1 / 4) * ((x (0, 0) - x (1, 1)) ^ 2 + (x (0, 1) + x (1, 0)) ^ 2) := by
  simp [rhoMinus, Y, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.one_apply]
  ring

/-- The first state is positive. So it is a genuine state of the pair. -/
theorem rhoPlus_posSemidef : rhoPlus.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg rhoPlus_isHermitian fun x => by
    rw [rhoPlus_quadratic_form]
    positivity

/-- The second state is positive. So it is a genuine state of the pair. -/
theorem rhoMinus_posSemidef : rhoMinus.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg rhoMinus_isHermitian fun x => by
    rw [rhoMinus_quadratic_form]
    positivity

/-- Local tomography fails in quantum theory over the real numbers.
There are two different states of a pair of real bits that give the same statistics
for every pair of local measurements.
A real state of the pair needs 10 numbers. Local measurements supply only 9.
The missing number is the weight of `Y ⊗ₖ Y`, and the two states differ exactly there. -/
theorem local_tomography_real_fails :
    ∃ ρ ρ' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ,
      ρ ≠ ρ' ∧ ρ.PosSemidef ∧ ρ'.PosSemidef ∧ ρ.trace = 1 ∧ ρ'.trace = 1 ∧
      ∀ A B : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm → B.IsSymm →
        (ρ * (A ⊗ₖ B)).trace = (ρ' * (A ⊗ₖ B)).trace :=
  ⟨rhoPlus, rhoMinus, rhoPlus_ne_rhoMinus, rhoPlus_posSemidef, rhoMinus_posSemidef,
    trace_rhoPlus, trace_rhoMinus, fun A B hA _ => real_pair_same_statistics A B hA⟩

/-! ## No signalling -/

/-- Bob's reduced state. Sum the state of the pair over Alice's levels. -/
def ptraceA (ρ : Matrix (m × n) (m × n) ℂ) : Matrix n n ℂ :=
  fun j j' => ∑ i, ρ (i, j) (i, j')

omit [DecidableEq m] [Fintype n] [DecidableEq n] in
/-- Entry formula for Bob's reduced state. -/
theorem ptraceA_apply (ρ : Matrix (m × n) (m × n) ℂ) (j j' : n) :
    ptraceA ρ j j' = ∑ i, ρ (i, j) (i, j') := rfl

/-- Alice's reduced state. Sum the state of the pair over Bob's levels. -/
def ptraceB (ρ : Matrix (m × n) (m × n) ℂ) : Matrix m m ℂ :=
  fun i i' => ∑ j, ρ (i, j) (i', j)

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
/-- Entry formula for Alice's reduced state. -/
theorem ptraceB_apply (ρ : Matrix (m × n) (m × n) ℂ) (i i' : m) :
    ptraceB ρ i i' = ∑ j, ρ (i, j) (i', j) := rfl

omit [DecidableEq n] in
/-- Entry formula for a state of the pair times an observable of Bob alone. -/
theorem mul_one_kronecker_apply (ρ : Matrix (m × n) (m × n) ℂ) (F : Matrix n n ℂ)
    (p : m × n) (i' : m) (j' : n) :
    (ρ * ((1 : Matrix m m ℂ) ⊗ₖ F)) p (i', j') = ∑ k, ρ p (i', k) * F k j' := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Matrix.one_apply]

omit [DecidableEq n] in
/-- Everything Bob can measure alone is fixed by his reduced state.
The expectation of `1 ⊗ₖ F` in the state of the pair equals
the expectation of `F` in Bob's reduced state. -/
theorem reduced_state (ρ : Matrix (m × n) (m × n) ℂ) (F : Matrix n n ℂ) :
    (ρ * ((1 : Matrix m m ℂ) ⊗ₖ F)).trace = (ptraceA ρ * F).trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_one_kronecker_apply]
  rw [Matrix.mul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ptraceA_apply, Finset.sum_mul]

/-- The Kronecker product with a fixed second factor turns sums into sums. -/
theorem sum_kronecker {ι p q : Type*} (s : Finset ι) (M : ι → Matrix p p ℂ)
    (F : Matrix q q ℂ) : (∑ a ∈ s, M a) ⊗ₖ F = ∑ a ∈ s, M a ⊗ₖ F := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [Matrix.sum_apply, Finset.sum_mul]

/-- What Bob sees after Alice applies the operation `K` to her half.
His statistics for `F` are those of the joint observable `(Kᴴ * K) ⊗ₖ F` in the old state. -/
theorem trace_ptraceA_conj (K : Matrix m m ℂ) (ρ : Matrix (m × n) (m × n) ℂ)
    (F : Matrix n n ℂ) :
    (ptraceA ((K ⊗ₖ (1 : Matrix n n ℂ)) * ρ * (K ⊗ₖ (1 : Matrix n n ℂ))ᴴ) * F).trace =
      (ρ * ((Kᴴ * K) ⊗ₖ F)).trace := by
  rw [← reduced_state, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.trace_mul_cycle, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  exact Matrix.trace_mul_comm _ _

/-- No signalling holds in quantum theory.
Alice performs any measurement on her half. Its outcomes `a` have operators `K a`
with `∑ a, (K a)ᴴ * K a = 1`. Bob does not learn the outcome.
Then Bob's reduced state is the same as before.
Whatever Alice does to her half, Bob's state does not change.
Entanglement cannot carry a message. -/
theorem no_signalling {ι : Type*} [Fintype ι] (K : ι → Matrix m m ℂ)
    (hK : ∑ a, (K a)ᴴ * K a = 1) (ρ : Matrix (m × n) (m × n) ℂ) :
    ∑ a, ptraceA ((K a ⊗ₖ (1 : Matrix n n ℂ)) * ρ * (K a ⊗ₖ (1 : Matrix n n ℂ))ᴴ) =
      ptraceA ρ := by
  rw [Matrix.ext_iff_trace_mul_right]
  intro F
  rw [Matrix.sum_mul, Matrix.trace_sum]
  simp only [trace_ptraceA_conj]
  rw [← Matrix.trace_sum, ← Matrix.mul_sum, ← sum_kronecker, hK]
  exact reduced_state ρ F

/-- No signalling for a reversible operation.
If Alice applies a unitary `U` to her half, Bob's reduced state does not change. -/
theorem no_signalling_unitary (U : Matrix m m ℂ) (hU : Uᴴ * U = 1)
    (ρ : Matrix (m × n) (m × n) ℂ) :
    ptraceA ((U ⊗ₖ (1 : Matrix n n ℂ)) * ρ * (U ⊗ₖ (1 : Matrix n n ℂ))ᴴ) = ptraceA ρ := by
  rw [Matrix.ext_iff_trace_mul_right]
  intro F
  rw [trace_ptraceA_conj, hU]
  exact reduced_state ρ F

/-- No signalling, stated for probabilities.
For every observable `F` on Bob's side, the statistics after Alice's measurement,
summed over her outcomes, equal the statistics before it.
So nothing Bob can measure tells him what Alice did. -/
theorem no_signalling_probability {ι : Type*} [Fintype ι] (K : ι → Matrix m m ℂ)
    (hK : ∑ a, (K a)ᴴ * K a = 1) (ρ : Matrix (m × n) (m × n) ℂ) (F : Matrix n n ℂ) :
    ∑ a, ((K a ⊗ₖ (1 : Matrix n n ℂ)) * ρ * (K a ⊗ₖ (1 : Matrix n n ℂ))ᴴ *
        ((1 : Matrix m m ℂ) ⊗ₖ F)).trace =
      (ρ * ((1 : Matrix m m ℂ) ⊗ₖ F)).trace := by
  simp only [reduced_state]
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, no_signalling K hK ρ]

/-! ## Both reduced states are states -/

omit [DecidableEq m] in
/-- Entry formula for a state of the pair times an observable of Alice alone. -/
theorem mul_kronecker_one_apply (ρ : Matrix (m × n) (m × n) ℂ) (E : Matrix m m ℂ)
    (p : m × n) (i' : m) (j' : n) :
    (ρ * (E ⊗ₖ (1 : Matrix n n ℂ))) p (i', j') = ∑ k, ρ p (k, j') * E k i' := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  suffices ∑ l, ρ p (k, l) * (E ⊗ₖ (1 : Matrix n n ℂ)) (k, l) (i', j') =
      ρ p (k, j') * (E ⊗ₖ (1 : Matrix n n ℂ)) (k, j') (i', j') by
    simp only [Matrix.kronecker_apply, Matrix.one_apply, if_true, mul_one] at this ⊢
    exact this
  apply Finset.sum_eq_single_of_mem j' (Finset.mem_univ _)
  intro l _ hl
  simp [hl]

omit [DecidableEq m] in
/-- Everything Alice can measure alone is fixed by her reduced state.
The expectation of `E ⊗ₖ 1` in the state of the pair equals
the expectation of `E` in Alice's reduced state. -/
theorem reduced_state_alice (ρ : Matrix (m × n) (m × n) ℂ) (E : Matrix m m ℂ) :
    (ρ * (E ⊗ₖ (1 : Matrix n n ℂ))).trace = (ptraceB ρ * E).trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_kronecker_one_apply]
  rw [Matrix.mul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ptraceB_apply, ← Finset.sum_mul]

omit [DecidableEq m] [DecidableEq n] in
/-- Bob's reduced state has the same trace as the state of the pair. -/
theorem ptraceA_trace (ρ : Matrix (m × n) (m × n) ℂ) :
    (ptraceA ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ptraceA_apply]

omit [DecidableEq m] [DecidableEq n] in
/-- Alice's reduced state has the same trace as the state of the pair. -/
theorem ptraceB_trace (ρ : Matrix (m × n) (m × n) ℂ) :
    (ptraceB ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ptraceB_apply]

/-- Swap the order of summation over three finite index types. -/
private theorem sum_comm3 {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [AddCommMonoid M] (f : α → β → γ → M) :
    ∑ c, ∑ b, ∑ a, f a b c = ∑ a, ∑ b, ∑ c, f a b c := by
  rw [Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)]

omit [DecidableEq m] [DecidableEq n] in
private theorem ptraceA_quadratic (ρ : Matrix (m × n) (m × n) ℂ) (x : n → ℂ) :
    star x ⬝ᵥ ((ptraceA ρ) *ᵥ x) =
      ∑ i, ∑ j, ∑ j', star (x j) * ρ (i, j) (i, j') * x j' := by
  rw [Matrix.dot_mulVec_eq_sum_sum]
  simp_rw [ptraceA_apply, mul_assoc, Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
  exact sum_comm3 fun i j j' => star (x j) * ρ (i, j) (i, j') * x j'

omit [DecidableEq m] [DecidableEq n] in
/-- A sum over the pair depends only on Alice's level `i` when the other levels vanish. -/
private theorem sum_fix_left {β : Type*} [AddCommMonoid β] (i : m) (g : m × n → β)
    (h : ∀ p, p.1 ≠ i → g p = 0) : ∑ p, g p = ∑ j, g (i, j) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_single i (fun i' _ hi => ?_)
    (fun hnot => absurd (Finset.mem_univ i) hnot)
  exact Finset.sum_eq_zero fun j _ => h (i', j) hi

omit [DecidableEq m] [DecidableEq n] in
/-- A sum over the pair depends only on Bob's level `j` when the other levels vanish. -/
private theorem sum_fix_right {β : Type*} [AddCommMonoid β] (j : n) (g : m × n → β)
    (h : ∀ p, p.2 ≠ j → g p = 0) : ∑ p, g p = ∑ i, g (i, j) := by
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_eq_single j (fun j' _ hj => ?_)
    (fun hnot => absurd (Finset.mem_univ j) hnot)
  exact Finset.sum_eq_zero fun i _ => h (i, j') hj

omit [DecidableEq n] in
private theorem ptraceA_slice_quadratic (ρ : Matrix (m × n) (m × n) ℂ)
    (x : n → ℂ) (a : m) :
    star (fun p : m × n => if p.1 = a then x p.2 else 0) ⬝ᵥ
        (ρ *ᵥ fun p : m × n => if p.1 = a then x p.2 else 0) =
      ∑ j, ∑ j', star (x j) * ρ (a, j) (a, j') * x j' := by
  set v : m × n → ℂ := fun p => if p.1 = a then x p.2 else 0
  have hv0 : ∀ p, p.1 ≠ a → v p = 0 := by
    intro p hp
    simp only [v, if_neg hp]
  have hva : ∀ j, v (a, j) = x j := by
    intro j
    simp only [v, if_pos rfl]
  have hexpand :
      star v ⬝ᵥ (ρ *ᵥ v) =
        ∑ q : m × n, ∑ p : m × n, star (v p) * ρ p q * v q := by
    rw [Matrix.dot_mulVec_eq_sum_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [Pi.star_apply]
  have houter :
      ∑ q : m × n, ∑ p : m × n, star (v p) * ρ p q * v q =
        ∑ j', ∑ p, star (v p) * ρ p (a, j') * v (a, j') := by
    refine sum_fix_left a (fun q => ∑ p, star (v p) * ρ p q * v q) ?_
    intro q hq
    rw [hv0 q hq]
    exact Finset.sum_eq_zero fun _ _ => mul_zero _
  rw [hexpand, houter]
  have hinner : ∀ j', ∑ p, star (v p) * ρ p (a, j') * v (a, j') =
      ∑ j, star (x j) * ρ (a, j) (a, j') * x j' := by
    intro j'
    rw [hva]
    refine (sum_fix_left a (fun p => star (v p) * ρ p (a, j') * x j') ?_).trans ?_
    · intro p hp
      rw [hv0 p hp, star_zero, zero_mul, zero_mul]
    · refine Finset.sum_congr rfl fun _ _ => ?_
      rw [hva]
  simp_rw [hinner]
  rw [Finset.sum_comm]

omit [DecidableEq m] [DecidableEq n] in
private theorem ptraceB_quadratic (ρ : Matrix (m × n) (m × n) ℂ) (x : m → ℂ) :
    star x ⬝ᵥ ((ptraceB ρ) *ᵥ x) =
      ∑ j, ∑ i, ∑ i', star (x i) * ρ (i, j) (i', j) * x i' := by
  rw [Matrix.dot_mulVec_eq_sum_sum]
  simp_rw [ptraceB_apply, mul_assoc, Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
  exact sum_comm3 fun j i i' => star (x i) * ρ (i, j) (i', j) * x i'

omit [DecidableEq m] in
private theorem ptraceB_slice_quadratic (ρ : Matrix (m × n) (m × n) ℂ)
    (x : m → ℂ) (b : n) :
    star (fun p : m × n => if p.2 = b then x p.1 else 0) ⬝ᵥ
        (ρ *ᵥ fun p : m × n => if p.2 = b then x p.1 else 0) =
      ∑ i, ∑ i', star (x i) * ρ (i, b) (i', b) * x i' := by
  set v : m × n → ℂ := fun p => if p.2 = b then x p.1 else 0
  have hv0 : ∀ p, p.2 ≠ b → v p = 0 := by
    intro p hp
    simp only [v, if_neg hp]
  have hvb : ∀ i, v (i, b) = x i := by
    intro i
    simp only [v, if_pos rfl]
  have hexpand :
      star v ⬝ᵥ (ρ *ᵥ v) =
        ∑ q : m × n, ∑ p : m × n, star (v p) * ρ p q * v q := by
    rw [Matrix.dot_mulVec_eq_sum_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [Pi.star_apply]
  have houter :
      ∑ q : m × n, ∑ p : m × n, star (v p) * ρ p q * v q =
        ∑ i', ∑ p, star (v p) * ρ p (i', b) * v (i', b) := by
    refine sum_fix_right b (fun q => ∑ p, star (v p) * ρ p q * v q) ?_
    intro q hq
    rw [hv0 q hq]
    exact Finset.sum_eq_zero fun _ _ => mul_zero _
  rw [hexpand, houter]
  have hinner : ∀ i', ∑ p, star (v p) * ρ p (i', b) * v (i', b) =
      ∑ i, star (x i) * ρ (i, b) (i', b) * x i' := by
    intro i'
    rw [hvb]
    refine (sum_fix_right b (fun p => star (v p) * ρ p (i', b) * x i') ?_).trans ?_
    · intro p hp
      rw [hv0 p hp, star_zero, zero_mul, zero_mul]
    · refine Finset.sum_congr rfl fun _ _ => ?_
      rw [hvb]
  simp_rw [hinner]
  rw [Finset.sum_comm]

open scoped ComplexOrder

omit [DecidableEq m] [DecidableEq n] [Fintype n] in
private theorem ptraceA_isHermitian {ρ : Matrix (m × n) (m × n) ℂ}
    (hρ : ρ.PosSemidef) : (ptraceA ρ).IsHermitian := by
  ext j j'
  rw [Matrix.conjTranspose_apply, ptraceA_apply, ptraceA_apply, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact hρ.isHermitian.apply (i, j) (i, j')

omit [DecidableEq m] [DecidableEq n] [Fintype m] in
private theorem ptraceB_isHermitian {ρ : Matrix (m × n) (m × n) ℂ}
    (hρ : ρ.PosSemidef) : (ptraceB ρ).IsHermitian := by
  ext i i'
  rw [Matrix.conjTranspose_apply, ptraceB_apply, ptraceB_apply, star_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact hρ.isHermitian.apply (i, j) (i', j)

omit [DecidableEq n] in
/-- Bob's reduced state of a positive matrix is positive. -/
theorem ptraceA_posSemidef {ρ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.PosSemidef) :
    (ptraceA ρ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (ptraceA_isHermitian hρ) fun x => ?_
  rw [ptraceA_quadratic ρ x]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl
    fun i _ => ptraceA_slice_quadratic ρ x i
  rw [← hsum]
  exact Finset.sum_nonneg fun i _ => hρ.dotProduct_mulVec_nonneg _

omit [DecidableEq m] in
/-- Alice's reduced state of a positive matrix is positive. -/
theorem ptraceB_posSemidef {ρ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.PosSemidef) :
    (ptraceB ρ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (ptraceB_isHermitian hρ) fun x => ?_
  rw [ptraceB_quadratic ρ x]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl
    fun j _ => ptraceB_slice_quadratic ρ x j
  rw [← hsum]
  exact Finset.sum_nonneg fun j _ => hρ.dotProduct_mulVec_nonneg _

omit [DecidableEq m] [DecidableEq n] [Fintype n] in
/-- Tracing out Alice from a product leaves Bob's factor times Alice's trace. -/
theorem ptraceA_kronecker (α : Matrix m m ℂ) (β : Matrix n n ℂ) :
    ptraceA (α ⊗ₖ β) = α.trace • β := by
  ext j j'
  simp only [ptraceA_apply, Matrix.kronecker_apply, Matrix.smul_apply, Matrix.trace,
    Matrix.diag_apply, smul_eq_mul]
  rw [← Finset.sum_mul]

omit [DecidableEq m] [DecidableEq n] [Fintype m] in
/-- Tracing out Bob from a product leaves Alice's factor times Bob's trace. -/
theorem ptraceB_kronecker (α : Matrix m m ℂ) (β : Matrix n n ℂ) :
    ptraceB (α ⊗ₖ β) = β.trace • α := by
  ext i i'
  simp only [ptraceB_apply, Matrix.kronecker_apply, Matrix.smul_apply, Matrix.trace,
    Matrix.diag_apply, smul_eq_mul]
  rw [← Finset.mul_sum, mul_comm]

private theorem trace_mul_conj {p : Type*} [Fintype p] (M U E : Matrix p p ℂ) :
    (M * (U * E * Uᴴ)).trace = ((Uᴴ * M * U) * E).trace := by
  rw [← Matrix.mul_assoc M (U * E) Uᴴ, ← Matrix.mul_assoc M U E]
  rw [Matrix.trace_mul_cycle (M * U) E Uᴴ, ← Matrix.mul_assoc Uᴴ M U]

omit [DecidableEq m] [DecidableEq n] in
private theorem trace_basis_change (V ρ F : Matrix (m × n) (m × n) ℂ) :
    ((Vᴴ * ρ * V) * F).trace = (ρ * (V * F * Vᴴ)).trace := by
  rw [Matrix.mul_assoc (Vᴴ * ρ) V F, Matrix.trace_mul_cycle Vᴴ ρ (V * F)]
  rw [Matrix.trace_mul_comm]

omit [DecidableEq m] in
/-- A change of basis on each side conjugates Alice's reduced state.
Bob's factor must be unitary on the right, `UB * UBᴴ = 1`. -/
theorem ptraceB_conj (UA : Matrix m m ℂ) (UB : Matrix n n ℂ) (hUB : UB * UBᴴ = 1)
    (ρ : Matrix (m × n) (m × n) ℂ) :
    ptraceB ((UA ⊗ₖ UB)ᴴ * ρ * (UA ⊗ₖ UB)) = UAᴴ * ptraceB ρ * UA := by
  rw [Matrix.ext_iff_trace_mul_right]
  intro E
  rw [← reduced_state_alice]
  set V : Matrix (m × n) (m × n) ℂ := UA ⊗ₖ UB
  set F : Matrix (m × n) (m × n) ℂ := E ⊗ₖ (1 : Matrix n n ℂ)
  have hVH : Vᴴ = UAᴴ ⊗ₖ UBᴴ := by
    simp [V, Matrix.conjTranspose_kronecker]
  have hVF : V * F = (UA * E) ⊗ₖ (UB * (1 : Matrix n n ℂ)) := by
    simp [V, F, ← Matrix.mul_kronecker_mul]
  rw [trace_basis_change V ρ F]
  have hmove : V * F * Vᴴ = (UA * E * UAᴴ) ⊗ₖ (1 : Matrix n n ℂ) := by
    rw [hVF, hVH, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hUB]
  rw [hmove, reduced_state_alice, trace_mul_conj]

omit [DecidableEq n] in
/-- A change of basis on each side conjugates Bob's reduced state.
Alice's factor must be unitary on the right, `UA * UAᴴ = 1`. -/
theorem ptraceA_conj (UA : Matrix m m ℂ) (UB : Matrix n n ℂ) (hUA : UA * UAᴴ = 1)
    (ρ : Matrix (m × n) (m × n) ℂ) :
    ptraceA ((UA ⊗ₖ UB)ᴴ * ρ * (UA ⊗ₖ UB)) = UBᴴ * ptraceA ρ * UB := by
  rw [Matrix.ext_iff_trace_mul_right]
  intro G
  rw [← reduced_state]
  set V : Matrix (m × n) (m × n) ℂ := UA ⊗ₖ UB
  set F : Matrix (m × n) (m × n) ℂ := (1 : Matrix m m ℂ) ⊗ₖ G
  have hVH : Vᴴ = UAᴴ ⊗ₖ UBᴴ := by
    simp [V, Matrix.conjTranspose_kronecker]
  have hVF : V * F = (UA * (1 : Matrix m m ℂ)) ⊗ₖ (UB * G) := by
    simp [V, F, ← Matrix.mul_kronecker_mul]
  rw [trace_basis_change V ρ F]
  have hmove : V * F * Vᴴ = (1 : Matrix m m ℂ) ⊗ₖ (UB * G * UBᴴ) := by
    rw [hVF, hVH, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hUA]
  rw [hmove, reduced_state, trace_mul_conj]

/-! ## The two sides commute. Product states. -/

/-- Operators on separate factors commute: `(A ⊗ 1) (1 ⊗ B) = (1 ⊗ B) (A ⊗ 1)`.
This is an identity of Kronecker products. When Alice's operation acts on her factor only and
Bob's on his only, the order of the two does not matter. Step 8 of the page uses it for
far-apart experiments; that such experiments act on separate factors (causal locality for
fields) is taken as given there, not proved here. -/
theorem spacelike_commute (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (A ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix m m ℂ) ⊗ₖ B) =
      ((1 : Matrix m m ℂ) ⊗ₖ B) * (A ⊗ₖ (1 : Matrix n n ℂ)) := by
  simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

omit [DecidableEq m] [DecidableEq n] in
/-- Product states give product statistics.
For independent preparations `α` and `β`, the joint expectation of `A ⊗ₖ B`
is the product of the two local expectations. -/
theorem product_correlations_factorize (α A : Matrix m m ℂ) (β B : Matrix n n ℂ) :
    ((α ⊗ₖ β) * (A ⊗ₖ B)).trace = (α * A).trace * (β * B).trace := by
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

omit [DecidableEq m] [DecidableEq n] in
/-- Local operations keep product vectors product.
If Alice applies `U` and Bob applies `V` to a product vector,
the result is the product of the two new vectors. No entanglement appears. -/
theorem local_unitaries_keep_products (U : Matrix m m ℂ) (V : Matrix n n ℂ)
    (a : m → ℂ) (b : n → ℂ) :
    (U ⊗ₖ V) *ᵥ (fun p : m × n => a p.1 * b p.2) =
      fun p => (U *ᵥ a) p.1 * (V *ᵥ b) p.2 := by
  funext p
  obtain ⟨i, j⟩ := p
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-! ## Counting the real parameters of an `N` level system -/

/-- A complex space with a conjugation splits into two copies of its self-adjoint part.
The two copies are the real part and the imaginary part. -/
def realImagEquiv (A : Type*) [AddCommGroup A] [Module ℂ A] [StarAddMonoid A]
    [StarModule ℂ A] : A ≃ₗ[ℝ] selfAdjoint A × selfAdjoint A where
  toFun a := (realPart a, imaginaryPart a)
  map_add' a b := by simp
  map_smul' r a := by simp
  invFun p := (p.1 : A) + Complex.I • (p.2 : A)
  left_inv a := realPart_add_I_smul_imaginaryPart a
  right_inv p := by
    obtain ⟨x, y⟩ := p
    simp

/-- The self-adjoint part of a complex space with a conjugation has as many real
dimensions as the whole space has complex dimensions. -/
theorem finrank_selfAdjoint_eq_finrank (A : Type*) [AddCommGroup A] [Module ℂ A]
    [StarAddMonoid A] [StarModule ℂ A] [FiniteDimensional ℂ A] :
    Module.finrank ℝ (selfAdjoint A) = Module.finrank ℂ A := by
  have : Module.Finite ℝ (selfAdjoint A) :=
    Module.Finite.of_surjective (realPart : A →ₗ[ℝ] selfAdjoint A) realPart_surjective
  have h1 : Module.finrank ℝ A =
      Module.finrank ℝ (selfAdjoint A) + Module.finrank ℝ (selfAdjoint A) := by
    rw [(realImagEquiv A).finrank_eq, Module.finrank_prod]
  have h2 : Module.finrank ℝ A = 2 * Module.finrank ℂ A := finrank_real_of_complex A
  omega

/-- The Hermitian `N` by `N` matrices form a real space of dimension `N ^ 2`.
This is the count `K = N ^ 2` of real parameters of an `N` level system. -/
theorem hermitian_count (N : ℕ) :
    Module.finrank ℝ (selfAdjoint (Matrix (Fin N) (Fin N) ℂ)) = N ^ 2 := by
  have h := finrank_selfAdjoint_eq_finrank (Matrix (Fin N) (Fin N) ℂ)
  rw [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, mul_one, ← sq] at h
  exact h

end

end Theory.Composite
end

/- math/Capacity.lean -/
section
/-!
# Quantum theory passes the tests of Part one

Part one of the page starts from a list of rules and ends with the textbook theory:
states are density matrices, reversible changes are unitary matrices, and probabilities come
from the trace rule. This file checks the other direction for some of those rules. It starts
from the textbook theory of a system with `N` levels and proves that the rules hold.

* The capacity of `N` levels. `capacity_le`: no measurement tells more than `N` pure states of
  an `N`-level system apart perfectly. `capacity_le_mixed`: the same for any states, pure or
  mixed. `capacity_attained`, `capacity_le_mixed_attained`: `N` states can be told apart. (The
  finite state geometry rule of the page is a different statement, that a state is fixed by
  finitely many numbers; see `Symmetries.FiniteShape`.)
* Valid odds. `born_probability_valid`: the trace rule `P(E) = tr(ρE)` always returns
  a real number between 0 and 1. `probabilities_sum_to_one`: the chances of the outcomes of
  one measurement add up to 1.
* Reversible changes. `unitary_keeps_states`, `unitary_keeps_probabilities`: a unitary matrix
  sends states to states, keeps pure states pure, and changes no probability when the state
  and the measurement are changed together.
* Step 5. `chsh_product_states`, `chsh_separable`: a pair prepared without entanglement never
  beats the bound 2 in the CHSH game, even with shared randomness, for sharp measurements with
  readings `±1`. `chsh_product_states_unsharp`, `chsh_separable_unsharp`: the same for any
  two-outcome measurements, with observables between `-1` and `1`.

Conventions. A state is a matrix `ρ` that is positive semidefinite with trace 1. An outcome of
a measurement is a matrix `E` with `E` and `1 - E` positive semidefinite. A pure state is a
column of numbers `ψ`, and the chance of the outcome `E` in the state `ψ` is
`star ψ ⬝ᵥ (E *ᵥ ψ)`.
-/

namespace Theory.Capacity

open Matrix
open scoped ComplexOrder MatrixOrder Kronecker

/-! ## An `N`-level system holds exactly `N` distinguishable states -/

/-- **The capacity of `N` levels, the upper bound.** Take a system with `N` levels, `k` pure
states `ψ i`, and `k` outcomes `E j` of one measurement. Suppose the measurement tells the
states apart perfectly: in the state `ψ i` the outcome `E i` is certain, and every other
outcome is impossible. Then
`k ≤ N`. A system with `N` levels never holds more than `N` perfectly distinguishable
pure states. `capacity_le_mixed` extends this to mixed states. -/
theorem capacity_le {N k : ℕ} (ψ : Fin k → (Fin N → ℂ)) (E : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hE : ∀ j, (E j).PosSemidef)
    (hyes : ∀ i, star (ψ i) ⬝ᵥ (E i *ᵥ ψ i) = 1)
    (hno : ∀ i j, i ≠ j → star (ψ i) ⬝ᵥ (E j *ᵥ ψ i) = 0) : k ≤ N := by
  -- an impossible outcome sends the state to zero
  have hzero : ∀ i j, i ≠ j → E j *ᵥ ψ i = 0 := fun i j hij =>
    ((hE j).dotProduct_mulVec_zero_iff (ψ i)).mp (hno i j hij)
  -- a certain outcome does not
  have hne : ∀ j, E j *ᵥ ψ j ≠ 0 := by
    intro j h0
    have h1 := hyes j
    rw [h0, dotProduct_zero] at h1
    exact zero_ne_one h1
  -- so no state is a combination of the others
  have hli : LinearIndependent ℂ ψ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hsum : ∑ i, E j *ᵥ (c i • ψ i) = E j *ᵥ (c j • ψ j) :=
      Finset.sum_eq_single j
        (fun i _ hij => by rw [Matrix.mulVec_smul, hzero i j hij, smul_zero])
        (fun hj => absurd (Finset.mem_univ j) hj)
    have h1 : E j *ᵥ (∑ i, c i • ψ i) = c j • (E j *ᵥ ψ j) := by
      rw [Matrix.mulVec_sum, hsum, Matrix.mulVec_smul]
    rw [hc, Matrix.mulVec_zero] at h1
    rcases smul_eq_zero.mp h1.symm with h | h
    · exact h
    · exact absurd h (hne j)
  have hcard := hli.fintype_card_le_finrank
  simpa using hcard

/-- **The capacity of `N` levels, the bound is reached.** A system with `N` levels has `N`
states and one measurement with `N` outcomes that tells them apart perfectly. The outcomes
are valid: each is positive and together they add up to the identity. With `capacity_le` this
says that `N` levels means exactly `N` perfectly distinguishable states. -/
theorem capacity_attained (N : ℕ) :
    ∃ (ψ : Fin N → (Fin N → ℂ)) (E : Fin N → Matrix (Fin N) (Fin N) ℂ),
      (∀ j, (E j).PosSemidef) ∧ (∑ j, E j = 1) ∧
      (∀ i, star (ψ i) ⬝ᵥ (E i *ᵥ ψ i) = 1) ∧
      (∀ i j, i ≠ j → star (ψ i) ⬝ᵥ (E j *ᵥ ψ i) = 0) := by
  have key : ∀ i j : Fin N,
      star (Pi.single i (1 : ℂ) : Fin N → ℂ) ⬝ᵥ
          (Matrix.single j j (1 : ℂ) *ᵥ (Pi.single i (1 : ℂ) : Fin N → ℂ))
        = if i = j then 1 else 0 := by
    intro i j
    rw [Matrix.single_mulVec_eq, dotProduct_smul, dotProduct_single_one]
    by_cases h : i = j
    · subst h
      simp
    · simp [h]
  refine ⟨fun i => Pi.single i 1, fun j => Matrix.single j j 1, ?_, Matrix.sum_single_one,
    ?_, ?_⟩
  · intro j
    show (Matrix.single j j (1 : ℂ)).PosSemidef
    rw [← Matrix.diagonal_single]
    refine Matrix.PosSemidef.diagonal fun l => ?_
    by_cases h : l = j
    · subst h
      simp
    · simp [Pi.single_eq_of_ne h]
  · intro i
    exact (key i i).trans (if_pos rfl)
  · intro i j hij
    exact (key i j).trans (if_neg hij)

/-- The counting step behind both capacity bounds. If `k` vectors `ψ i` and `k` matrices `E j`
satisfy `E j ψ i = 0` for `i ≠ j` and `E i ψ i ≠ 0`, the vectors are linearly independent,
so `k ≤ N`. -/
theorem card_le_of_separating {N k : ℕ} (ψ : Fin k → (Fin N → ℂ))
    (E : Fin k → Matrix (Fin N) (Fin N) ℂ) (hzero : ∀ i j, i ≠ j → E j *ᵥ ψ i = 0)
    (hne : ∀ j, E j *ᵥ ψ j ≠ 0) : k ≤ N := by
  have hli : LinearIndependent ℂ ψ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hsum : ∑ i, E j *ᵥ (c i • ψ i) = E j *ᵥ (c j • ψ j) :=
      Finset.sum_eq_single j
        (fun i _ hij => by rw [Matrix.mulVec_smul, hzero i j hij, smul_zero])
        (fun hj => absurd (Finset.mem_univ j) hj)
    have h1 : E j *ᵥ (∑ i, c i • ψ i) = c j • (E j *ᵥ ψ j) := by
      rw [Matrix.mulVec_sum, hsum, Matrix.mulVec_smul]
    rw [hc, Matrix.mulVec_zero] at h1
    rcases smul_eq_zero.mp h1.symm with h | h
    · exact h
    · exact absurd h (hne j)
  have hcard := hli.fintype_card_le_finrank
  simpa using hcard

/-- Two positive semidefinite matrices whose product has trace zero multiply to zero. Write
`ρ = Rᴴ R` and `E = Sᴴ S`. Then `tr(ρ E)` is the sum of the squared sizes of the entries of
`R Sᴴ`, so `R Sᴴ = 0`, and `E ρ = Sᴴ (R Sᴴ)ᴴ R = 0`. -/
theorem mul_eq_zero_of_trace_mul_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    (ρ E : Matrix n n ℂ)
    (hρ : ρ.PosSemidef) (hE : E.PosSemidef) (h : (ρ * E).trace = 0) : E * ρ = 0 := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hE.nonneg
  simp only [Matrix.star_eq_conjTranspose] at h ⊢
  have h1 : (Rᴴ * R * (Sᴴ * S)).trace = ((R * Sᴴ)ᴴ * (R * Sᴴ)).trace := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [show Rᴴ * R * (Sᴴ * S) = (Rᴴ * R * Sᴴ) * S by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at h
  have h2 : S * Rᴴ = 0 := by
    rw [← Matrix.conjTranspose_conjTranspose (S * Rᴴ), Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, h, Matrix.conjTranspose_zero]
  calc Sᴴ * S * (Rᴴ * R) = Sᴴ * (S * Rᴴ) * R := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h2, Matrix.mul_zero, Matrix.zero_mul]

/-- **The capacity of `N` levels, for mixed states.** Take a system with `N` levels, `k` states
`ρ i` (positive semidefinite matrices), and `k` outcomes `E j` of one measurement (positive
semidefinite matrices). Suppose the measurement tells the states apart perfectly: in the state
`ρ i` the outcome `E i` has chance `tr(ρ i E i) = 1`, and every other outcome has chance 0.
Then `k ≤ N`. This extends `capacity_le` from pure states to all states. The trace of `ρ i`
and the sum of the outcomes are not needed for the bound. -/
theorem capacity_le_mixed {N k : ℕ} (ρ E : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hρ : ∀ i, (ρ i).PosSemidef) (hE : ∀ j, (E j).PosSemidef)
    (hyes : ∀ i, (ρ i * E i).trace = 1) (hno : ∀ i j, i ≠ j → (ρ i * E j).trace = 0) :
    k ≤ N := by
  -- an impossible outcome kills the state
  have hzero : ∀ i j, i ≠ j → E j * ρ i = 0 := fun i j hij =>
    mul_eq_zero_of_trace_mul_eq_zero _ _ (hρ i) (hE j) (hno i j hij)
  -- a certain outcome does not, so some column of the state survives it
  have hex : ∀ i, ∃ u, E i *ᵥ (ρ i *ᵥ u) ≠ 0 := by
    intro i
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have h0 : E i * ρ i = 0 := by
      rw [Matrix.ext_iff_mulVec]
      intro v
      rw [← Matrix.mulVec_mulVec, hcon v, Matrix.zero_mulVec]
    have h1 := hyes i
    rw [Matrix.trace_mul_comm, h0, Matrix.trace_zero] at h1
    exact zero_ne_one h1
  choose u hu using hex
  refine card_le_of_separating (fun i => ρ i *ᵥ u i) E (fun i j hij => ?_) hu
  rw [Matrix.mulVec_mulVec, hzero i j hij, Matrix.zero_mulVec]

/-- **The mixed-state capacity bound is reached.** The hypotheses of `capacity_le_mixed` hold
with `k = N`: take `ρ i = E i =` the projection onto the `i`-th level. So the bound `k ≤ N` is
sharp and the hypotheses are not vacuous. -/
theorem capacity_le_mixed_attained (N : ℕ) :
    ∃ ρ E : Fin N → Matrix (Fin N) (Fin N) ℂ,
      (∀ i, (ρ i).PosSemidef) ∧ (∀ j, (E j).PosSemidef) ∧
      (∀ i, (ρ i * E i).trace = 1) ∧ (∀ i j, i ≠ j → (ρ i * E j).trace = 0) := by
  have hpsd : ∀ j : Fin N, (Matrix.single j j (1 : ℂ)).PosSemidef := by
    intro j
    rw [← Matrix.diagonal_single]
    refine Matrix.PosSemidef.diagonal fun l => ?_
    by_cases h : l = j
    · subst h
      simp
    · simp [h]
  refine ⟨fun i => Matrix.single i i 1, fun j => Matrix.single j j 1, hpsd, hpsd, ?_, ?_⟩
  · intro i
    simp [Matrix.single_mul_single_same, Matrix.trace_single_eq_same]
  · intro i j hij
    simp [hij]

/-! ## The trace rule gives valid odds -/

section Born

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The trace of the product of two positive matrices is a real number that is not negative.
This is the fact behind every probability in quantum theory. -/
theorem trace_mul_posSemidef_nonneg (ρ E : Matrix n n ℂ) (hρ : ρ.PosSemidef)
    (hE : E.PosSemidef) : 0 ≤ ((ρ * E).trace).re ∧ ((ρ * E).trace).im = 0 := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hE.nonneg
  have h1 : (ρ * (star B * B)).trace = (B * ρ * Bᴴ).trace := by
    rw [Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm (ρ * Bᴴ) B,
      ← Matrix.mul_assoc]
  have h2 : 0 ≤ (B * ρ * Bᴴ).trace := (hρ.mul_mul_conjTranspose_same B).trace_nonneg
  rw [h1]
  exact ⟨(Complex.nonneg_iff.mp h2).1, (Complex.nonneg_iff.mp h2).2.symm⟩

/-- **The trace rule is a valid rule for odds.** Let `ρ` be a state and `E` an outcome of a
measurement. Then `P(E) = tr(ρ E)` is a real number between 0 and 1. -/
theorem born_probability_valid (ρ E : Matrix n n ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hE : E.PosSemidef) (hE1 : (1 - E).PosSemidef) :
    0 ≤ ((ρ * E).trace).re ∧ ((ρ * E).trace).re ≤ 1 ∧ ((ρ * E).trace).im = 0 := by
  obtain ⟨h1, h2⟩ := trace_mul_posSemidef_nonneg ρ E hρ hE
  obtain ⟨h3, _⟩ := trace_mul_posSemidef_nonneg ρ (1 - E) hρ hE1
  have h4 : (ρ * (1 - E)).trace = 1 - (ρ * E).trace := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, htr]
  rw [h4, Complex.sub_re, Complex.one_re] at h3
  exact ⟨h1, by linarith, h2⟩

/-- **The odds of one measurement add up to one.** If the outcomes `E a` of a measurement add
up to the identity, their chances in any state add up to 1. -/
theorem probabilities_sum_to_one {ι : Type*} [Fintype ι] (ρ : Matrix n n ℂ)
    (htr : ρ.trace = 1) (E : ι → Matrix n n ℂ) (hsum : ∑ a, E a = 1) :
    ∑ a, (ρ * E a).trace = 1 := by
  rw [← Matrix.trace_sum, ← Matrix.mul_sum, hsum, Matrix.mul_one, htr]

/-! ## Reversible changes keep states valid -/

/-- **A reversible change sends states to states.** Let `U` be unitary and `ρ` a state. Then
`U ρ Uᴴ` is again a state. It also has the same purity `tr(ρ²)`, so a pure state stays pure
and a mixed state stays mixed. -/
theorem unitary_keeps_states (U ρ : Matrix n n ℂ) (hU : Uᴴ * U = 1) (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) :
    (U * ρ * Uᴴ).PosSemidef ∧ (U * ρ * Uᴴ).trace = 1 ∧
      ((U * ρ * Uᴴ) * (U * ρ * Uᴴ)).trace = (ρ * ρ).trace := by
  refine ⟨hρ.mul_mul_conjTranspose_same U, ?_, ?_⟩
  · rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, htr]
  · have h : U * ρ * Uᴴ * (U * ρ * Uᴴ) = U * (ρ * ρ) * Uᴴ := by
      calc U * ρ * Uᴴ * (U * ρ * Uᴴ) = U * ρ * (Uᴴ * U) * ρ * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * (ρ * ρ) * Uᴴ := by rw [hU, Matrix.mul_one, Matrix.mul_assoc U ρ ρ]
    rw [h, Matrix.trace_mul_cycle, hU, Matrix.one_mul]

/-- **A reversible change alters no probability.** Change the state and the measurement by the
same unitary matrix. Every chance stays what it was. -/
theorem unitary_keeps_probabilities (U ρ E : Matrix n n ℂ) (hU : Uᴴ * U = 1) :
    (U * ρ * Uᴴ * (U * E * Uᴴ)).trace = (ρ * E).trace := by
  have h : U * ρ * Uᴴ * (U * E * Uᴴ) = U * (ρ * E) * Uᴴ := by
    calc U * ρ * Uᴴ * (U * E * Uᴴ) = U * ρ * (Uᴴ * U) * E * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (ρ * E) * Uᴴ := by rw [hU, Matrix.mul_one, Matrix.mul_assoc U ρ E]
  rw [h, Matrix.trace_mul_cycle, hU, Matrix.one_mul]

/-- A yes-or-no question has an average between -1 and 1. Here `A` is an observable with
readings `+1` and `-1` (it is Hermitian and squares to one) and `α` is a state. The average
`tr(α A)` is a real number of size at most one. -/
theorem expectation_bound (α A : Matrix n n ℂ) (hα : α.PosSemidef) (htr : α.trace = 1)
    (hA : A.IsHermitian) (hA2 : A * A = 1) :
    |((α * A).trace).re| ≤ 1 ∧ ((α * A).trace).im = 0 := by
  have hminus : (1 - A)ᴴ * (1 - A) = (1 - A) + (1 - A) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hA.eq]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hA2]
    abel
  have hplus : (1 + A)ᴴ * (1 + A) = (1 + A) + (1 + A) := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hA.eq]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hA2]
    abel
  obtain ⟨h1, h2⟩ := trace_mul_posSemidef_nonneg α _ hα
    (Matrix.posSemidef_conjTranspose_mul_self (1 - A))
  obtain ⟨h3, _⟩ := trace_mul_posSemidef_nonneg α _ hα
    (Matrix.posSemidef_conjTranspose_mul_self (1 + A))
  have tminus : (α * ((1 - A) + (1 - A))).trace
      = (1 - (α * A).trace) + (1 - (α * A).trace) := by
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, htr]
  have tplus : (α * ((1 + A) + (1 + A))).trace
      = (1 + (α * A).trace) + (1 + (α * A).trace) := by
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_add, Matrix.mul_one, Matrix.trace_add, htr]
  rw [hminus, tminus, Complex.add_re, Complex.sub_re, Complex.one_re] at h1
  rw [hminus, tminus, Complex.add_im, Complex.sub_im, Complex.one_im] at h2
  rw [hplus, tplus, Complex.add_re, Complex.add_re, Complex.one_re] at h3
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩

omit [DecidableEq n] in
/-- Mixing cannot raise an average. If every state `ρ k` of a list gives an average of size
at most `c` for the quantity `C`, so does any mixture of the list with weights `p k`. -/
theorem mixture_bound {κ : Type*} [Fintype κ] (p : κ → ℝ) (hp : ∀ k, 0 ≤ p k)
    (hp1 : ∑ k, p k = 1) (ρ : κ → Matrix n n ℂ) (C : Matrix n n ℂ) (c : ℝ)
    (h : ∀ k, |((ρ k * C).trace).re| ≤ c) :
    |(((∑ k, p k • ρ k) * C).trace).re| ≤ c := by
  have hsum : (((∑ k, p k • ρ k) * C).trace).re = ∑ k, p k * ((ρ k * C).trace).re := by
    rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
  rw [hsum]
  calc |∑ k, p k * ((ρ k * C).trace).re| ≤ ∑ k, |p k * ((ρ k * C).trace).re| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, p k * c := Finset.sum_le_sum fun k _ => by
        rw [abs_mul, abs_of_nonneg (hp k)]
        exact mul_le_mul_of_nonneg_left (h k) (hp k)
    _ = c := by rw [← Finset.sum_mul, hp1, one_mul]

end Born

/-! ## Step 5: without entanglement the CHSH bound holds -/

/-- The CHSH bound for four numbers. If `a`, `a'`, `b`, `b'` all have size at most one, the
CHSH combination has size at most two. -/
theorem chsh_real (a a' b b' : ℝ) (ha : |a| ≤ 1) (ha' : |a'| ≤ 1) (hb : |b| ≤ 1)
    (hb' : |b'| ≤ 1) : |a * b + a * b' + a' * b - a' * b'| ≤ 2 := by
  have h1 : |a * (b + b')| ≤ |b + b'| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ha
  have h2 : |a' * (b - b')| ≤ |b - b'| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ha'
  have h3 : |b + b'| + |b - b'| ≤ 2 := by
    rw [abs_le] at hb hb'
    rcases abs_cases (b + b') with ⟨h, _⟩ | ⟨h, _⟩ <;>
      rcases abs_cases (b - b') with ⟨h', _⟩ | ⟨h', _⟩ <;> linarith
  have e : a * b + a * b' + a' * b - a' * b' = a * (b + b') + a' * (b - b') := by ring
  rw [e]
  exact (abs_add_le _ _).trans (by linarith)

section CHSH

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [DecidableEq m] [DecidableEq n] in
/-- For a pair of systems prepared separately, the average of a product is the product of the
averages. -/
theorem trace_kronecker_mul (α A : Matrix m m ℂ) (β B : Matrix n n ℂ) :
    ((α ⊗ₖ β) * (A ⊗ₖ B)).trace = (α * A).trace * (β * B).trace := by
  exact Theory.Composite.product_correlations_factorize α A β B

/-- **No entanglement, no violation: product states.** Alice holds a state `α` and Bob holds
a state `β`, prepared separately. Each of them picks one of two sharp yes-or-no measurements
with readings `+1` and `-1` (`A * A = 1`). Then the CHSH combination of the four average
products has size at most 2. For any two-outcome measurements see `chsh_product_states_unsharp`.
-/
theorem chsh_product_states (α : Matrix m m ℂ) (β : Matrix n n ℂ)
    (hα : α.PosSemidef) (hαtr : α.trace = 1) (hβ : β.PosSemidef) (hβtr : β.trace = 1)
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ)
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian) (hB₀ : B₀.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hA₀sq : A₀ * A₀ = 1) (hA₁sq : A₁ * A₁ = 1) (hB₀sq : B₀ * B₀ = 1) (hB₁sq : B₁ * B₁ = 1) :
    |(((α ⊗ₖ β) * (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace).re| ≤ 2 := by
  obtain ⟨ha₀, ia₀⟩ := expectation_bound α A₀ hα hαtr hA₀ hA₀sq
  obtain ⟨ha₁, ia₁⟩ := expectation_bound α A₁ hα hαtr hA₁ hA₁sq
  obtain ⟨hb₀, ib₀⟩ := expectation_bound β B₀ hβ hβtr hB₀ hB₀sq
  obtain ⟨hb₁, ib₁⟩ := expectation_bound β B₁ hβ hβtr hB₁ hB₁sq
  have key : ((α ⊗ₖ β) * (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace
      = (α * A₀).trace * (β * B₀).trace + (α * A₀).trace * (β * B₁).trace
        + (α * A₁).trace * (β * B₀).trace - (α * A₁).trace * (β * B₁).trace := by
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_add, trace_kronecker_mul, trace_kronecker_mul, trace_kronecker_mul,
      trace_kronecker_mul]
  have hre : ((α * A₀).trace * (β * B₀).trace + (α * A₀).trace * (β * B₁).trace
        + (α * A₁).trace * (β * B₀).trace - (α * A₁).trace * (β * B₁).trace).re
      = ((α * A₀).trace).re * ((β * B₀).trace).re + ((α * A₀).trace).re * ((β * B₁).trace).re
        + ((α * A₁).trace).re * ((β * B₀).trace).re
        - ((α * A₁).trace).re * ((β * B₁).trace).re := by
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, ia₀, ia₁, ib₀, ib₁, mul_zero,
      sub_zero]
  rw [key, hre]
  exact chsh_real _ _ _ _ ha₀ ha₁ hb₀ hb₁

/-- **No entanglement, no violation: mixtures.** Let the pair be in any mixture of separately
prepared states: with chance `p k` Alice holds `α k` and Bob holds `β k`. This covers every
preparation that uses shared randomness and no entanglement. Then the CHSH combination still
has size at most 2, for sharp measurements with readings `±1`. Step 5's quantum value `2√2`
therefore needs entanglement. `chsh_separable_unsharp` drops the sharpness. -/
theorem chsh_separable {κ : Type*} [Fintype κ] (p : κ → ℝ) (hp : ∀ k, 0 ≤ p k)
    (hp1 : ∑ k, p k = 1) (α : κ → Matrix m m ℂ) (β : κ → Matrix n n ℂ)
    (hα : ∀ k, (α k).PosSemidef) (hαtr : ∀ k, (α k).trace = 1)
    (hβ : ∀ k, (β k).PosSemidef) (hβtr : ∀ k, (β k).trace = 1)
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ)
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian) (hB₀ : B₀.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hA₀sq : A₀ * A₀ = 1) (hA₁sq : A₁ * A₁ = 1) (hB₀sq : B₀ * B₀ = 1) (hB₁sq : B₁ * B₁ = 1) :
    |(((∑ k, p k • (α k ⊗ₖ β k)) *
        (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace).re| ≤ 2 :=
  mixture_bound p hp hp1 (fun k => α k ⊗ₖ β k) _ 2 fun k =>
    chsh_product_states (α k) (β k) (hα k) (hαtr k) (hβ k) (hβtr k) A₀ A₁ B₀ B₁
      hA₀ hA₁ hB₀ hB₁ hA₀sq hA₁sq hB₀sq hB₁sq

end CHSH

/-! ### Any two-outcome measurement, not only sharp ones -/

section Unsharp

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A yes-or-no question with readings in `[-1, 1]` has an average between -1 and 1. Here `A`
is any observable with `-1 ≤ A ≤ 1`, that is `1 - A` and `1 + A` positive semidefinite. This
covers every two-outcome measurement: with outcome matrices `E` and `1 - E`, the observable is
`A = 2E - 1`. The average `tr(α A)` is a real number of size at most one. -/
theorem expectation_bound_of_le (α A : Matrix n n ℂ) (hα : α.PosSemidef) (htr : α.trace = 1)
    (hminus : (1 - A).PosSemidef) (hplus : (1 + A).PosSemidef) :
    |((α * A).trace).re| ≤ 1 ∧ ((α * A).trace).im = 0 := by
  obtain ⟨h1, h2⟩ := trace_mul_posSemidef_nonneg α _ hα hminus
  obtain ⟨h3, _⟩ := trace_mul_posSemidef_nonneg α _ hα hplus
  have tminus : (α * (1 - A)).trace = 1 - (α * A).trace := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, htr]
  have tplus : (α * (1 + A)).trace = 1 + (α * A).trace := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.trace_add, htr]
  rw [tminus, Complex.sub_re, Complex.one_re] at h1
  rw [tminus, Complex.sub_im, Complex.one_im] at h2
  rw [tplus, Complex.add_re, Complex.one_re] at h3
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩

/-- A sharp observable with readings `+1` and `-1` (Hermitian, `A * A = 1`) lies between `-1`
and `1`. So the theorems of this section include the sharp case. -/
theorem sharp_le_one (A : Matrix n n ℂ) (hA : A.IsHermitian) (hA2 : A * A = 1) :
    (1 - A).PosSemidef ∧ (1 + A).PosSemidef := by
  have hminus : (1 - A) = (1 / 2 : ℂ) • ((1 - A)ᴴ * (1 - A)) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hA.eq]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hA2]
    rw [← sub_eq_zero]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    ring
  have hplus : (1 + A) = (1 / 2 : ℂ) • ((1 + A)ᴴ * (1 + A)) := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hA.eq]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hA2]
    rw [← sub_eq_zero]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul]
    ring
  have hhalf : (0 : ℂ) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.zero_le_real.mpr (by norm_num)
  constructor
  · rw [hminus]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).smul hhalf
  · rw [hplus]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).smul hhalf

end Unsharp

section CHSHUnsharp

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **No entanglement, no violation, for any two-outcome measurements: product states.** As
`chsh_product_states`, but each of the four observables need only lie between `-1` and `1`
(`1 - A` and `1 + A` positive semidefinite). This covers every two-outcome measurement, sharp
or not. -/
theorem chsh_product_states_unsharp (α : Matrix m m ℂ) (β : Matrix n n ℂ)
    (hα : α.PosSemidef) (hαtr : α.trace = 1) (hβ : β.PosSemidef) (hβtr : β.trace = 1)
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ)
    (hA₀m : (1 - A₀).PosSemidef) (hA₀p : (1 + A₀).PosSemidef)
    (hA₁m : (1 - A₁).PosSemidef) (hA₁p : (1 + A₁).PosSemidef)
    (hB₀m : (1 - B₀).PosSemidef) (hB₀p : (1 + B₀).PosSemidef)
    (hB₁m : (1 - B₁).PosSemidef) (hB₁p : (1 + B₁).PosSemidef) :
    |(((α ⊗ₖ β) * (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace).re| ≤ 2 := by
  obtain ⟨ha₀, ia₀⟩ := expectation_bound_of_le α A₀ hα hαtr hA₀m hA₀p
  obtain ⟨ha₁, ia₁⟩ := expectation_bound_of_le α A₁ hα hαtr hA₁m hA₁p
  obtain ⟨hb₀, ib₀⟩ := expectation_bound_of_le β B₀ hβ hβtr hB₀m hB₀p
  obtain ⟨hb₁, ib₁⟩ := expectation_bound_of_le β B₁ hβ hβtr hB₁m hB₁p
  have key : ((α ⊗ₖ β) * (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace
      = (α * A₀).trace * (β * B₀).trace + (α * A₀).trace * (β * B₁).trace
        + (α * A₁).trace * (β * B₀).trace - (α * A₁).trace * (β * B₁).trace := by
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_add, trace_kronecker_mul, trace_kronecker_mul, trace_kronecker_mul,
      trace_kronecker_mul]
  have hre : ((α * A₀).trace * (β * B₀).trace + (α * A₀).trace * (β * B₁).trace
        + (α * A₁).trace * (β * B₀).trace - (α * A₁).trace * (β * B₁).trace).re
      = ((α * A₀).trace).re * ((β * B₀).trace).re + ((α * A₀).trace).re * ((β * B₁).trace).re
        + ((α * A₁).trace).re * ((β * B₀).trace).re
        - ((α * A₁).trace).re * ((β * B₁).trace).re := by
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, ia₀, ia₁, ib₀, ib₁, mul_zero,
      sub_zero]
  rw [key, hre]
  exact chsh_real _ _ _ _ ha₀ ha₁ hb₀ hb₁

/-- **No entanglement, no violation, for any two-outcome measurements: mixtures.** As
`chsh_separable`, but each of the four observables need only lie between `-1` and `1`. Any
mixture of separately prepared states, measured with any two-outcome measurements, has a CHSH
combination of size at most 2. -/
theorem chsh_separable_unsharp {κ : Type*} [Fintype κ] (p : κ → ℝ) (hp : ∀ k, 0 ≤ p k)
    (hp1 : ∑ k, p k = 1) (α : κ → Matrix m m ℂ) (β : κ → Matrix n n ℂ)
    (hα : ∀ k, (α k).PosSemidef) (hαtr : ∀ k, (α k).trace = 1)
    (hβ : ∀ k, (β k).PosSemidef) (hβtr : ∀ k, (β k).trace = 1)
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ)
    (hA₀m : (1 - A₀).PosSemidef) (hA₀p : (1 + A₀).PosSemidef)
    (hA₁m : (1 - A₁).PosSemidef) (hA₁p : (1 + A₁).PosSemidef)
    (hB₀m : (1 - B₀).PosSemidef) (hB₀p : (1 + B₀).PosSemidef)
    (hB₁m : (1 - B₁).PosSemidef) (hB₁p : (1 + B₁).PosSemidef) :
    |(((∑ k, p k • (α k ⊗ₖ β k)) *
        (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace).re| ≤ 2 :=
  mixture_bound p hp hp1 (fun k => α k ⊗ₖ β k) _ 2 fun k =>
    chsh_product_states_unsharp (α k) (β k) (hα k) (hαtr k) (hβ k) (hβtr k) A₀ A₁ B₀ B₁
      hA₀m hA₀p hA₁m hA₁p hB₀m hB₀p hB₁m hB₁p

end CHSHUnsharp

end Theory.Capacity
end

/- math/CHSHMoments.lean -/
section
/-!
# A second-moment form of the CHSH inequality

The real part of the weighted trace gives a positive semidefinite pairing.
Taking a discriminant in a free scalar gives a bound in terms of the
actual second moments. The four operators can act on a common space.
Commutativity and a tensor factorization are unnecessary at this stage.
-/
namespace Theory.CHSHMoments
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
variable {ι : Type*} [Fintype ι]
local notation "M" => Matrix ι ι ℂ

def corr (ρ X Y : M) : ℝ := (ρ * (Xᴴ * Y)).trace.re

def score (ρ X Y U V : M) : ℝ :=
  corr ρ X U + corr ρ X V + corr ρ Y U - corr ρ Y V

variable {ρ : Matrix ι ι ℂ}

theorem corr_nonneg (hp : ρ.PosSemidef) (X : M) : 0 ≤ corr ρ X X := by
  classical
  exact (Capacity.trace_mul_posSemidef_nonneg _ _ hp (posSemidef_conjTranspose_mul_self X)).1

theorem corr_symm (hp : ρ.PosSemidef) (X Y : M) : corr ρ X Y = corr ρ Y X := by
  have e : conj ((ρ * (Xᴴ * Y)).trace : ℂ) = (ρ * (Yᴴ * X)).trace := by
    rw [← Complex.star_def,← trace_conjTranspose,conjTranspose_mul,hp.isHermitian.eq,
      conjTranspose_mul,conjTranspose_conjTranspose,trace_mul_comm]
  exact (Complex.conj_re _).symm.trans (congrArg Complex.re e)

theorem add_right (ρ X Y Z : M) : corr ρ X (Y+Z) = corr ρ X Y + corr ρ X Z := by
  simp [corr,Matrix.mul_add]

theorem sub_right (ρ X Y Z : M) : corr ρ X (Y-Z) = corr ρ X Y - corr ρ X Z := by
  simp [corr,Matrix.mul_sub]

theorem scale_right (ρ X Y : M) (t : ℝ) : corr ρ X (t • Y) = t * corr ρ X Y := by
  simp [corr,Complex.real_smul]

theorem residual (hp : ρ.PosSemidef) (X Y : M) (t : ℝ) :
    corr ρ (X-t • Y) (X-t • Y) =
      corr ρ X X - 2*t*corr ρ X Y + t^2 * corr ρ Y Y := by
  rw [sub_right,scale_right,corr_symm hp _ X,corr_symm hp _ Y,sub_right,sub_right,
    scale_right,scale_right,corr_symm hp Y X]
  ring

theorem parallelogram (hp : ρ.PosSemidef) (U V : M) :
    corr ρ (U+V) (U+V) + corr ρ (U-V) (U-V) = 2 * (corr ρ U U + corr ρ V V) := by
  rw [add_right,sub_right,corr_symm hp _ U,corr_symm hp _ V,corr_symm hp (U-V) U,
    corr_symm hp (U-V) V,add_right,add_right,sub_right,sub_right]
  ring

/-- The deficit at any scale is exactly the sum of two squared residuals. -/
theorem squares (hp : ρ.PosSemidef) (X Y U V : M) (t : ℝ) :
    corr ρ (X-t • (U+V)) (X-t • (U+V)) + corr ρ (Y-t • (U-V)) (Y-t • (U-V)) =
      (2*(corr ρ U U + corr ρ V V)) * (t*t) + (-2*score ρ X Y U V)*t +
        (corr ρ X X + corr ρ Y Y) := by
  rw [residual hp,residual hp,add_right,sub_right,score]
  linear_combination t^2 * parallelogram hp U V

/-- This includes the degenerate case of vanishing second moments. -/
theorem moment_bound (hp : ρ.PosSemidef) (X Y U V : M) :
    score ρ X Y U V ^ 2 ≤ 2 * (corr ρ X X + corr ρ Y Y) * (corr ρ U U + corr ρ V V) := by
  have h := discrim_le_zero (fun t => (add_nonneg (corr_nonneg hp _) (corr_nonneg hp _)).trans_eq
    (squares hp X Y U V t))
  unfold discrim at h
  linarith only [h]

theorem unit_bound (hp : ρ.PosSemidef) {X Y U V : M}
    (hx : corr ρ X X ≤ 1) (hy : corr ρ Y Y ≤ 1)
    (hu : corr ρ U U ≤ 1) (hv : corr ρ V V ≤ 1) :
    |score ρ X Y U V| ≤ 2 * √2 := by
  have h := moment_bound hp X Y U V
  have h₁ := add_le_add hx hy
  have h₂ := add_le_add hu hv
  have upper : 2*(corr ρ X X + corr ρ Y Y)*(corr ρ U U + corr ρ V V) ≤ 2*(1+1)*(1+1) :=
    mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num)) h₂
      (add_nonneg (corr_nonneg hp _) (corr_nonneg hp _)) (by norm_num)
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linarith only [h,upper]

/-- A near-maximal score forces both the four second moments and the
alignment of the two pairs. The equality is a decomposition into six
nonnegative terms when each second moment is at most one. -/
theorem deficit (hp : ρ.PosSemidef) (X Y U V : M) :
    let t := √2 / 2
    √2 * (2*√2 - score ρ X Y U V) =
      corr ρ (X-t • (U+V)) (X-t • (U+V)) + corr ρ (Y-t • (U-V)) (Y-t • (U-V)) +
      (1-corr ρ X X) + (1-corr ρ Y Y) + (1-corr ρ U U) + (1-corr ρ V V) := by
  intro t
  rw [squares hp,show t*t = 1/2 by
    dsimp [t]
    rw [div_mul_div_comm,Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num]
  dsimp [t]
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

variable [DecidableEq ι]

theorem second_le_one (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    {X : M} (hx : (1 - Xᴴ * X).PosSemidef) : corr ρ X X ≤ 1 := by
  have h := (Capacity.trace_mul_posSemidef_nonneg _ _ hp hx).1
  rwa [Matrix.mul_sub,Matrix.mul_one,trace_sub,ht,Complex.sub_re,Complex.one_re,
    sub_nonneg] at h

/-- A binary observable with spectrum in the unit interval about zero
has second moment at most one. Both endpoints can be absent. -/
theorem square_le_one {X : M} (lo : (1+X).PosSemidef) (hi : (1-X).PosSemidef) :
    (1 - X * X).PosSemidef := by
  have c : Commute (1+X) (1-X) := by
    show (1+X)*(1-X) = (1-X)*(1+X)
    noncomm_ring
  have h := Commute.mul_nonneg lo.nonneg hi.nonneg c
  rw [show (1+X)*(1-X) = 1-X*X by noncomm_ring] at h
  exact Matrix.nonneg_iff_posSemidef.mp h

omit [Fintype ι] in
theorem hermitian_of_lower {X : M} (lo : (1+X).PosSemidef) : X.IsHermitian := by
  have h := lo.isHermitian.eq
  rw [conjTranspose_add,conjTranspose_one] at h
  exact add_left_cancel h

section Product
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
local notation "L" => Matrix m m ℂ
local notation "R" => Matrix n n ℂ
local notation "P" => Matrix (m × n) (m × n) ℂ

theorem tensor_bound {σ : P} (hp : σ.PosSemidef) (ht : σ.trace = 1)
    (A B : L) (C D : R)
    (ha : A.IsHermitian) (hb : B.IsHermitian) (hc : C.IsHermitian) (hd : D.IsHermitian)
    (sa : (1-A*A).PosSemidef) (sb : (1-B*B).PosSemidef)
    (sc : (1-C*C).PosSemidef) (sd : (1-D*D).PosSemidef) :
    |(σ * (A ⊗ₖ C + A ⊗ₖ D + B ⊗ₖ C - B ⊗ₖ D)).trace.re| ≤ 2 * √2 ∧
      (σ * (A ⊗ₖ C + A ⊗ₖ D + B ⊗ₖ C - B ⊗ₖ D)).trace.im = 0 := by
  have lm (X : L) (hx : X.IsHermitian) (h : (1-X*X).PosSemidef) :
      corr σ (X ⊗ₖ (1 : R)) (X ⊗ₖ (1 : R)) ≤ 1 := by
    apply second_le_one hp ht
    rw [conjTranspose_kronecker,hx.eq,conjTranspose_one,← mul_kronecker_mul,one_mul]
    have eq : (1-X*X) ⊗ₖ (1 : R) = 1 - (X*X) ⊗ₖ (1 : R) := by
      rw [← one_kronecker_one (α := ℂ) (m := m) (n := n)]
      ext ⟨i,j⟩ ⟨k,l⟩
      simp only [kroneckerMap_apply,Matrix.sub_apply,sub_mul]
    exact eq ▸ h.kronecker PosSemidef.one
  have rm (X : R) (hx : X.IsHermitian) (h : (1-X*X).PosSemidef) :
      corr σ ((1 : L) ⊗ₖ X) ((1 : L) ⊗ₖ X) ≤ 1 := by
    apply second_le_one hp ht
    rw [conjTranspose_kronecker,conjTranspose_one,hx.eq,← mul_kronecker_mul,one_mul]
    have eq : (1 : L) ⊗ₖ (1-X*X) = 1 - (1 : L) ⊗ₖ (X*X) := by
      rw [← one_kronecker_one (α := ℂ) (m := m) (n := n)]
      ext ⟨i,j⟩ ⟨k,l⟩
      simp only [kroneckerMap_apply,Matrix.sub_apply,mul_sub]
    exact eq ▸ PosSemidef.one.kronecker h
  constructor
  · have b := unit_bound hp (lm A ha sa) (lm B hb sb) (rm C hc sc) (rm D hd sd)
    simpa only [score,corr,conjTranspose_kronecker,ha.eq,hb.eq,conjTranspose_one,
      ← mul_kronecker_mul,mul_one,one_mul,Matrix.mul_sub,Matrix.mul_add,trace_add,
      trace_sub,Complex.add_re,Complex.sub_re] using b
  · let X := A ⊗ₖ C + A ⊗ₖ D + B ⊗ₖ C - B ⊗ₖ D
    have self : Xᴴ = X := by
      simp only [X,conjTranspose_add,conjTranspose_sub,conjTranspose_kronecker,ha.eq,hb.eq,hc.eq,hd.eq]
    have h : conj (σ * X).trace = (σ * X).trace := by
      rw [← Complex.star_def,← trace_conjTranspose,conjTranspose_mul,hp.isHermitian.eq,self,trace_mul_comm]
    exact Complex.conj_eq_iff_im.mp h

/-- Tsirelson's bound for arbitrary two-outcome measurements. The
observable associated to the first effect E is E − (1 − E). -/
theorem unsharp {σ : P} (hp : σ.PosSemidef) (ht : σ.trace = 1)
    (A B : L) (C D : R)
    (ha : (1+A).PosSemidef) (ha' : (1-A).PosSemidef)
    (hb : (1+B).PosSemidef) (hb' : (1-B).PosSemidef)
    (hc : (1+C).PosSemidef) (hc' : (1-C).PosSemidef)
    (hd : (1+D).PosSemidef) (hd' : (1-D).PosSemidef) :
    |(σ * (A ⊗ₖ C + A ⊗ₖ D + B ⊗ₖ C - B ⊗ₖ D)).trace.re| ≤ 2 * √2 ∧
      (σ * (A ⊗ₖ C + A ⊗ₖ D + B ⊗ₖ C - B ⊗ₖ D)).trace.im = 0 :=
  tensor_bound hp ht A B C D (hermitian_of_lower ha) (hermitian_of_lower hb)
    (hermitian_of_lower hc) (hermitian_of_lower hd) (square_le_one ha ha')
    (square_le_one hb hb') (square_le_one hc hc') (square_le_one hd hd')

end Product
end
end Theory.CHSHMoments
end

/- math/Locc.lean -/
section
/-!
# Classical signals cannot create entanglement

The page says that two parties who exchange only classical signals can never create
entanglement. The test in which gravity is asked to entangle two masses is built on that
fact. This file checks the core of it for a pair of systems with any finite numbers of levels.

Alice holds one system and Bob holds the other. Each may do anything to the system in hand,
and they may talk on the phone. They may not send quantum systems to each other. Such a
procedure is called LOCC, for local operations and classical communication.

## Main results

* `Separable`: a state of the pair is unentangled when it is a finite sum of products of
  positive matrices, one factor for Alice and one for Bob.
* `Separable.local`: an operation by Alice on her part and one by Bob on his keep a state
  unentangled.
* `Separable.locc_round`: so does a whole round. Alice measures, tells Bob the outcome, and
  Bob acts in a way that may depend on what he heard. `locc_round_trace` says that a round
  keeps the trace.
* `Separable.chsh`: an unentangled state never beats 2 in the CHSH game.
* `locc_cannot_beat_chsh`: so a round cannot turn an unentangled state into one that beats 2.
* `Reachable`: a whole procedure with any number of steps. At each step one party measures
  and announces the outcome, and what happens next may depend on everything announced so far.
  `Reachable.separable` says that the state stays unentangled. `Reachable.chsh` says that it
  never beats 2.
* `singlet_chsh_sqrt_two`: the singlet scores `2√2`, which is more than 2.
* `singlet_not_separable` and `singlet_not_reachable`: so the singlet is entangled, and no
  such procedure makes it from an unentangled state.
* `tsirelson_state`: in every state of the pair the CHSH average is a real number of size at
  most `2√2`. The second-moment estimate also covers unsharp measurements.

`Reachable` keeps the sizes of Alice's and Bob's systems fixed. So it has no added systems
(ancillas) and no discarding. The last section lifts that restriction:

* `LabState`, `LabReachable`: a procedure in which each step is a measurement by one party with
  operators that may change the size of that party's system, the addition of a local system in
  any state, or the discarding of a local part (a partial trace). The step taken may depend on
  every outcome announced so far.
* `Separable.map`, `Separable.ancillaAlice`, `Separable.traceOutAlice` and the mirror ones for
  Bob: each such step keeps a state unentangled.
* `LabReachable.separable`, `LabReachable.trace_eq`, `LabReachable.chsh`,
  `singlet_not_labReachable`: so these procedures keep the trace, never create entanglement,
  never beat 2, and never make a singlet. `labReachable_of_reachable` says they include
  `Reachable`, and `labReachable_ancilla_discard` shows a run that adds and removes a system.

## Conventions

A state of the pair is a matrix on the index type `m × n`. Alice's operators are `A i`, where
`i` is the outcome she announces. Bob's are `B i j`. A round keeps the trace when
`∑ i, (A i)ᴴ * A i = 1` and, for each `i`, `∑ j, (B i j)ᴴ * B i j = 1`. These are the usual
conditions on the operators of a measurement, or of any physical operation. One branch of a
measurement is not rescaled, so its trace is the chance of that outcome.
-/

namespace Theory.Locc

open Matrix
open scoped ComplexOrder MatrixOrder Kronecker

/-! ## Unentangled states -/

section Basic

variable {m n : Type*}

/-- A state of a pair is unentangled (separable) when it is a finite sum of products of
positive matrices. No normalization is asked here. The trace is handled separately. -/
def Separable (ρ : Matrix (m × n) (m × n) ℂ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (α : κ → Matrix m m ℂ) (β : κ → Matrix n n ℂ),
    (∀ k, (α k).PosSemidef) ∧ (∀ k, (β k).PosSemidef) ∧ ρ = ∑ k, α k ⊗ₖ β k

/-- A product of two positive matrices is unentangled. -/
theorem separable_product {α : Matrix m m ℂ} {β : Matrix n n ℂ} (hα : α.PosSemidef)
    (hβ : β.PosSemidef) : Separable (α ⊗ₖ β) :=
  ⟨Unit, inferInstance, fun _ => α, fun _ => β, fun _ => hα, fun _ => hβ, by simp⟩

/-- The zero matrix counts as unentangled. It is the empty sum. -/
theorem Separable.zero : Separable (0 : Matrix (m × n) (m × n) ℂ) :=
  ⟨Empty, inferInstance, fun _ => 0, fun _ => 0, fun k => k.elim, fun k => k.elim, by simp⟩

/-- Two unentangled states add up to an unentangled state. -/
theorem Separable.add {ρ σ : Matrix (m × n) (m × n) ℂ} (hρ : Separable ρ)
    (hσ : Separable σ) : Separable (ρ + σ) := by
  obtain ⟨κ₁, _, α₁, β₁, hα₁, hβ₁, rfl⟩ := hρ
  obtain ⟨κ₂, _, α₂, β₂, hα₂, hβ₂, rfl⟩ := hσ
  refine ⟨κ₁ ⊕ κ₂, inferInstance, Sum.elim α₁ α₂, Sum.elim β₁ β₂, ?_, ?_, ?_⟩
  · rintro (k | k)
    · exact hα₁ k
    · exact hα₂ k
  · rintro (k | k)
    · exact hβ₁ k
    · exact hβ₂ k
  · exact (Fintype.sum_sum_type fun k => Sum.elim α₁ α₂ k ⊗ₖ Sum.elim β₁ β₂ k).symm

/-- Any finite sum of unentangled states is unentangled. -/
theorem Separable.sum {ι : Type*} (s : Finset ι) (ρ : ι → Matrix (m × n) (m × n) ℂ)
    (h : ∀ i ∈ s, Separable (ρ i)) : Separable (∑ i ∈ s, ρ i) :=
  Finset.sum_induction ρ Separable (fun _ _ => Separable.add) Separable.zero h

/-- A multiple of an unentangled state by a number that is not negative is unentangled. -/
theorem Separable.smul {ρ : Matrix (m × n) (m × n) ℂ} (hρ : Separable ρ) {c : ℝ}
    (hc : 0 ≤ c) : Separable ((c : ℂ) • ρ) := by
  obtain ⟨κ, _, α, β, hα, hβ, rfl⟩ := hρ
  refine ⟨κ, inferInstance, fun k => (c : ℂ) • α k, β, fun k => ?_, hβ, ?_⟩
  · exact (hα k).smul (Complex.zero_le_real.mpr hc)
  · rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => (Matrix.smul_kronecker _ _ _).symm

/-- A product with a sum on the right is the sum of the products. -/
theorem kronecker_sum {ι : Type*} (s : Finset ι) (X : Matrix m m ℂ) (Y : ι → Matrix n n ℂ) :
    X ⊗ₖ (∑ j ∈ s, Y j) = ∑ j ∈ s, X ⊗ₖ Y j := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.sum_apply, Finset.mul_sum]

/-- A product with a sum on the left is the sum of the products. -/
theorem sum_kronecker {ι : Type*} (s : Finset ι) (X : ι → Matrix m m ℂ) (Y : Matrix n n ℂ) :
    (∑ i ∈ s, X i) ⊗ₖ Y = ∑ i ∈ s, X i ⊗ₖ Y := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.sum_apply, Finset.sum_mul]

end Basic

/-! ## Local operations and classical communication -/

section Operations

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Local operations keep a state unentangled.** Alice applies `A` to her part and Bob
applies `B` to his. Here `A` and `B` are any matrices, for example one branch of a
measurement. -/
theorem Separable.local {ρ : Matrix (m × n) (m × n) ℂ} (hρ : Separable ρ) (A : Matrix m m ℂ)
    (B : Matrix n n ℂ) : Separable ((A ⊗ₖ B) * ρ * (A ⊗ₖ B)ᴴ) := by
  obtain ⟨κ, _, α, β, hα, hβ, rfl⟩ := hρ
  refine ⟨κ, inferInstance, fun k => A * α k * Aᴴ, fun k => B * β k * Bᴴ,
    fun k => (hα k).mul_mul_conjTranspose_same A,
    fun k => (hβ k).mul_mul_conjTranspose_same B, ?_⟩
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

/-- **One round of local operations and classical communication.** Alice measures with the
operators `A i` and tells Bob the outcome `i`. Bob then applies the operators `B i j`, which
may depend on what he was told. An unentangled state stays unentangled. -/
theorem Separable.locc_round {ι J : Type*} [Fintype ι] [Fintype J]
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : Separable ρ)
    (A : ι → Matrix m m ℂ) (B : ι → J → Matrix n n ℂ) :
    Separable (∑ i, ∑ j, (A i ⊗ₖ B i j) * ρ * (A i ⊗ₖ B i j)ᴴ) :=
  Separable.sum _ _ fun i _ => Separable.sum _ _ fun j _ => hρ.local (A i) (B i j)

/-- **The mirror round.** Bob measures with the operators `B j` and tells Alice the outcome
`j`. Alice then applies the operators `A j i`. An unentangled state stays unentangled. -/
theorem Separable.locc_round' {ι J : Type*} [Fintype ι] [Fintype J]
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : Separable ρ)
    (A : J → ι → Matrix m m ℂ) (B : J → Matrix n n ℂ) :
    Separable (∑ j, ∑ i, (A j i ⊗ₖ B j) * ρ * (A j i ⊗ₖ B j)ᴴ) :=
  Separable.sum _ _ fun j _ => Separable.sum _ _ fun i _ => hρ.local (A j i) (B j)

/-- An unentangled state is a positive matrix. -/
theorem Separable.posSemidef {ρ : Matrix (m × n) (m × n) ℂ} (hρ : Separable ρ) :
    ρ.PosSemidef := by
  obtain ⟨κ, _, α, β, hα, hβ, rfl⟩ := hρ
  exact Matrix.posSemidef_sum _ fun k _ => (hα k).kronecker (hβ k)

end Operations

/-! ## Facts about one system -/

section OneSystem

variable {l : Type*} [Fintype l] [DecidableEq l]

/-- A family of operators that resolves the identity keeps the trace. -/
theorem trace_round {ι J : Type*} [Fintype ι] [Fintype J] (K : ι → J → Matrix l l ℂ)
    (ρ : Matrix l l ℂ) (h : ∑ i, ∑ j, (K i j)ᴴ * K i j = 1) :
    (∑ i, ∑ j, K i j * ρ * (K i j)ᴴ).trace = ρ.trace := by
  calc (∑ i, ∑ j, K i j * ρ * (K i j)ᴴ).trace
      = ∑ i, ∑ j, ((K i j)ᴴ * K i j * ρ).trace := by
        rw [Matrix.trace_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.trace_sum]
        exact Finset.sum_congr rfl fun j _ => Matrix.trace_mul_cycle _ _ _
    _ = ((∑ i, ∑ j, (K i j)ᴴ * K i j) * ρ).trace := by
        rw [Matrix.sum_mul, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.sum_mul, Matrix.trace_sum]
    _ = ρ.trace := by rw [h, Matrix.one_mul]

/-- The same with one index, branch by branch. The traces of the branches add up to the
trace of the state. -/
theorem trace_kraus {ι : Type*} [Fintype ι] (K : ι → Matrix l l ℂ) (ρ : Matrix l l ℂ)
    (h : ∑ i, (K i)ᴴ * K i = 1) : ∑ i, (K i * ρ * (K i)ᴴ).trace = ρ.trace := by
  calc ∑ i, (K i * ρ * (K i)ᴴ).trace
      = ∑ i, ((K i)ᴴ * K i * ρ).trace :=
        Finset.sum_congr rfl fun i _ => Matrix.trace_mul_cycle _ _ _
    _ = ((∑ i, (K i)ᴴ * K i) * ρ).trace := by rw [Matrix.sum_mul, Matrix.trace_sum]
    _ = ρ.trace := by rw [h, Matrix.one_mul]

/-- A yes-or-no question has an average between minus and plus the total weight. Here `A` is
an observable with readings `+1` and `-1` (it is Hermitian and squares to one) and `α` is a
positive matrix that need not have trace 1. -/
theorem expectation_le_trace (α A : Matrix l l ℂ) (hα : α.PosSemidef) (hA : A.IsHermitian)
    (hA2 : A * A = 1) : |((α * A).trace).re| ≤ (α.trace).re ∧ ((α * A).trace).im = 0 := by
  have hminus : (1 - A)ᴴ * (1 - A) = (1 - A) + (1 - A) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hA.eq]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hA2]
    abel
  have hplus : (1 + A)ᴴ * (1 + A) = (1 + A) + (1 + A) := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hA.eq]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hA2]
    abel
  obtain ⟨h1, h2⟩ := Capacity.trace_mul_posSemidef_nonneg α _ hα
    (Matrix.posSemidef_conjTranspose_mul_self (1 - A))
  obtain ⟨h3, _⟩ := Capacity.trace_mul_posSemidef_nonneg α _ hα
    (Matrix.posSemidef_conjTranspose_mul_self (1 + A))
  have tminus : (α * ((1 - A) + (1 - A))).trace
      = (α.trace - (α * A).trace) + (α.trace - (α * A).trace) := by
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]
  have tplus : (α * ((1 + A) + (1 + A))).trace
      = (α.trace + (α * A).trace) + (α.trace + (α * A).trace) := by
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_add, Matrix.mul_one, Matrix.trace_add]
  have him : (α.trace).im = 0 := (Complex.nonneg_iff.mp hα.trace_nonneg).2.symm
  rw [hminus, tminus, Complex.add_re, Complex.sub_re] at h1
  rw [hminus, tminus, Complex.add_im, Complex.sub_im, him] at h2
  rw [hplus, tplus, Complex.add_re, Complex.add_re] at h3
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩

end OneSystem

/-- The CHSH bound for four numbers, with a scale. If `a` and `a'` have size at most `s`, and
`b` and `b'` have size at most `t`, the CHSH combination has size at most `2 s t`. -/
theorem chsh_real_scaled (a a' b b' s t : ℝ) (ha : |a| ≤ s) (ha' : |a'| ≤ s) (hb : |b| ≤ t)
    (hb' : |b'| ≤ t) : |a * b + a * b' + a' * b - a' * b'| ≤ 2 * s * t := by
  have hs : 0 ≤ s := (abs_nonneg a).trans ha
  have h1 : |a * (b + b')| ≤ s * |b + b'| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  have h2 : |a' * (b - b')| ≤ s * |b - b'| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ha' (abs_nonneg _)
  have h3 : |b + b'| + |b - b'| ≤ 2 * t := by
    rw [abs_le] at hb hb'
    rcases abs_cases (b + b') with ⟨h, _⟩ | ⟨h, _⟩ <;>
      rcases abs_cases (b - b') with ⟨h', _⟩ | ⟨h', _⟩ <;> linarith
  have e : a * b + a * b' + a' * b - a' * b' = a * (b + b') + a' * (b - b') := by ring
  rw [e]
  calc |a * (b + b') + a' * (b - b')| ≤ |a * (b + b')| + |a' * (b - b')| := abs_add_le _ _
    _ ≤ s * |b + b'| + s * |b - b'| := add_le_add h1 h2
    _ = s * (|b + b'| + |b - b'|) := by ring
    _ ≤ s * (2 * t) := mul_le_mul_of_nonneg_left h3 hs
    _ = 2 * s * t := by ring

/-! ## Rounds keep the trace, and unentangled states obey the CHSH bound -/

section Rounds

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The operators of a round in which Alice speaks first resolve the identity. -/
theorem kraus_sum_eq_one {ι J : Type*} [Fintype ι] [Fintype J]
    (A : ι → Matrix m m ℂ) (B : ι → J → Matrix n n ℂ)
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∀ i, ∑ j, (B i j)ᴴ * B i j = 1) :
    ∑ i, ∑ j, (A i ⊗ₖ B i j)ᴴ * (A i ⊗ₖ B i j) = 1 := by
  calc ∑ i, ∑ j, (A i ⊗ₖ B i j)ᴴ * (A i ⊗ₖ B i j)
      = ∑ i, ∑ j, ((A i)ᴴ * A i) ⊗ₖ ((B i j)ᴴ * B i j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    _ = ∑ i, ((A i)ᴴ * A i) ⊗ₖ (1 : Matrix n n ℂ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← kronecker_sum, hB i]
    _ = 1 := by
        rw [← sum_kronecker, hA, Matrix.one_kronecker_one]

/-- The operators of a round in which Bob speaks first resolve the identity. -/
theorem kraus_sum_eq_one' {ι J : Type*} [Fintype ι] [Fintype J]
    (A : J → ι → Matrix m m ℂ) (B : J → Matrix n n ℂ)
    (hB : ∑ j, (B j)ᴴ * B j = 1) (hA : ∀ j, ∑ i, (A j i)ᴴ * A j i = 1) :
    ∑ j, ∑ i, (A j i ⊗ₖ B j)ᴴ * (A j i ⊗ₖ B j) = 1 := by
  calc ∑ j, ∑ i, (A j i ⊗ₖ B j)ᴴ * (A j i ⊗ₖ B j)
      = ∑ j, ∑ i, ((A j i)ᴴ * A j i) ⊗ₖ ((B j)ᴴ * B j) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    _ = ∑ j, (1 : Matrix m m ℂ) ⊗ₖ ((B j)ᴴ * B j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← sum_kronecker, hA j]
    _ = 1 := by
        rw [← kronecker_sum, hB, Matrix.one_kronecker_one]

/-- Alice's operators alone resolve the identity of the pair. -/
theorem kraus_alice_sum {ι : Type*} [Fintype ι] (A : ι → Matrix m m ℂ)
    (hA : ∑ i, (A i)ᴴ * A i = 1) :
    ∑ i, (A i ⊗ₖ (1 : Matrix n n ℂ))ᴴ * (A i ⊗ₖ (1 : Matrix n n ℂ)) = 1 := by
  calc ∑ i, (A i ⊗ₖ (1 : Matrix n n ℂ))ᴴ * (A i ⊗ₖ (1 : Matrix n n ℂ))
      = ∑ i, ((A i)ᴴ * A i) ⊗ₖ (1 : Matrix n n ℂ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
          Matrix.conjTranspose_one, Matrix.one_mul]
    _ = 1 := by
        rw [← sum_kronecker, hA, Matrix.one_kronecker_one]

/-- Bob's operators alone resolve the identity of the pair. -/
theorem kraus_bob_sum {J : Type*} [Fintype J] (B : J → Matrix n n ℂ)
    (hB : ∑ j, (B j)ᴴ * B j = 1) :
    ∑ j, ((1 : Matrix m m ℂ) ⊗ₖ B j)ᴴ * ((1 : Matrix m m ℂ) ⊗ₖ B j) = 1 := by
  calc ∑ j, ((1 : Matrix m m ℂ) ⊗ₖ B j)ᴴ * ((1 : Matrix m m ℂ) ⊗ₖ B j)
      = ∑ j, (1 : Matrix m m ℂ) ⊗ₖ ((B j)ᴴ * B j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
          Matrix.conjTranspose_one, Matrix.one_mul]
    _ = 1 := by
        rw [← kronecker_sum, hB, Matrix.one_kronecker_one]

/-- **A round keeps the trace.** If Alice's operators and each of Bob's sets of operators
resolve the identity, the state after the round has the trace it had before. -/
theorem locc_round_trace {ι J : Type*} [Fintype ι] [Fintype J]
    (ρ : Matrix (m × n) (m × n) ℂ) (A : ι → Matrix m m ℂ) (B : ι → J → Matrix n n ℂ)
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∀ i, ∑ j, (B i j)ᴴ * B i j = 1) :
    (∑ i, ∑ j, (A i ⊗ₖ B i j) * ρ * (A i ⊗ₖ B i j)ᴴ).trace = ρ.trace :=
  trace_round (fun i j => A i ⊗ₖ B i j) ρ (kraus_sum_eq_one A B hA hB)

/-- The mirror round keeps the trace too. -/
theorem locc_round_trace' {ι J : Type*} [Fintype ι] [Fintype J]
    (ρ : Matrix (m × n) (m × n) ℂ) (A : J → ι → Matrix m m ℂ) (B : J → Matrix n n ℂ)
    (hB : ∑ j, (B j)ᴴ * B j = 1) (hA : ∀ j, ∑ i, (A j i)ᴴ * A j i = 1) :
    (∑ j, ∑ i, (A j i ⊗ₖ B j) * ρ * (A j i ⊗ₖ B j)ᴴ).trace = ρ.trace :=
  trace_round (fun j i => A j i ⊗ₖ B j) ρ (kraus_sum_eq_one' A B hB hA)

/-- The CHSH combination for one product of positive matrices, with the scale kept. -/
theorem chsh_product_le (α : Matrix m m ℂ) (β : Matrix n n ℂ) (hα : α.PosSemidef)
    (hβ : β.PosSemidef) (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ)
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian) (hB₀ : B₀.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hA₀sq : A₀ * A₀ = 1) (hA₁sq : A₁ * A₁ = 1) (hB₀sq : B₀ * B₀ = 1) (hB₁sq : B₁ * B₁ = 1) :
    |(((α ⊗ₖ β) * (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace).re|
      ≤ 2 * (α.trace).re * (β.trace).re := by
  obtain ⟨ha₀, ia₀⟩ := expectation_le_trace α A₀ hα hA₀ hA₀sq
  obtain ⟨ha₁, ia₁⟩ := expectation_le_trace α A₁ hα hA₁ hA₁sq
  obtain ⟨hb₀, ib₀⟩ := expectation_le_trace β B₀ hβ hB₀ hB₀sq
  obtain ⟨hb₁, ib₁⟩ := expectation_le_trace β B₁ hβ hB₁ hB₁sq
  have key : ((α ⊗ₖ β) * (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace
      = (α * A₀).trace * (β * B₀).trace + (α * A₀).trace * (β * B₁).trace
        + (α * A₁).trace * (β * B₀).trace - (α * A₁).trace * (β * B₁).trace := by
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_add, Capacity.trace_kronecker_mul, Capacity.trace_kronecker_mul,
      Capacity.trace_kronecker_mul, Capacity.trace_kronecker_mul]
  have hre : ((α * A₀).trace * (β * B₀).trace + (α * A₀).trace * (β * B₁).trace
        + (α * A₁).trace * (β * B₀).trace - (α * A₁).trace * (β * B₁).trace).re
      = ((α * A₀).trace).re * ((β * B₀).trace).re + ((α * A₀).trace).re * ((β * B₁).trace).re
        + ((α * A₁).trace).re * ((β * B₀).trace).re
        - ((α * A₁).trace).re * ((β * B₁).trace).re := by
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, ia₀, ia₁, ib₀, ib₁, mul_zero,
      sub_zero]
  rw [key, hre]
  exact chsh_real_scaled _ _ _ _ _ _ ha₀ ha₁ hb₀ hb₁

/-- In an unentangled state the CHSH combination has size at most twice the trace. Alice and
Bob each pick one of two yes-or-no measurements with readings `+1` and `-1`. -/
theorem Separable.chsh_le {ρ : Matrix (m × n) (m × n) ℂ} (hρ : Separable ρ)
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ)
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian) (hB₀ : B₀.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hA₀sq : A₀ * A₀ = 1) (hA₁sq : A₁ * A₁ = 1) (hB₀sq : B₀ * B₀ = 1) (hB₁sq : B₁ * B₁ = 1) :
    |((ρ * (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace).re| ≤ 2 * (ρ.trace).re := by
  obtain ⟨κ, _, α, β, hα, hβ, rfl⟩ := hρ
  have hsum : (((∑ k, α k ⊗ₖ β k) * (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace).re
      = ∑ k, (((α k ⊗ₖ β k) * (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace).re := by
    rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  have htr : ((∑ k, α k ⊗ₖ β k).trace).re = ∑ k, ((α k).trace).re * ((β k).trace).re := by
    rw [Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have him : ((α k).trace).im = 0 := (Complex.nonneg_iff.mp (hα k).trace_nonneg).2.symm
    rw [Matrix.trace_kronecker, Complex.mul_re, him, zero_mul, sub_zero]
  rw [hsum, htr]
  calc |∑ k, (((α k ⊗ₖ β k) * (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace).re|
      ≤ ∑ k, |(((α k ⊗ₖ β k) * (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace).re| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, 2 * ((α k).trace).re * ((β k).trace).re :=
        Finset.sum_le_sum fun k _ => chsh_product_le (α k) (β k) (hα k) (hβ k) A₀ A₁ B₀ B₁
          hA₀ hA₁ hB₀ hB₁ hA₀sq hA₁sq hB₀sq hB₁sq
    _ = 2 * ∑ k, ((α k).trace).re * ((β k).trace).re := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _

/-- **An unentangled state never beats 2 in the CHSH game.** The state has trace 1. Alice and
Bob each pick one of two yes-or-no measurements with readings `+1` and `-1`. The CHSH
combination of the four average products has size at most 2. -/
theorem Separable.chsh {ρ : Matrix (m × n) (m × n) ℂ} (hρ : Separable ρ) (htr : ρ.trace = 1)
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ)
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian) (hB₀ : B₀.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hA₀sq : A₀ * A₀ = 1) (hA₁sq : A₁ * A₁ = 1) (hB₀sq : B₀ * B₀ = 1) (hB₁sq : B₁ * B₁ = 1) :
    |((ρ * (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace).re| ≤ 2 := by
  have h := hρ.chsh_le A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁ hA₀sq hA₁sq hB₀sq hB₁sq
  rw [htr, Complex.one_re, mul_one] at h
  exact h

/-- **One round of local operations and classical communication cannot beat 2.** Start from
an unentangled state of trace 1. Let Alice measure, tell Bob the outcome, and let Bob act on
what he heard. The state that results still obeys the CHSH bound. -/
theorem locc_cannot_beat_chsh {ι J : Type*} [Fintype ι] [Fintype J]
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : Separable ρ) (htr : ρ.trace = 1)
    (A : ι → Matrix m m ℂ) (B : ι → J → Matrix n n ℂ)
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∀ i, ∑ j, (B i j)ᴴ * B i j = 1)
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ)
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian) (hB₀ : B₀.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hA₀sq : A₀ * A₀ = 1) (hA₁sq : A₁ * A₁ = 1) (hB₀sq : B₀ * B₀ = 1) (hB₁sq : B₁ * B₁ = 1) :
    |(((∑ i, ∑ j, (A i ⊗ₖ B i j) * ρ * (A i ⊗ₖ B i j)ᴴ) *
        (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace).re| ≤ 2 :=
  (hρ.locc_round A B).chsh ((locc_round_trace ρ A B hA hB).trans htr) A₀ A₁ B₀ B₁
    hA₀ hA₁ hB₀ hB₁ hA₀sq hA₁sq hB₀sq hB₁sq

/-! ## Whole procedures -/

/-- `Reachable ρ σ` says that the state `σ` can be made from the state `ρ` by local operations
and classical communication. A procedure is a tree. At each step one party measures the
system in hand and announces the outcome. What happens next may depend on everything
announced so far. A branch is not rescaled, so its trace is its chance. The state at the end
is the sum over all branches. -/
inductive Reachable : Matrix (m × n) (m × n) ℂ → Matrix (m × n) (m × n) ℂ → Prop
  /-- Doing nothing. -/
  | refl (ρ : Matrix (m × n) (m × n) ℂ) : Reachable ρ ρ
  /-- Alice measures with the operators `A i` and announces the outcome `i`. The rest of the
  procedure may depend on `i`. -/
  | alice {ρ : Matrix (m × n) (m × n) ℂ} {ι : Type} [Fintype ι] (A : ι → Matrix m m ℂ)
      (hA : ∑ i, (A i)ᴴ * A i = 1) (σ : ι → Matrix (m × n) (m × n) ℂ)
      (h : ∀ i, Reachable
        ((A i ⊗ₖ (1 : Matrix n n ℂ)) * ρ * (A i ⊗ₖ (1 : Matrix n n ℂ))ᴴ) (σ i)) :
      Reachable ρ (∑ i, σ i)
  /-- Bob measures with the operators `B j` and announces the outcome `j`. The rest of the
  procedure may depend on `j`. -/
  | bob {ρ : Matrix (m × n) (m × n) ℂ} {J : Type} [Fintype J] (B : J → Matrix n n ℂ)
      (hB : ∑ j, (B j)ᴴ * B j = 1) (σ : J → Matrix (m × n) (m × n) ℂ)
      (h : ∀ j, Reachable
        (((1 : Matrix m m ℂ) ⊗ₖ B j) * ρ * ((1 : Matrix m m ℂ) ⊗ₖ B j)ᴴ) (σ j)) :
      Reachable ρ (∑ j, σ j)

/-- One round, in which Alice measures and Bob then acts on what he heard, is such a
procedure. -/
theorem Reachable.round {ι J : Type} [Fintype ι] [Fintype J] (ρ : Matrix (m × n) (m × n) ℂ)
    (A : ι → Matrix m m ℂ) (B : ι → J → Matrix n n ℂ)
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∀ i, ∑ j, (B i j)ᴴ * B i j = 1) :
    Reachable ρ (∑ i, ∑ j, (A i ⊗ₖ B i j) * ρ * (A i ⊗ₖ B i j)ᴴ) := by
  refine Reachable.alice A hA _ fun i => Reachable.bob (B i) (hB i) _ fun j => ?_
  have k : A i ⊗ₖ B i j = ((1 : Matrix m m ℂ) ⊗ₖ B i j) * (A i ⊗ₖ (1 : Matrix n n ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [k, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  exact Reachable.refl _

/-- A procedure keeps the trace, however many steps it has. -/
theorem Reachable.trace_eq {ρ σ : Matrix (m × n) (m × n) ℂ} (h : Reachable ρ σ) :
    σ.trace = ρ.trace := by
  induction h with
  | refl _ => rfl
  | alice A hA _ _ ih =>
      rw [Matrix.trace_sum]
      simp only [ih]
      exact trace_kraus (fun i => A i ⊗ₖ (1 : Matrix n n ℂ)) _ (kraus_alice_sum A hA)
  | bob B hB _ _ ih =>
      rw [Matrix.trace_sum]
      simp only [ih]
      exact trace_kraus (fun j => (1 : Matrix m m ℂ) ⊗ₖ B j) _ (kraus_bob_sum B hB)

/-- **Classical signals cannot create entanglement.** Start from an unentangled state. After
any procedure of local operations and classical communication, the state is still
unentangled. -/
theorem Reachable.separable {ρ σ : Matrix (m × n) (m × n) ℂ} (h : Reachable ρ σ) :
    Separable ρ → Separable σ := by
  induction h with
  | refl _ => exact id
  | alice A _ _ _ ih =>
      exact fun hρ => Separable.sum _ _ fun i _ => ih i (hρ.local (A i) 1)
  | bob B _ _ _ ih =>
      exact fun hρ => Separable.sum _ _ fun j _ => ih j (hρ.local 1 (B j))

/-- **No such procedure beats 2.** Start from an unentangled state of trace 1. After any
procedure of local operations and classical communication, the state still obeys the CHSH
bound. So a pair that is seen to beat 2 was linked by something that is not classical. -/
theorem Reachable.chsh {ρ σ : Matrix (m × n) (m × n) ℂ} (h : Reachable ρ σ)
    (hρ : Separable ρ) (htr : ρ.trace = 1)
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ)
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian) (hB₀ : B₀.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hA₀sq : A₀ * A₀ = 1) (hA₁sq : A₁ * A₁ = 1) (hB₀sq : B₀ * B₀ = 1) (hB₁sq : B₁ * B₁ = 1) :
    |((σ * (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace).re| ≤ 2 :=
  (h.separable hρ).chsh (h.trace_eq.trans htr) A₀ A₁ B₀ B₁
    hA₀ hA₁ hB₀ hB₁ hA₀sq hA₁sq hB₀sq hB₁sq

end Rounds

/-! ## The singlet is entangled -/

section Singlet

/-- Spin of one qubit along a direction in the z-x plane. The direction has component `c`
along z and component `s` along x. So `tilt 1 0` is spin along z, and `tilt 0 1` is spin
along x. -/
def tilt (c s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![(c : ℂ), (s : ℂ); (s : ℂ), -(c : ℂ)]

theorem tilt_apply_00 (c s : ℝ) : tilt c s 0 0 = c := rfl

theorem tilt_apply_01 (c s : ℝ) : tilt c s 0 1 = s := rfl

theorem tilt_apply_10 (c s : ℝ) : tilt c s 1 0 = s := rfl

theorem tilt_apply_11 (c s : ℝ) : tilt c s 1 1 = -c := rfl

/-- A tilted spin is Hermitian. -/
theorem tilt_conjTranspose (c s : ℝ) : (tilt c s)ᴴ = tilt c s := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tilt]

/-- A tilted spin squares to one when its direction has length 1. Its readings are then `+1`
and `-1`. -/
theorem tilt_sq {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) : tilt c s * tilt c s = 1 := by
  have hC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast h
  have h1 : (c : ℂ) * c + s * s = 1 := by linear_combination hC
  have h2 : (s : ℂ) * s + -c * -c = 1 := by linear_combination hC
  have h3 : (c : ℂ) * s + s * -c = 0 := by ring
  have h4 : (s : ℂ) * c + -c * s = 0 := by ring
  rw [tilt, Matrix.mul_fin_two, Matrix.one_fin_two, h1, h2, h3, h4]

/-- The singlet vector `01 - 10` of two qubits, not normalized. -/
def singletVec : Fin 2 × Fin 2 → ℂ := fun p =>
  if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0

/-- The singlet state of two qubits as a density matrix: half the projector on `01 - 10`. -/
noncomputable def singlet : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • Matrix.vecMulVec singletVec (star singletVec)

theorem singletVec_00 : singletVec (0, 0) = 0 := by simp [singletVec]

theorem singletVec_01 : singletVec (0, 1) = 1 := by simp [singletVec]

theorem singletVec_10 : singletVec (1, 0) = -1 := by simp [singletVec]

theorem singletVec_11 : singletVec (1, 1) = 0 := by simp [singletVec]

/-- The entries of the singlet state. -/
theorem singlet_apply (p q : Fin 2 × Fin 2) :
    singlet p q = singletVec p * star (singletVec q) / 2 := by
  simp [singlet, Matrix.vecMulVec_apply]
  ring

/-- The singlet is a positive matrix. -/
theorem singlet_posSemidef : singlet.PosSemidef := by
  unfold singlet
  exact (Matrix.posSemidef_vecMulVec_self_star singletVec).smul
    (Complex.zero_le_real.mpr (by norm_num))

/-- The singlet has trace 1. With `singlet_posSemidef` this says it is a state. -/
theorem singlet_trace : singlet.trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    singlet_apply, singletVec_00, singletVec_01, singletVec_10, singletVec_11]
  norm_num

/-- The average of a product of two measurements in the singlet state, written out in the
entries of the two matrices. -/
theorem singlet_corr (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (singlet * (A ⊗ₖ B)).trace
      = (A 0 0 * B 1 1 - A 0 1 * B 1 0 - A 1 0 * B 0 1 + A 1 1 * B 0 0) / 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, singlet_apply, singletVec_00, singletVec_01, singletVec_10,
    singletVec_11, Matrix.kronecker_apply]
  simp only [star_zero, star_one, star_neg]
  ring

/-- In the singlet the average product of two spins is minus the dot product of their
directions. -/
theorem singlet_corr_tilt (c s c' s' : ℝ) :
    (singlet * (tilt c s ⊗ₖ tilt c' s')).trace = ((-(c * c' + s * s') : ℝ) : ℂ) := by
  simp only [singlet_corr, tilt_apply_00, tilt_apply_01, tilt_apply_10, tilt_apply_11]
  push_cast
  ring

/-- The CHSH combination for the singlet. Alice measures spin along z or along x. Bob
measures along the direction `(c, s)` or along its mirror image `(c, -s)`. -/
theorem singlet_chsh (c s : ℝ) :
    (singlet * (tilt 1 0 ⊗ₖ tilt c s + tilt 1 0 ⊗ₖ tilt c (-s) + tilt 0 1 ⊗ₖ tilt c s
      - tilt 0 1 ⊗ₖ tilt c (-s))).trace = ((-(2 * (c + s)) : ℝ) : ℂ) := by
  rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_add, singlet_corr_tilt, singlet_corr_tilt, singlet_corr_tilt,
    singlet_corr_tilt]
  push_cast
  ring

/-- **The singlet scores `2√2`.** Bob's two directions are the diagonals between z and x. The
CHSH combination comes to `-2√2`, and its size is more than 2. -/
theorem singlet_chsh_sqrt_two :
    (singlet * (tilt 1 0 ⊗ₖ tilt (√2 / 2) (√2 / 2) + tilt 1 0 ⊗ₖ tilt (√2 / 2) (-(√2 / 2))
      + tilt 0 1 ⊗ₖ tilt (√2 / 2) (√2 / 2)
      - tilt 0 1 ⊗ₖ tilt (√2 / 2) (-(√2 / 2)))).trace = ((-(2 * √2) : ℝ) : ℂ) := by
  rw [singlet_chsh]
  push_cast
  ring

/-- **The singlet is entangled.** It is not a sum of products of positive matrices, because
it beats the bound that every such sum obeys. -/
theorem singlet_not_separable : ¬ Separable singlet := by
  intro h
  have hcs : (√2 / 2 : ℝ) ^ 2 + (√2 / 2) ^ 2 = 1 := by
    linear_combination (1 / 2 : ℝ) * Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hcs' : (√2 / 2 : ℝ) ^ 2 + (-(√2 / 2)) ^ 2 = 1 := by
    rw [neg_sq]
    exact hcs
  have hb := h.chsh singlet_trace (tilt 1 0) (tilt 0 1) (tilt (√2 / 2) (√2 / 2))
    (tilt (√2 / 2) (-(√2 / 2))) (tilt_conjTranspose _ _) (tilt_conjTranspose _ _)
    (tilt_conjTranspose _ _) (tilt_conjTranspose _ _) (tilt_sq (by norm_num))
    (tilt_sq (by norm_num)) (tilt_sq hcs) (tilt_sq hcs')
  rw [singlet_chsh_sqrt_two, Complex.ofReal_re] at hb
  have h1 : (1 : ℝ) < √2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h2 := (abs_le.mp hb).1
  linarith

/-- **Classical signals cannot make a singlet.** No procedure of local operations and
classical communication turns an unentangled state of two qubits into the singlet. -/
theorem singlet_not_reachable {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ : Separable ρ) : ¬ Reachable ρ singlet :=
  fun h => singlet_not_separable (h.separable hρ)

end Singlet

/-! ## Tsirelson's bound for every state -/

section Tsirelson

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Alice's two yes-or-no measurements and Bob's two, lifted to the pair, form a CHSH tuple in
the sense of Mathlib: each squares to one and is self-adjoint, and Alice's commute with Bob's. -/
theorem isCHSHTuple_kronecker (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ)
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian) (hB₀ : B₀.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hA₀sq : A₀ * A₀ = 1) (hA₁sq : A₁ * A₁ = 1) (hB₀sq : B₀ * B₀ = 1) (hB₁sq : B₁ * B₁ = 1) :
    IsCHSHTuple (A₀ ⊗ₖ (1 : Matrix n n ℂ)) (A₁ ⊗ₖ (1 : Matrix n n ℂ))
      ((1 : Matrix m m ℂ) ⊗ₖ B₀) ((1 : Matrix m m ℂ) ⊗ₖ B₁) := by
  have sq : ∀ (X : Matrix m m ℂ) (Y : Matrix n n ℂ), X * X = 1 → Y * Y = 1 →
      (X ⊗ₖ Y) ^ 2 = 1 := by
    intro X Y hX hY
    rw [pow_two, ← Matrix.mul_kronecker_mul, hX, hY, Matrix.one_kronecker_one]
  have sa : ∀ (X : Matrix m m ℂ) (Y : Matrix n n ℂ), X.IsHermitian → Y.IsHermitian →
      star (X ⊗ₖ Y) = X ⊗ₖ Y := by
    intro X Y hX hY
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, hX.eq, hY.eq]
  have cm : ∀ (X : Matrix m m ℂ) (Y : Matrix n n ℂ),
      (X ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix m m ℂ) ⊗ₖ Y)
        = ((1 : Matrix m m ℂ) ⊗ₖ Y) * (X ⊗ₖ (1 : Matrix n n ℂ)) := by
    intro X Y
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_one, Matrix.one_mul]
  exact
    { A₀_inv := sq _ _ hA₀sq (Matrix.mul_one 1)
      A₁_inv := sq _ _ hA₁sq (Matrix.mul_one 1)
      B₀_inv := sq _ _ (Matrix.mul_one 1) hB₀sq
      B₁_inv := sq _ _ (Matrix.mul_one 1) hB₁sq
      A₀_sa := sa _ _ hA₀ Matrix.isHermitian_one
      A₁_sa := sa _ _ hA₁ Matrix.isHermitian_one
      B₀_sa := sa _ _ Matrix.isHermitian_one hB₀
      B₁_sa := sa _ _ Matrix.isHermitian_one hB₁
      A₀B₀_commutes := cm _ _
      A₀B₁_commutes := cm _ _
      A₁B₀_commutes := cm _ _
      A₁B₁_commutes := cm _ _ }

/-- A measurement of Alice's times one of Bob's, each lifted to the pair, is their product. -/
theorem lift_mul_lift (X : Matrix m m ℂ) (Y : Matrix n n ℂ) :
    (X ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix m m ℂ) ⊗ₖ Y) = X ⊗ₖ Y := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- **Tsirelson's bound for every state.** Let `ρ` be a state of the pair: a positive matrix of
trace 1. Alice and Bob each pick one of two yes-or-no measurements with readings `+1` and `-1`.
Then the average of the CHSH combination in `ρ` is a real number of size at most `2√2`. The
proof specializes the second-moment inequality for general contractions. -/
theorem tsirelson_state {ρ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ)
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian) (hB₀ : B₀.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hA₀sq : A₀ * A₀ = 1) (hA₁sq : A₁ * A₁ = 1) (hB₀sq : B₀ * B₀ = 1) (hB₁sq : B₁ * B₁ = 1) :
    |((ρ * (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace).re| ≤ 2 * √2 ∧
      ((ρ * (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace).im = 0 := by
  exact CHSHMoments.tensor_bound hρ htr A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁
    (by rw [hA₀sq,sub_self]; exact PosSemidef.zero)
    (by rw [hA₁sq,sub_self]; exact PosSemidef.zero)
    (by rw [hB₀sq,sub_self]; exact PosSemidef.zero)
    (by rw [hB₁sq,sub_self]; exact PosSemidef.zero)

end Tsirelson

/-! ## Procedures that add and discard local systems -/

section Ancilla

/-- **Local maps that change the size of a system keep a state unentangled.** Alice applies
`A`, which may take her system to a system of another size, and Bob applies `B`. -/
theorem Separable.map {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : Separable ρ) (A : Matrix m' m ℂ) (B : Matrix n' n ℂ) :
    Separable ((A ⊗ₖ B) * ρ * (A ⊗ₖ B)ᴴ) := by
  obtain ⟨κ, _, α, β, hα, hβ, rfl⟩ := hρ
  refine ⟨κ, inferInstance, fun k => A * α k * Aᴴ, fun k => B * β k * Bᴴ,
    fun k => (hα k).mul_mul_conjTranspose_same A,
    fun k => (hβ k).mul_mul_conjTranspose_same B, ?_⟩
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

variable {m n e : Type*}

/-- Alice adds a system of her own, with levels `e`, in the state `τ`. Her levels become the
pairs `(a, c)`. The new state is `ρ` on the old systems and `τ` on the new one. -/
def ancillaAlice (ρ : Matrix (m × n) (m × n) ℂ) (τ : Matrix e e ℂ) :
    Matrix ((m × e) × n) ((m × e) × n) ℂ :=
  Matrix.of fun x y => ρ (x.1.1, x.2) (y.1.1, y.2) * τ x.1.2 y.1.2

/-- Bob adds a system of his own, with levels `e`, in the state `τ`. -/
def ancillaBob (ρ : Matrix (m × n) (m × n) ℂ) (τ : Matrix e e ℂ) :
    Matrix (m × (n × e)) (m × (n × e)) ℂ :=
  Matrix.of fun x y => ρ (x.1, x.2.1) (y.1, y.2.1) * τ x.2.2 y.2.2

/-- Alice throws away the part `e` of her system. This is the partial trace over `e`. -/
def traceOutAlice [Fintype e] (ρ : Matrix ((m × e) × n) ((m × e) × n) ℂ) :
    Matrix (m × n) (m × n) ℂ :=
  ∑ c : e, ρ.submatrix (fun x => ((x.1, c), x.2)) (fun x => ((x.1, c), x.2))

/-- Bob throws away the part `e` of his system. This is the partial trace over `e`. -/
def traceOutBob [Fintype e] (ρ : Matrix (m × (n × e)) (m × (n × e)) ℂ) :
    Matrix (m × n) (m × n) ℂ :=
  ∑ c : e, ρ.submatrix (fun x => (x.1, (x.2, c))) (fun x => (x.1, (x.2, c)))

/-- Adding a local system in a positive state keeps a state unentangled. -/
theorem Separable.ancillaAlice [Fintype m] [Fintype e] {ρ : Matrix (m × n) (m × n) ℂ}
    (hρ : Separable ρ)
    {τ : Matrix e e ℂ} (hτ : τ.PosSemidef) : Separable (Theory.Locc.ancillaAlice ρ τ) := by
  obtain ⟨κ, _, α, β, hα, hβ, rfl⟩ := hρ
  refine ⟨κ, inferInstance, fun k => α k ⊗ₖ τ, β, fun k => (hα k).kronecker hτ, hβ, ?_⟩
  ext ⟨⟨a, c⟩, b⟩ ⟨⟨a', c'⟩, b'⟩
  simp only [Theory.Locc.ancillaAlice, Matrix.of_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Adding a local system on Bob's side keeps a state unentangled. -/
theorem Separable.ancillaBob [Fintype n] [Fintype e] {ρ : Matrix (m × n) (m × n) ℂ}
    (hρ : Separable ρ)
    {τ : Matrix e e ℂ} (hτ : τ.PosSemidef) : Separable (Theory.Locc.ancillaBob ρ τ) := by
  obtain ⟨κ, _, α, β, hα, hβ, rfl⟩ := hρ
  refine ⟨κ, inferInstance, α, fun k => β k ⊗ₖ τ, hα, fun k => (hβ k).kronecker hτ, ?_⟩
  ext ⟨a, ⟨b, c⟩⟩ ⟨a', ⟨b', c'⟩⟩
  simp only [Theory.Locc.ancillaBob, Matrix.of_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Throwing away a part of Alice's system keeps a state unentangled. -/
theorem Separable.traceOutAlice [Fintype e] {ρ : Matrix ((m × e) × n) ((m × e) × n) ℂ}
    (hρ : Separable ρ) : Separable (Theory.Locc.traceOutAlice ρ) := by
  obtain ⟨κ, _, α, β, hα, hβ, rfl⟩ := hρ
  refine Separable.sum _ _ fun c _ => ?_
  have h : (∑ k, α k ⊗ₖ β k).submatrix (fun x : m × n => ((x.1, c), x.2))
        (fun x : m × n => ((x.1, c), x.2))
      = ∑ k, (α k).submatrix (fun a => (a, c)) (fun a => (a, c)) ⊗ₖ β k := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]
  rw [h]
  exact Separable.sum _ _ fun k _ => separable_product ((hα k).submatrix _) (hβ k)

/-- Throwing away a part of Bob's system keeps a state unentangled. -/
theorem Separable.traceOutBob [Fintype e] {ρ : Matrix (m × (n × e)) (m × (n × e)) ℂ}
    (hρ : Separable ρ) : Separable (Theory.Locc.traceOutBob ρ) := by
  obtain ⟨κ, _, α, β, hα, hβ, rfl⟩ := hρ
  refine Separable.sum _ _ fun c _ => ?_
  have h : (∑ k, α k ⊗ₖ β k).submatrix (fun x : m × n => (x.1, (x.2, c)))
        (fun x : m × n => (x.1, (x.2, c)))
      = ∑ k, α k ⊗ₖ (β k).submatrix (fun b => (b, c)) (fun b => (b, c)) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]
  rw [h]
  exact Separable.sum _ _ fun k _ => separable_product (hα k) ((hβ k).submatrix _)

variable [Fintype m] [Fintype n] [Fintype e]

/-- The trace after adding a system is the product of the two traces. -/
theorem ancillaAlice_trace (ρ : Matrix (m × n) (m × n) ℂ) (τ : Matrix e e ℂ) :
    (ancillaAlice ρ τ).trace = ρ.trace * τ.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Theory.Locc.ancillaAlice, Matrix.of_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]

/-- The trace after Bob adds a system is the product of the two traces. -/
theorem ancillaBob_trace (ρ : Matrix (m × n) (m × n) ℂ) (τ : Matrix e e ℂ) :
    (ancillaBob ρ τ).trace = ρ.trace * τ.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Theory.Locc.ancillaBob, Matrix.of_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]

/-- Throwing away a part keeps the trace. -/
theorem traceOutAlice_trace (ρ : Matrix ((m × e) × n) ((m × e) × n) ℂ) :
    (traceOutAlice ρ).trace = ρ.trace := by
  rw [Theory.Locc.traceOutAlice, Matrix.trace_sum]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- Throwing away a part of Bob's system keeps the trace. -/
theorem traceOutBob_trace (ρ : Matrix (m × (n × e)) (m × (n × e)) ℂ) :
    (traceOutBob ρ).trace = ρ.trace := by
  rw [Theory.Locc.traceOutBob, Matrix.trace_sum]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

omit [Fintype m] [Fintype n] in
/-- Adding a system and then throwing it away gives back the state, times the trace of the
added state. So the two steps are what their names say. -/
theorem traceOutAlice_ancillaAlice (ρ : Matrix (m × n) (m × n) ℂ) (τ : Matrix e e ℂ) :
    traceOutAlice (ancillaAlice ρ τ) = τ.trace • ρ := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [Theory.Locc.traceOutAlice, Theory.Locc.ancillaAlice, Matrix.sum_apply,
    Matrix.submatrix_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.trace, Matrix.diag_apply,
    smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

/-- A family of rectangular operators that resolves the identity keeps the trace. -/
theorem trace_kraus_rect {l l' ι : Type*} [Fintype l] [Fintype l'] [Fintype ι]
    (K : ι → Matrix l' l ℂ) (ρ : Matrix l l ℂ) [DecidableEq l]
    (h : ∑ i, (K i)ᴴ * K i = 1) : ∑ i, (K i * ρ * (K i)ᴴ).trace = ρ.trace := by
  calc ∑ i, (K i * ρ * (K i)ᴴ).trace
      = ∑ i, ((K i)ᴴ * K i * ρ).trace :=
        Finset.sum_congr rfl fun i _ => Matrix.trace_mul_cycle _ _ _
    _ = ((∑ i, (K i)ᴴ * K i) * ρ).trace := by rw [Matrix.sum_mul, Matrix.trace_sum]
    _ = ρ.trace := by rw [h, Matrix.one_mul]

end Ancilla

/-- The systems of a lab at one moment: Alice's levels `A`, Bob's levels `B` and the state of
the pair. The sizes of `A` and `B` may change during a procedure. -/
structure LabState where
  /-- Alice's levels. -/
  A : Type
  /-- Bob's levels. -/
  B : Type
  [fintypeA : Fintype A]
  [decEqA : DecidableEq A]
  [fintypeB : Fintype B]
  [decEqB : DecidableEq B]
  /-- The state of the pair. -/
  ρ : Matrix (A × B) (A × B) ℂ

attribute [instance] LabState.fintypeA LabState.decEqA LabState.fintypeB LabState.decEqB

/-- `LabReachable S T` says that the lab `T` can be made from the lab `S` by local operations and
classical communication, with local systems added and thrown away. A procedure is a tree. At a
measurement step one party applies operators `K i` that resolve the identity and may change the
size of that party's system, and announces `i`. What happens next may depend on everything
announced so far. A branch is not rescaled, so its trace is its chance, and the state at the end
is the sum over all branches, which must end with systems of the same sizes. Between
measurements a party may add a system of its own in any state, or throw away a part of its own
system. -/
inductive LabReachable : LabState → LabState → Prop
  /-- Doing nothing. -/
  | refl (S : LabState) : LabReachable S S
  /-- Alice measures with the operators `K i` and announces `i`. -/
  | alice (S : LabState) {A' : Type} [Fintype A'] [DecidableEq A'] {ι : Type} [Fintype ι]
      (K : ι → Matrix A' S.A ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1)
      {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
      (σ : ι → Matrix (C × D) (C × D) ℂ)
      (h : ∀ i, LabReachable
        (LabState.mk A' S.B
          ((K i ⊗ₖ (1 : Matrix S.B S.B ℂ)) * S.ρ * (K i ⊗ₖ (1 : Matrix S.B S.B ℂ))ᴴ))
        (LabState.mk C D (σ i))) :
      LabReachable S (LabState.mk C D (∑ i, σ i))
  /-- Bob measures with the operators `K j` and announces `j`. -/
  | bob (S : LabState) {B' : Type} [Fintype B'] [DecidableEq B'] {J : Type} [Fintype J]
      (K : J → Matrix B' S.B ℂ) (hK : ∑ j, (K j)ᴴ * K j = 1)
      {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
      (σ : J → Matrix (C × D) (C × D) ℂ)
      (h : ∀ j, LabReachable
        (LabState.mk S.A B'
          (((1 : Matrix S.A S.A ℂ) ⊗ₖ K j) * S.ρ * ((1 : Matrix S.A S.A ℂ) ⊗ₖ K j)ᴴ))
        (LabState.mk C D (σ j))) :
      LabReachable S (LabState.mk C D (∑ j, σ j))
  /-- Alice adds a system of her own in the state `τ`. -/
  | addAlice (S : LabState) {E : Type} [Fintype E] [DecidableEq E] (τ : Matrix E E ℂ)
      (hτ : τ.PosSemidef) (hτ1 : τ.trace = 1) (T : LabState)
      (h : LabReachable (LabState.mk (S.A × E) S.B (ancillaAlice S.ρ τ)) T) :
      LabReachable S T
  /-- Bob adds a system of his own in the state `τ`. -/
  | addBob (S : LabState) {E : Type} [Fintype E] [DecidableEq E] (τ : Matrix E E ℂ)
      (hτ : τ.PosSemidef) (hτ1 : τ.trace = 1) (T : LabState)
      (h : LabReachable (LabState.mk S.A (S.B × E) (ancillaBob S.ρ τ)) T) :
      LabReachable S T
  /-- Alice throws away the part `E` of her system. -/
  | discardAlice {A' E B : Type} [Fintype A'] [DecidableEq A'] [Fintype E] [DecidableEq E]
      [Fintype B] [DecidableEq B] (ρ : Matrix ((A' × E) × B) ((A' × E) × B) ℂ) (T : LabState)
      (h : LabReachable (LabState.mk A' B (traceOutAlice ρ)) T) :
      LabReachable (LabState.mk (A' × E) B ρ) T
  /-- Bob throws away the part `E` of his system. -/
  | discardBob {A B' E : Type} [Fintype A] [DecidableEq A] [Fintype B'] [DecidableEq B']
      [Fintype E] [DecidableEq E] (ρ : Matrix (A × (B' × E)) (A × (B' × E)) ℂ) (T : LabState)
      (h : LabReachable (LabState.mk A B' (traceOutBob ρ)) T) :
      LabReachable (LabState.mk A (B' × E) ρ) T

/-- Operators on Alice's side that resolve the identity, lifted to the pair, resolve the
identity of the pair. The operators may change the size of her system. -/
theorem kraus_alice_rect {m m' n ι : Type*} [Fintype m] [DecidableEq m] [Fintype m']
    [Fintype n] [DecidableEq n] [Fintype ι] (K : ι → Matrix m' m ℂ)
    (hK : ∑ i, (K i)ᴴ * K i = 1) :
    ∑ i, (K i ⊗ₖ (1 : Matrix n n ℂ))ᴴ * (K i ⊗ₖ (1 : Matrix n n ℂ)) = 1 := by
  calc ∑ i, (K i ⊗ₖ (1 : Matrix n n ℂ))ᴴ * (K i ⊗ₖ (1 : Matrix n n ℂ))
      = ∑ i, ((K i)ᴴ * K i) ⊗ₖ (1 : Matrix n n ℂ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
          Matrix.conjTranspose_one, Matrix.one_mul]
    _ = 1 := by
        rw [← sum_kronecker, hK, Matrix.one_kronecker_one]

/-- The same on Bob's side. -/
theorem kraus_bob_rect {m n n' ι : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [Fintype n'] [Fintype ι] (K : ι → Matrix n' n ℂ)
    (hK : ∑ i, (K i)ᴴ * K i = 1) :
    ∑ i, ((1 : Matrix m m ℂ) ⊗ₖ K i)ᴴ * ((1 : Matrix m m ℂ) ⊗ₖ K i) = 1 := by
  calc ∑ i, ((1 : Matrix m m ℂ) ⊗ₖ K i)ᴴ * ((1 : Matrix m m ℂ) ⊗ₖ K i)
      = ∑ i, (1 : Matrix m m ℂ) ⊗ₖ ((K i)ᴴ * K i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
          Matrix.conjTranspose_one, Matrix.one_mul]
    _ = 1 := by
        rw [← kronecker_sum, hK, Matrix.one_kronecker_one]

/-- **With added and discarded systems, classical signals still cannot create
entanglement.** -/
theorem LabReachable.separable {S T : LabState} (h : LabReachable S T) :
    Separable S.ρ → Separable T.ρ := by
  induction h with
  | refl _ => exact id
  | alice S K _ σ _ ih =>
      intro hρ
      show Separable (∑ i, σ i)
      exact Separable.sum _ _ fun i _ => ih i (hρ.map (K i) 1)
  | bob S K _ σ _ ih =>
      intro hρ
      show Separable (∑ j, σ j)
      exact Separable.sum _ _ fun j _ => ih j (hρ.map 1 (K j))
  | addAlice S τ hτ _ T _ ih => exact fun hρ => ih (hρ.ancillaAlice hτ)
  | addBob S τ hτ _ T _ ih => exact fun hρ => ih (hρ.ancillaBob hτ)
  | discardAlice ρ T _ ih => exact fun hρ => ih hρ.traceOutAlice
  | discardBob ρ T _ ih => exact fun hρ => ih hρ.traceOutBob

/-- Such a procedure keeps the trace. -/
theorem LabReachable.trace_eq {S T : LabState} (h : LabReachable S T) :
    T.ρ.trace = S.ρ.trace := by
  induction h with
  | refl _ => rfl
  | alice S K hK σ _ ih =>
      show (∑ i, σ i).trace = S.ρ.trace
      rw [Matrix.trace_sum]
      calc ∑ i, (σ i).trace
          = ∑ i, ((K i ⊗ₖ (1 : Matrix S.B S.B ℂ)) * S.ρ
              * (K i ⊗ₖ (1 : Matrix S.B S.B ℂ))ᴴ).trace :=
            Finset.sum_congr rfl fun i _ => ih i
        _ = S.ρ.trace :=
            trace_kraus_rect (fun i => K i ⊗ₖ (1 : Matrix S.B S.B ℂ)) _ (kraus_alice_rect K hK)
  | bob S K hK σ _ ih =>
      show (∑ j, σ j).trace = S.ρ.trace
      rw [Matrix.trace_sum]
      calc ∑ j, (σ j).trace
          = ∑ j, (((1 : Matrix S.A S.A ℂ) ⊗ₖ K j) * S.ρ
              * ((1 : Matrix S.A S.A ℂ) ⊗ₖ K j)ᴴ).trace :=
            Finset.sum_congr rfl fun j _ => ih j
        _ = S.ρ.trace :=
            trace_kraus_rect (fun j => (1 : Matrix S.A S.A ℂ) ⊗ₖ K j) _ (kraus_bob_rect K hK)
  | addAlice S τ _ hτ1 T _ ih =>
      rw [ih]
      show (ancillaAlice S.ρ τ).trace = S.ρ.trace
      rw [ancillaAlice_trace, hτ1, mul_one]
  | addBob S τ _ hτ1 T _ ih =>
      rw [ih]
      show (ancillaBob S.ρ τ).trace = S.ρ.trace
      rw [ancillaBob_trace, hτ1, mul_one]
  | discardAlice ρ T _ ih =>
      rw [ih]
      exact traceOutAlice_trace ρ
  | discardBob ρ T _ ih =>
      rw [ih]
      exact traceOutBob_trace ρ

/-- Every procedure of `Reachable`, which keeps the sizes fixed, is one of these. -/
theorem labReachable_of_reachable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {ρ σ : Matrix (m × n) (m × n) ℂ} (h : Reachable ρ σ) :
    LabReachable (LabState.mk m n ρ) (LabState.mk m n σ) := by
  induction h with
  | refl ρ => exact LabReachable.refl _
  | alice A hA σ _ ih => exact LabReachable.alice (LabState.mk m n _) A hA σ ih
  | bob B hB σ _ ih => exact LabReachable.bob (LabState.mk m n _) B hB σ ih

/-- A run that adds a system to Alice's side in the state `τ` and then throws it away. It ends
where it started. So the steps that change the sizes are not empty. -/
theorem labReachable_ancilla_discard (S : LabState) {E : Type} [Fintype E] [DecidableEq E]
    (τ : Matrix E E ℂ) (hτ : τ.PosSemidef) (hτ1 : τ.trace = 1) :
    LabReachable S (LabState.mk (S.A × E) S.B (ancillaAlice S.ρ τ)) ∧
      LabReachable S (LabState.mk S.A S.B (traceOutAlice (ancillaAlice S.ρ τ))) ∧
      traceOutAlice (ancillaAlice S.ρ τ) = S.ρ := by
  refine ⟨LabReachable.addAlice S τ hτ hτ1 _ (LabReachable.refl _),
    LabReachable.addAlice S τ hτ hτ1 _ (LabReachable.discardAlice _ _ (LabReachable.refl _)),
    ?_⟩
  rw [traceOutAlice_ancillaAlice, hτ1, one_smul]

/-- **No such procedure beats 2.** Start from an unentangled state of trace 1. After any
procedure with added and discarded local systems, the state still obeys the CHSH bound. -/
theorem LabReachable.chsh {S T : LabState} (h : LabReachable S T) (hρ : Separable S.ρ)
    (htr : S.ρ.trace = 1) (A₀ A₁ : Matrix T.A T.A ℂ) (B₀ B₁ : Matrix T.B T.B ℂ)
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian) (hB₀ : B₀.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hA₀sq : A₀ * A₀ = 1) (hA₁sq : A₁ * A₁ = 1) (hB₀sq : B₀ * B₀ = 1) (hB₁sq : B₁ * B₁ = 1) :
    |((T.ρ * (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace).re| ≤ 2 :=
  (h.separable hρ).chsh (h.trace_eq.trans htr) A₀ A₁ B₀ B₁
    hA₀ hA₁ hB₀ hB₁ hA₀sq hA₁sq hB₀sq hB₁sq

/-- **Classical signals cannot make a singlet, even with added and discarded systems.** No such
procedure turns an unentangled state, of any sizes, into the singlet of two qubits. -/
theorem singlet_not_labReachable {S : LabState} (hS : Separable S.ρ) :
    ¬ LabReachable S (LabState.mk (Fin 2) (Fin 2) singlet) :=
  fun h => singlet_not_separable (h.separable hS)

end Theory.Locc
end

/- math/Shannon.lean -/
section
/-!
# The entropy of a state is the Shannon entropy of its odds

`shannon k p` is `-k` times the sum of `p i * log (p i)`. The logarithm is the
natural logarithm, so Boltzmann's constant `k` carries the choice of units.
`Real.log 0 = 0`, and a missing outcome adds nothing.

* `uniform_entropy`: `W` equally likely outcomes have entropy `k log W`.
* `shannon_le_log`, `shannon_eq_log_iff`: for any odds on `W` outcomes the
  entropy is at most `k log W`, with equality exactly when the outcomes are
  equally likely. The constant `k` is positive.
* `state_entropy_eq_shannon`: the entropy of a state for one measurement is
  that Shannon entropy of the measurement's odds.
* `equal_levels_entropy`: the mixture that weights `W` levels equally, read by
  the level measurement, has entropy `k log W`.
* `state_entropy_le`, `state_entropy_eq_iff`: the same bound for the odds of
  any state and any measurement. The odds are the trace rule, and they add up
  to one by `Capacity.probabilities_sum_to_one`.
* `shannon_perm`: a permutation of the outcomes leaves the entropy fixed.
* `shannon_blockSum_le`: grouping the outcomes into blocks does not raise the
  entropy. The entropy of the block sums is at most the entropy of the list.
* `vonNeumann`: the entropy `S = -k tr(ρ log ρ)` of a matrix. The logarithm is
  the continuous functional calculus, and `Real.log 0 = 0`.
* `vonNeumann_eq_shannon`: for a positive semidefinite matrix this is the
  Shannon entropy of its eigenvalues.
* `vonNeumann_unitary`: a unitary change leaves that entropy fixed.
* `vonNeumann_blockSum_le`: grouping those eigenvalues into blocks does not
  raise it. The entropy of the block sums is at most the von Neumann entropy.
* `shannon_mul`: the entropy of a product table is the sum of the two
  entropies.
* `shannon_subadd`, `shannon_subadd_eq_iff`: a joint table has entropy at most
  the sum of the entropies of its row and column sums, with equality exactly
  when the table is a product. The constant `k` is positive.
* `vonNeumann_le_diag`, `vonNeumann_eq_diag_iff`: the von Neumann entropy is
  at most the Shannon entropy of the diagonal entries. A unitary change reads
  the same bound in any orthonormal basis. The entropies agree exactly when
  the matrix is diagonal in that basis, and `k` is positive.
* `vonNeumann_subadd`, `vonNeumann_subadd_eq_iff`: for a state on a product,
  `S(ρ) ≤ S(ρA) + S(ρB)`, with equality exactly for `ρ = ρA ⊗ ρB`. Here `ρA`
  is `ptraceB ρ` and `ρB` is `ptraceA ρ`. The constant `k` is positive.
* `singlet_entropy`, `singlet_reduced_entropy`: the singlet has entropy zero,
  and each reduced state has entropy `k log 2`.
-/

namespace Theory.Shannon

open Matrix Real
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι]

/-- The Shannon entropy of a list of odds `p`. -/
noncomputable def shannon (k : ℝ) (p : ι → ℝ) : ℝ :=
  -k * ∑ i, p i * log (p i)

/-- The entropy of a state for one measurement: the Shannon entropy of the
odds `tr(ρ E a)`. -/
noncomputable def stateEntropy {n : Type*} [Fintype n] [DecidableEq n]
    (k : ℝ) (ρ : Matrix n n ℂ) (E : ι → Matrix n n ℂ) : ℝ :=
  shannon k (fun a => ((ρ * E a).trace).re)

/-- A list of odds that adds up to one lives on a positive number of outcomes. -/
private theorem card_pos_of_sum_one {p : ι → ℝ} (hsum : ∑ i, p i = 1) :
    0 < Fintype.card ι := by
  have hne : Nonempty ι := by
    by_contra h
    have hempty : IsEmpty ι := ⟨fun i => h ⟨i⟩⟩
    have huniv : (Finset.univ : Finset ι) = ∅ := Finset.univ_eq_empty_iff.mpr hempty
    rw [huniv, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  exact Fintype.card_pos_iff.mpr hne

/-- **Equally likely outcomes.** `W` outcomes, each of weight `1/W`, have Shannon
entropy `k log W`. -/
theorem uniform_entropy (k : ℝ) (hι : 0 < Fintype.card ι) :
    shannon k (fun _ : ι => 1 / (Fintype.card ι : ℝ)) =
      k * log (Fintype.card ι) := by
  unfold shannon
  have hW0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hι.ne'
  have hlog : log (1 / (Fintype.card ι : ℝ)) = -log (Fintype.card ι) := by
    rw [log_div one_ne_zero hW0, log_one, zero_sub]
  have hterm : ∀ i : ι,
      (1 / (Fintype.card ι : ℝ)) * log (1 / (Fintype.card ι : ℝ)) =
        -(log (Fintype.card ι) / (Fintype.card ι : ℝ)) := by
    intro _
    rw [hlog]
    ring
  rw [Finset.sum_congr rfl (fun i hi => hterm i), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hsum : (Fintype.card ι : ℝ) *
      -(log (Fintype.card ι) / (Fintype.card ι : ℝ)) =
      -log (Fintype.card ι) := by
    rw [mul_neg, mul_div_cancel₀ _ hW0]
  rw [hsum]
  ring

/-- One outcome contributes at least `p - 1/W` to `p log p + p log W`. -/
private theorem entropyTerm_le (W : ℕ) (hW : 0 < W) {p : ℝ} (hp : 0 ≤ p) :
    p - 1 / (W : ℝ) ≤ p * log p + p * log (W : ℝ) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp only [log_zero, zero_mul, add_zero, zero_sub]
    exact neg_nonpos.mpr (div_nonneg zero_le_one (Nat.cast_nonneg W))
  · have hW0 : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
    have hpos : 0 < p * (W : ℝ) := mul_pos hp (Nat.cast_pos.mpr hW)
    have hineq := log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [log_inv] at hineq
    have hmul := mul_le_mul_of_nonneg_left hineq hp.le
    have hbound : -(p * log (p * (W : ℝ))) ≤ 1 / (W : ℝ) - p := by
      calc
        -(p * log (p * (W : ℝ))) = p * -log (p * (W : ℝ)) := by ring
        _ ≤ p * ((p * (W : ℝ))⁻¹ - 1) := hmul
        _ = p * (p * (W : ℝ))⁻¹ - p := by ring
        _ = (W : ℝ)⁻¹ - p := by rw [mul_inv, mul_inv_cancel_left₀ hp.ne']
        _ = 1 / (W : ℝ) - p := by rw [one_div]
    have hlog : log (p * (W : ℝ)) = log p + log (W : ℝ) := log_mul hp.ne' hW0
    have hmain : p - 1 / (W : ℝ) ≤ p * log (p * (W : ℝ)) := by linarith
    rw [hlog, mul_add] at hmain
    exact hmain

/-- Equality holds for one outcome exactly at the equal weight `1/W`. -/
private theorem entropyTerm_eq_iff (W : ℕ) (hW : 0 < W) {p : ℝ} (hp : 0 ≤ p) :
    p * log p + p * log (W : ℝ) = p - 1 / (W : ℝ) ↔ p = 1 / (W : ℝ) := by
  constructor
  · intro hEq
    rcases hp.eq_or_lt with rfl | hp
    · have h0 : (0 : ℝ) = -(1 / (W : ℝ)) := by
        simpa [log_zero, zero_mul, add_zero] using hEq
      exact absurd (by linarith : (1 : ℝ) / W = 0)
        (one_div_ne_zero (Nat.cast_ne_zero.mpr hW.ne'))
    · have hW0 : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
      have hpos : 0 < p * (W : ℝ) := mul_pos hp (Nat.cast_pos.mpr hW)
      have hlog : log (p * (W : ℝ)) = log p + log (W : ℝ) :=
        log_mul hp.ne' hW0
      have hmul : p * log (p * (W : ℝ)) = p - 1 / (W : ℝ) := by
        rw [hlog, mul_add]
        exact hEq
      have hquot : log (p * (W : ℝ)) = (p - 1 / (W : ℝ)) / p := by
        have hcancel : log (p * (W : ℝ)) = p * log (p * (W : ℝ)) / p :=
          (mul_div_cancel_left₀ _ hp.ne').symm
        rw [hcancel, hmul]
      have hrhs : (p - 1 / (W : ℝ)) / p = 1 - (p * (W : ℝ))⁻¹ := by
        calc
          (p - 1 / (W : ℝ)) / p = p / p - (1 / (W : ℝ)) / p := by ring
          _ = 1 - (1 / (W : ℝ)) / p := by rw [div_self hp.ne']
          _ = 1 - 1 / ((W : ℝ) * p) := by rw [div_div]
          _ = 1 - ((W : ℝ) * p)⁻¹ := by rw [one_div]
          _ = 1 - (p * (W : ℝ))⁻¹ := by rw [mul_comm]
      have hinvlog : log (p * (W : ℝ))⁻¹ = (p * (W : ℝ))⁻¹ - 1 := by
        have hform : log (p * (W : ℝ)) = 1 - (p * (W : ℝ))⁻¹ := by
          rw [hquot, hrhs]
        rw [log_inv, hform]
        ring
      have hx : 0 < (p * (W : ℝ))⁻¹ := inv_pos.mpr hpos
      have hinv : (p * (W : ℝ))⁻¹ = 1 := by
        by_contra hne
        exact absurd hinvlog (ne_of_lt (log_lt_sub_one_of_pos hx hne))
      rw [eq_div_iff hW0]
      exact inv_eq_one.mp hinv
  · rintro rfl
    have hW0 : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
    have hlog : log (1 / (W : ℝ)) = -log (W : ℝ) := by
      rw [log_div one_ne_zero hW0, log_one, zero_sub]
    rw [hlog]
    ring

private noncomputable def gap (p : ι → ℝ) (i : ι) : ℝ :=
  p i * log (p i) + p i * log (Fintype.card ι : ℝ) -
    (p i - 1 / (Fintype.card ι : ℝ))

private theorem gap_sum (p : ι → ℝ) (hsum : ∑ i, p i = 1) :
    ∑ i, gap p i = (∑ i, p i * log (p i)) + log (Fintype.card ι : ℝ) := by
  have hW : 0 < Fintype.card ι := card_pos_of_sum_one hsum
  have hW0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
  have hsplit : ∑ i, gap p i =
      (∑ i, p i * log (p i)) + (∑ i, p i * log (Fintype.card ι : ℝ)) -
        ∑ i, (p i - 1 / (Fintype.card ι : ℝ)) := by
    simp only [gap]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hmul : ∑ i, p i * log (Fintype.card ι : ℝ) = log (Fintype.card ι : ℝ) := by
    rw [← Finset.sum_mul, hsum, one_mul]
  have hsub : ∑ i, (p i - 1 / (Fintype.card ι : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one_div_cancel hW0, sub_self]
  rw [hsplit, hmul, hsub, sub_zero]

private theorem gap_nonneg (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (i : ι) : 0 ≤ gap p i := by
  have hW : 0 < Fintype.card ι := card_pos_of_sum_one hsum
  unfold gap
  linarith [entropyTerm_le (Fintype.card ι) hW (hp i)]

/-- **The entropy is at most `k log W`.** The odds are nonnegative and add up to
one, and `k` is positive. `W` is the number of outcomes. -/
theorem shannon_le_log (k : ℝ) (p : ι → ℝ) (hk : 0 < k) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) :
    shannon k p ≤ k * log (Fintype.card ι) := by
  have hnn : 0 ≤ ∑ i, gap p i :=
    Finset.sum_nonneg fun i _ => gap_nonneg p hp hsum i
  rw [gap_sum p hsum] at hnn
  have hs : -(∑ i, p i * log (p i)) ≤ log (Fintype.card ι) := by linarith
  unfold shannon
  calc
    -k * ∑ i, p i * log (p i) = k * -(∑ i, p i * log (p i)) := by ring
    _ ≤ k * log (Fintype.card ι) := mul_le_mul_of_nonneg_left hs hk.le

/-- **Equality exactly for equal odds.** Under the same hypotheses, the entropy
equals `k log W` exactly when every outcome has weight `1/W`. -/
theorem shannon_eq_log_iff (k : ℝ) (p : ι → ℝ) (hk : 0 < k) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) :
    shannon k p = k * log (Fintype.card ι) ↔
      ∀ i, p i = 1 / (Fintype.card ι : ℝ) := by
  constructor
  · intro hEq
    have hs : ∑ i, p i * log (p i) = -log (Fintype.card ι) := by
      unfold shannon at hEq
      apply mul_left_cancel₀ (ne_of_gt hk)
      calc
        k * ∑ i, p i * log (p i) = -(-k * ∑ i, p i * log (p i)) := by ring
        _ = -(k * log (Fintype.card ι)) := by rw [hEq]
        _ = k * -log (Fintype.card ι) := by ring
    have hzero : ∑ i, gap p i = 0 := by
      rw [gap_sum p hsum, hs]
      ring
    have hgi :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => gap_nonneg p hp hsum i).mp hzero
    intro i
    have hterm : p i * log (p i) + p i * log (Fintype.card ι : ℝ) =
        p i - 1 / (Fintype.card ι : ℝ) := by
      have h0 : gap p i = 0 := hgi i (Finset.mem_univ i)
      unfold gap at h0
      linarith
    exact (entropyTerm_eq_iff _ (card_pos_of_sum_one hsum) (hp i)).mp hterm
  · intro h
    have hp' : p = fun _ => 1 / (Fintype.card ι : ℝ) := funext h
    rw [hp']
    exact uniform_entropy k (card_pos_of_sum_one hsum)

/-- The entropy of a state for one measurement is the Shannon entropy of its odds. This holds
by definition (the proof is `rfl`): it only unfolds `stateEntropy`, so it checks nothing.
The facts with content are `measurement_odds` (the odds are probabilities) and the bounds on
`shannon` below. -/
theorem state_entropy_eq_shannon {n : Type*} [Fintype n] [DecidableEq n]
    (k : ℝ) (ρ : Matrix n n ℂ) (E : ι → Matrix n n ℂ) :
    stateEntropy k ρ E = shannon k (fun a => ((ρ * E a).trace).re) := rfl

/-- The odds of one measurement on a state are nonnegative and add up to one. -/
theorem measurement_odds {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (E : ι → Matrix n n ℂ) (hE : ∀ a, (E a).PosSemidef) (hsum : ∑ a, E a = 1) :
    (∀ a, 0 ≤ ((ρ * E a).trace).re) ∧ ∑ a, ((ρ * E a).trace).re = 1 := by
  have hpos : ∀ a, 0 ≤ ((ρ * E a).trace).re :=
    fun a => (Capacity.trace_mul_posSemidef_nonneg ρ (E a) hρ (hE a)).1
  refine ⟨hpos, ?_⟩
  have hcomplex := Capacity.probabilities_sum_to_one ρ htr E hsum
  have hz : ∀ a, (ρ * E a).trace = ↑(((ρ * E a).trace).re) := by
    intro a
    apply Complex.ext
    · rw [Complex.ofReal_re]
    · rw [Complex.ofReal_im]
      exact (Capacity.trace_mul_posSemidef_nonneg ρ (E a) hρ (hE a)).2
  rw [Finset.sum_congr rfl (fun a _ => hz a), ← Complex.ofReal_sum] at hcomplex
  exact Complex.ofReal_injective (hcomplex.trans Complex.ofReal_one.symm)

/-- **A state's entropy is at most `k log W`.** `W` is the number of outcomes of
the measurement. -/
theorem state_entropy_le {n : Type*} [Fintype n] [DecidableEq n]
    (k : ℝ) (hk : 0 < k) (ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (E : ι → Matrix n n ℂ) (hE : ∀ a, (E a).PosSemidef) (hsum : ∑ a, E a = 1) :
    stateEntropy k ρ E ≤ k * log (Fintype.card ι) := by
  have hodds := measurement_odds ρ hρ htr E hE hsum
  simpa [stateEntropy] using
    shannon_le_log k (fun a => ((ρ * E a).trace).re) hk hodds.1 hodds.2

/-- **Equality exactly when the state's outcomes are equally likely.** -/
theorem state_entropy_eq_iff {n : Type*} [Fintype n] [DecidableEq n]
    (k : ℝ) (hk : 0 < k) (ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (E : ι → Matrix n n ℂ) (hE : ∀ a, (E a).PosSemidef) (hsum : ∑ a, E a = 1) :
    stateEntropy k ρ E = k * log (Fintype.card ι) ↔
      ∀ a, ((ρ * E a).trace).re = 1 / (Fintype.card ι : ℝ) := by
  have hodds := measurement_odds ρ hρ htr E hE hsum
  simpa [stateEntropy] using
    shannon_eq_log_iff k (fun a => ((ρ * E a).trace).re) hk hodds.1 hodds.2

private theorem one_div_nat_cast (W : ℕ) :
    (1 / (W : ℂ)) = (↑(1 / (W : ℝ)) : ℂ) := by
  rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]

private theorem one_div_nat_nonneg (W : ℕ) : 0 ≤ (1 / (W : ℂ)) := by
  rw [one_div_nat_cast W]
  exact Complex.zero_le_real.mpr (div_nonneg zero_le_one (Nat.cast_nonneg _))

private theorem one_div_nat_re (W : ℕ) : (1 / (W : ℂ)).re = 1 / (W : ℝ) := by
  rw [one_div_nat_cast W, Complex.ofReal_re]

/-- The mixture that gives each of `W` levels the weight `1/W`. -/
noncomputable def equalLevels (W : ℕ) : Matrix (Fin W) (Fin W) ℂ :=
  (1 / (W : ℂ)) • 1

/-- The measurement that reads which of the `W` levels the system is in. -/
noncomputable def levelRead (W : ℕ) : Fin W → Matrix (Fin W) (Fin W) ℂ :=
  fun j => single j j 1

private theorem equalLevels_state (W : ℕ) (hW : 0 < W) :
    (equalLevels W).PosSemidef ∧ (equalLevels W).trace = 1 := by
  refine ⟨PosSemidef.one.smul (one_div_nat_nonneg W), ?_⟩
  rw [equalLevels, trace_smul, trace_one, Fintype.card_fin]
  change (1 / (W : ℂ)) * (W : ℂ) = 1
  exact div_mul_cancel₀ 1 (Nat.cast_ne_zero.mpr hW.ne')

private theorem levelRead_posSemidef (W : ℕ) (j : Fin W) :
    (levelRead W j).PosSemidef := by
  unfold levelRead
  rw [← diagonal_single]
  refine PosSemidef.diagonal fun l => ?_
  by_cases h : l = j
  · subst h
    simp
  · simp [Pi.single_eq_of_ne h]

private theorem equalLevels_odds (W : ℕ) (j : Fin W) :
    ((equalLevels W * levelRead W j).trace).re = 1 / (W : ℝ) := by
  unfold equalLevels levelRead
  rw [smul_mul, one_mul, trace_smul, trace_single_eq_same]
  change ((1 / (W : ℂ)) * (1 : ℂ)).re = 1 / (W : ℝ)
  rw [mul_one, one_div_nat_re W]

/-- **A permutation of the outcomes leaves the entropy fixed.** -/
theorem shannon_perm (k : ℝ) (p : ι → ℝ) (σ : Equiv.Perm ι) :
    shannon k (p ∘ σ) = shannon k p := by
  unfold shannon
  congr 1
  exact Equiv.sum_comp σ fun j => p j * log (p j)

/-- The odds of one block: the sum of the odds of the outcomes sent there. -/
noncomputable def blockSum {κ : Type*} [Fintype κ] [DecidableEq κ]
    (f : ι → κ) (p : ι → ℝ) (b : κ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => f i = b), p i

/-- **Grouping outcomes does not raise the entropy.** `f` sorts the outcomes into
blocks. The entropy of the block sums is at most the entropy of the original
list. `k` is positive and the odds are nonnegative. -/
theorem shannon_blockSum_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (k : ℝ) (hk : 0 < k) (f : ι → κ) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) :
    shannon k (blockSum f p) ≤ shannon k p := by
  have hterm : ∀ i, p i * log (p i) ≤ p i * log (blockSum f p (f i)) := by
    intro i
    rcases (hp i).eq_or_lt with h0 | hpi
    · rw [← h0]
      simp [log_zero, zero_mul]
    · have hmem : i ∈ Finset.univ.filter (fun j => f j = f i) := by simp
      have hle : p i ≤ blockSum f p (f i) :=
        Finset.single_le_sum (fun j _ => hp j) hmem
      have hq : 0 < blockSum f p (f i) := lt_of_lt_of_le hpi hle
      have hlog : log (p i) ≤ log (blockSum f p (f i)) :=
        (log_le_log_iff hpi hq).mpr hle
      exact mul_le_mul_of_nonneg_left hlog hpi.le
  have hsum : ∑ i, p i * log (p i) ≤
      ∑ i, p i * log (blockSum f p (f i)) :=
    Finset.sum_le_sum fun i _ => hterm i
  have hgroup : ∑ i, p i * log (blockSum f p (f i)) =
      ∑ b, blockSum f p b * log (blockSum f p b) := by
    have hinner : ∀ b, blockSum f p b * log (blockSum f p b) =
        ∑ i ∈ Finset.univ.filter (fun i => f i = b),
          p i * log (blockSum f p (f i)) := by
      intro b
      have hconst :
          (∑ i ∈ Finset.univ.filter (fun i => f i = b),
            p i * log (blockSum f p (f i))) =
          (∑ i ∈ Finset.univ.filter (fun i => f i = b),
            p i * log (blockSum f p b)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hf : f i = b := (Finset.mem_filter.mp hi).2
        rw [hf]
      rw [hconst, ← Finset.sum_mul]
      unfold blockSum
      rfl
    simp_rw [hinner]
    exact (Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_univ _)
      (fun i => p i * log (blockSum f p (f i)))).symm
  have hneg : -k ≤ 0 := neg_nonpos.mpr hk.le
  unfold shannon
  calc
    -k * ∑ b, blockSum f p b * log (blockSum f p b)
        = -k * ∑ i, p i * log (blockSum f p (f i)) := by rw [hgroup]
    _ ≤ -k * ∑ i, p i * log (p i) :=
      mul_le_mul_of_nonpos_left hsum hneg

/-- **`W` equally likely levels have entropy `k log W`.** The state is the equal
mixture of the levels, and the measurement reads the level. -/
theorem equal_levels_entropy (k : ℝ) (W : ℕ) (hW : 0 < W) :
    stateEntropy k (equalLevels W) (levelRead W) = k * log (W : ℝ) := by
  have hodds : (fun j => ((equalLevels W * levelRead W j).trace).re) =
      fun _ : Fin W => 1 / (W : ℝ) := by
    funext j
    exact equalLevels_odds W j
  unfold stateEntropy
  rw [hodds]
  simpa [Fintype.card_fin] using
    uniform_entropy (ι := Fin W) k (by simpa [Fintype.card_fin] using hW)

/-- The von Neumann entropy `S = -k tr(ρ log ρ)`.

`cfc Real.log ρ` is the continuous functional calculus. On a zero eigenvalue,
`Real.log 0 = 0`, so that level adds nothing, as a missing outcome does in
`shannon`. -/
noncomputable def vonNeumann {n : Type*} [Fintype n] [DecidableEq n]
    (k : ℝ) (ρ : Matrix n n ℂ) : ℝ :=
  -k * ((ρ * cfc Real.log ρ).trace).re

/-- The trace `tr(ρ log ρ)` is the sum of `λ log λ` over the eigenvalues. -/
private theorem mul_log_trace_re {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    ((ρ * cfc Real.log ρ).trace).re =
      ∑ i, hρ.isHermitian.eigenvalues i * log (hρ.isHermitian.eigenvalues i) := by
  let h := hρ.isHermitian
  let U := h.eigenvectorUnitary
  let eig := h.eigenvalues
  have hlog : cfc Real.log ρ =
      Unitary.conjStarAlgAut ℂ _ U (diagonal (RCLike.ofReal ∘ log ∘ eig)) := by
    rw [h.cfc_eq Real.log]
    unfold IsHermitian.cfc
    rfl
  have hspec : ρ =
      Unitary.conjStarAlgAut ℂ _ U (diagonal (RCLike.ofReal ∘ eig)) :=
    h.spectral_theorem
  rw [hlog]
  conv_lhs => rw [hspec]
  rw [← map_mul, diagonal_mul_diagonal, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self U, one_mul, trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply]
  rw [← RCLike.ofReal_mul]
  rfl

/-- **The von Neumann entropy is the Shannon entropy of the eigenvalues.** -/
theorem vonNeumann_eq_shannon {n : Type*} [Fintype n] [DecidableEq n]
    (k : ℝ) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    vonNeumann k ρ = shannon k hρ.isHermitian.eigenvalues := by
  unfold vonNeumann shannon
  rw [mul_log_trace_re hρ]

/-- **A unitary change leaves the von Neumann entropy fixed.** -/
theorem vonNeumann_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (k : ℝ) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (U : Matrix.unitaryGroup n ℂ) :
    vonNeumann k ((U : Matrix n n ℂ) * ρ * star (U : Matrix n n ℂ)) =
      vonNeumann k ρ := by
  let σ : Matrix n n ℂ := (U : Matrix n n ℂ) * ρ * star (U : Matrix n n ℂ)
  have hUnit : IsUnit (U : Matrix n n ℂ) := (Unitary.toUnits U).isUnit
  have hσ : σ.PosSemidef := hUnit.posSemidef_star_right_conjugate_iff.mpr hρ
  have hchar : σ.charpoly = ρ.charpoly := by
    dsimp [σ]
    rw [charpoly_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self U, one_mul]
  have hev :
      hσ.isHermitian.eigenvalues = hρ.isHermitian.eigenvalues :=
    (hσ.isHermitian.eigenvalues_eq_eigenvalues_iff hρ.isHermitian).mpr hchar
  rw [vonNeumann_eq_shannon k hσ, vonNeumann_eq_shannon k hρ, hev]

/-- **Grouping the eigenvalues into blocks does not raise the entropy.**
The eigenvalues are the odds of the levels of `ρ`. The Shannon entropy of the
block sums is at most the von Neumann entropy. `k` is positive. -/
theorem vonNeumann_blockSum_le {n : Type*} [Fintype n] [DecidableEq n]
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (k : ℝ) (hk : 0 < k) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (f : n → κ) :
    shannon k (blockSum f hρ.isHermitian.eigenvalues) ≤ vonNeumann k ρ := by
  rw [vonNeumann_eq_shannon k hρ]
  exact shannon_blockSum_le k hk f hρ.isHermitian.eigenvalues
    fun i => hρ.eigenvalues_nonneg i

section Subadditivity

variable {κ : Type*} [Fintype κ]

/-- `x log y ≤ x log x + y - x` when `x ≥ 0` and `y > 0`. -/
private theorem mul_log_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * log y ≤ x * log x + y - x := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa [log_zero] using hy.le
  · have hsub := self_sub_one_le_mul_log (div_nonneg hx.le hy.le)
    have hlog : log (x / y) = log x - log y := log_div hx.ne' hy.ne'
    have hmul := mul_le_mul_of_nonneg_left hsub hy.le
    have hleft : y * (x / y - 1) = x - y := by
      rw [mul_sub, mul_one, mul_div_cancel₀ x hy.ne']
    have hright : y * (x / y * log (x / y)) = x * log (x / y) := by
      rw [← mul_assoc, mul_div_cancel₀ x hy.ne']
    have hre : x - y ≤ x * log x - x * log y := by
      calc
        x - y = y * (x / y - 1) := hleft.symm
        _ ≤ y * (x / y * log (x / y)) := hmul
        _ = x * log (x / y) := hright
        _ = x * (log x - log y) := by rw [hlog]
        _ = x * log x - x * log y := by ring
    linarith

/-- The same comparison is an equality exactly when `x = y`. -/
private theorem mul_log_eq_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * log y = x * log x + y - x ↔ x = y := by
  constructor
  · intro hEq
    rcases hx.eq_or_lt with rfl | hx
    · have : (0 : ℝ) = y := by simpa [log_zero] using hEq
      exact absurd this.symm hy.ne'
    · have ht : 0 < x / y := div_pos hx hy
      have hre_lt : x / y ≠ 1 → x * log y < x * log x + y - x := by
        intro hne
        have hsub := self_sub_one_lt_mul_log ht.le hne
        have hlog : log (x / y) = log x - log y := log_div hx.ne' hy.ne'
        have hmul := mul_lt_mul_of_pos_left hsub hy
        have hleft : y * (x / y - 1) = x - y := by
          rw [mul_sub, mul_one, mul_div_cancel₀ x hy.ne']
        have hright : y * (x / y * log (x / y)) = x * log (x / y) := by
          rw [← mul_assoc, mul_div_cancel₀ x hy.ne']
        have hre : x - y < x * log x - x * log y := by
          calc
            x - y = y * (x / y - 1) := hleft.symm
            _ < y * (x / y * log (x / y)) := hmul
            _ = x * log (x / y) := hright
            _ = x * (log x - log y) := by rw [hlog]
            _ = x * log x - x * log y := by ring
        linarith
      have hxy : x / y = 1 := by
        by_contra hne
        exact (hre_lt hne).ne hEq
      rw [div_eq_iff hy.ne'] at hxy
      simpa using hxy
  · rintro rfl
    ring

/-- Splitting the logarithm of a product. A zero factor contributes nothing. -/
private theorem mul_log_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a * b) * log (a * b) = (a * b) * log a + (a * b) * log b := by
  rcases ha.eq_or_lt with rfl | ha
  · simp [log_zero]
  rcases hb.eq_or_lt with rfl | hb
  · simp [log_zero]
  · rw [log_mul ha.ne' hb.ne']
    ring

/-- **The entropy of a product table is the sum of the two entropies.**
Both lists are nonnegative and add up to one. -/
theorem shannon_mul (k : ℝ) {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hA : ∑ i, a i = 1) (hB : ∑ j, b j = 1) :
    shannon k (fun t : ι × κ => a t.1 * b t.2) = shannon k a + shannon k b := by
  unfold shannon
  have hsplit : ∀ i j,
      (a i * b j) * log (a i * b j) =
        (a i * b j) * log (a i) + (a i * b j) * log (b j) :=
    fun i j => mul_log_add (ha i) (hb j)
  have hsum : ∑ t : ι × κ, (a t.1 * b t.2) * log (a t.1 * b t.2) =
      ∑ i, a i * log (a i) + ∑ j, b j * log (b j) := by
    simp_rw [hsplit, Fintype.sum_prod_type, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, hB, mul_one]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul, hA, one_mul]
  rw [hsum]
  ring

/-- One cell of a joint table, compared with the product of its marginals.
`y = 0` forces `x = 0`. -/
private theorem cell_log_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hzero : y = 0 → x = 0) : x * log y ≤ x * log x + y - x := by
  rcases hy.eq_or_lt with rfl | hy
  · have hx0 : x = 0 := hzero rfl
    simp [hx0, log_zero]
  · exact mul_log_le hx hy

private theorem cell_log_eq_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hzero : y = 0 → x = 0) : x * log y = x * log x + y - x ↔ x = y := by
  rcases hy.eq_or_lt with rfl | hy
  · have hx0 : x = 0 := hzero rfl
    simp [hx0, log_zero]
  · exact mul_log_eq_iff hx hy

/-- `∑ x log x` on the row and column sums is at most the joint sum. The two
sums agree exactly when every cell is the product of its marginals. -/
private theorem marginal_log_spec (p : ι × κ → ℝ)
    (hp : ∀ t, 0 ≤ p t) (hsum : ∑ t, p t = 1) :
    (∑ i, (∑ j, p (i, j)) * log (∑ j, p (i, j)) +
        ∑ j, (∑ i, p (i, j)) * log (∑ i, p (i, j))) ≤
      ∑ t, p t * log (p t) ∧
    ((∑ i, (∑ j, p (i, j)) * log (∑ j, p (i, j)) +
        ∑ j, (∑ i, p (i, j)) * log (∑ i, p (i, j))) =
      ∑ t, p t * log (p t) ↔
      ∀ i j, p (i, j) =
        (∑ j' : κ, p (i, j')) * (∑ i' : ι, p (i', j))) := by
  let pA : ι → ℝ := fun i => ∑ j, p (i, j)
  let pB : κ → ℝ := fun j => ∑ i, p (i, j)
  have hA : ∀ i, 0 ≤ pA i := fun i => Finset.sum_nonneg fun j _ => hp (i, j)
  have hB : ∀ j, 0 ≤ pB j := fun j => Finset.sum_nonneg fun i _ => hp (i, j)
  have hAsum : ∑ i, pA i = 1 := by
    simpa [pA, Fintype.sum_prod_type] using hsum
  have hBsum : ∑ j, pB j = 1 := by
    rw [← hsum, Fintype.sum_prod_type_right]
  have hprod : ∑ t : ι × κ, pA t.1 * pB t.2 = 1 := by
    rw [Fintype.sum_prod_type, ← Fintype.sum_mul_sum, hAsum, hBsum, mul_one]
  have hleA : ∀ i j, p (i, j) ≤ pA i := fun i j =>
    Finset.single_le_sum (fun j _ => hp (i, j)) (Finset.mem_univ j)
  have hleB : ∀ i j, p (i, j) ≤ pB j := fun i j =>
    Finset.single_le_sum (fun i _ => hp (i, j)) (Finset.mem_univ i)
  have hzero : ∀ i j, pA i * pB j = 0 → p (i, j) = 0 := by
    intro i j hy
    rcases mul_eq_zero.mp hy with hAi | hBj
    · exact le_antisymm (by simpa [hAi] using hleA i j) (hp (i, j))
    · exact le_antisymm (by simpa [hBj] using hleB i j) (hp (i, j))
  have hcell : ∀ i j, p (i, j) * log (pA i * pB j) ≤
      p (i, j) * log (p (i, j)) + pA i * pB j - p (i, j) := by
    intro i j
    exact cell_log_le (hp (i, j)) (mul_nonneg (hA i) (hB j)) (hzero i j)
  have hsplit : ∀ i j, p (i, j) * log (pA i * pB j) =
      p (i, j) * log (pA i) + p (i, j) * log (pB j) := by
    intro i j
    rcases (hp (i, j)).eq_or_lt with hp0 | hp0
    · rw [← hp0]
      simp
    · have hAi : 0 < pA i := lt_of_lt_of_le hp0 (hleA i j)
      have hBj : 0 < pB j := lt_of_lt_of_le hp0 (hleB i j)
      rw [log_mul hAi.ne' hBj.ne']
      ring
  have hsplit' : ∀ t : ι × κ, p t * log (pA t.1 * pB t.2) =
      p t * log (pA t.1) + p t * log (pB t.2) := fun t => hsplit t.1 t.2
  have hcancel : ∑ t : ι × κ, (p t * log (p t) + pA t.1 * pB t.2 - p t) =
      ∑ t, p t * log (p t) := by
    have hsplitSum : ∑ t, (p t * log (p t) + pA t.1 * pB t.2 - p t) =
        ∑ t, p t * log (p t) + ∑ t, (pA t.1 * pB t.2 - p t) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    rw [hsplitSum, Finset.sum_sub_distrib, hprod, hsum, sub_self, add_zero]
  have hleft : ∑ t : ι × κ, p t * log (pA t.1 * pB t.2) ≤
      ∑ t, p t * log (p t) := by
    calc
      ∑ t, p t * log (pA t.1 * pB t.2) ≤
          ∑ t, (p t * log (p t) + pA t.1 * pB t.2 - p t) :=
        Finset.sum_le_sum fun t _ => hcell t.1 t.2
      _ = ∑ t, p t * log (p t) := hcancel
  have hmarg : ∑ t : ι × κ, p t * log (pA t.1 * pB t.2) =
      ∑ i, pA i * log (pA i) + ∑ j, pB j * log (pB j) := by
    simp_rw [hsplit', Fintype.sum_prod_type, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [pA]
      rw [← Finset.sum_mul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [pB]
      rw [← Finset.sum_mul]
  have hineq : ∑ i, pA i * log (pA i) + ∑ j, pB j * log (pB j) ≤
      ∑ t, p t * log (p t) := by
    rw [← hmarg]
    exact hleft
  refine ⟨by simpa only [pA, pB] using hineq, ?_⟩
  constructor
  · intro hEq
    have hsums : ∑ i, pA i * log (pA i) + ∑ j, pB j * log (pB j) =
        ∑ t, p t * log (p t) := by simpa only [pA, pB] using hEq
    have hgap0 : ∀ t : ι × κ, 0 ≤
        (p t * log (p t) + pA t.1 * pB t.2 - p t) -
          p t * log (pA t.1 * pB t.2) := by
      intro t
      linarith [hcell t.1 t.2]
    have hgapSum : ∑ t, ((p t * log (p t) + pA t.1 * pB t.2 - p t) -
        p t * log (pA t.1 * pB t.2)) = 0 := by
      rw [Finset.sum_sub_distrib, hcancel, hmarg, hsums, sub_self]
    intro i j
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => hgap0 t)).mp
      hgapSum (i, j) (Finset.mem_univ _)
    have hcellEq : p (i, j) * log (pA i * pB j) =
        p (i, j) * log (p (i, j)) + pA i * pB j - p (i, j) := by linarith
    have hxy :=
      (cell_log_eq_iff (hp (i, j)) (mul_nonneg (hA i) (hB j)) (hzero i j)).mp
        hcellEq
    simpa only [pA, pB] using hxy
  · intro hprodCell
    have hpEq : ∀ t : ι × κ, p t = pA t.1 * pB t.2 := by
      intro t
      simpa only [pA, pB] using hprodCell t.1 t.2
    have hsame : ∑ t, p t * log (p t) =
        ∑ t, p t * log (pA t.1 * pB t.2) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hpEq t]
    have hback : ∑ i, pA i * log (pA i) + ∑ j, pB j * log (pB j) =
        ∑ t, p t * log (p t) := by rw [hsame, hmarg]
    simpa only [pA, pB] using hback

/-- **Subadditivity of the Shannon entropy.** For a joint table with nonnegative
entries that add up to one, the entropy is at most the sum of the entropies of
the row sums and the column sums. `k` is positive. -/
theorem shannon_subadd (k : ℝ) (hk : 0 < k) (p : ι × κ → ℝ)
    (hp : ∀ t, 0 ≤ p t) (hsum : ∑ t, p t = 1) :
    shannon k p ≤
      shannon k (fun i => ∑ j, p (i, j)) +
        shannon k (fun j => ∑ i, p (i, j)) := by
  have hineq := (marginal_log_spec p hp hsum).1
  have hneg : -k ≤ 0 := neg_nonpos.mpr hk.le
  unfold shannon
  calc
    -k * ∑ t, p t * log (p t) ≤
        -k * (∑ i, (∑ j, p (i, j)) * log (∑ j, p (i, j)) +
          ∑ j, (∑ i, p (i, j)) * log (∑ i, p (i, j))) :=
      mul_le_mul_of_nonpos_left hineq hneg
    _ = -k * ∑ i, (∑ j, p (i, j)) * log (∑ j, p (i, j)) +
          -k * ∑ j, (∑ i, p (i, j)) * log (∑ i, p (i, j)) := by ring

/-- **Equality in classical subadditivity.** The entropies agree exactly when
the joint table is the product of its row sums and its column sums. `k` is
positive. -/
theorem shannon_subadd_eq_iff (k : ℝ) (hk : 0 < k) (p : ι × κ → ℝ)
    (hp : ∀ t, 0 ≤ p t) (hsum : ∑ t, p t = 1) :
    shannon k p =
      shannon k (fun i => ∑ j, p (i, j)) +
        shannon k (fun j => ∑ i, p (i, j)) ↔
      ∀ i j, p (i, j) =
        (∑ j' : κ, p (i, j')) * (∑ i' : ι, p (i', j)) := by
  have hiff := (marginal_log_spec p hp hsum).2
  have hk0 : -k ≠ 0 := neg_ne_zero.mpr hk.ne'
  unfold shannon
  constructor
  · intro hEq
    have hscaled : -k * ∑ t, p t * log (p t) =
        -k * (∑ i, (∑ j, p (i, j)) * log (∑ j, p (i, j)) +
          ∑ j, (∑ i, p (i, j)) * log (∑ i, p (i, j))) := by
      rw [hEq]
      ring
    exact hiff.mp (mul_left_cancel₀ hk0 hscaled).symm
  · intro hprod
    rw [← hiff.mpr hprod]
    ring

end Subadditivity

section Diagonal

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
/-- A diagonal entry of a Hermitian matrix is a real number. -/
private theorem hermitian_diag_coe {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (i : n) :
    ρ i i = RCLike.ofReal ((ρ i i).re) := by
  have hstar : star (ρ i i) = ρ i i := hρ.apply i i
  rw [Complex.star_def, Complex.conj_eq_iff_im] at hstar
  exact Complex.ext rfl hstar

/-- One entry of `ρ`, written in its eigenbasis. -/
private theorem eigen_entry {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (i j : n) :
    ρ i j = ∑ a, (hρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) i a *
      RCLike.ofReal (hρ.isHermitian.eigenvalues a) *
      star ((hρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) j a) := by
  have hmat : ρ =
      (hρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
        diagonal (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues) *
        star (hρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) := by
    simpa [Unitary.conjStarAlgAut_apply, Unitary.coe_star] using
      hρ.isHermitian.spectral_theorem
  refine (congr_fun (congr_fun hmat i) j).trans ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_diagonal, Matrix.star_apply, Function.comp_apply]

/-- The real diagonal is the eigenbasis average of the eigenvalues. -/
private theorem diag_re_of_eigen {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (i : n) :
    (ρ i i).re = ∑ a, hρ.isHermitian.eigenvalues a *
      Complex.normSq ((hρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) i a) := by
  rw [eigen_entry hρ i i, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  set z : ℂ := (hρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) i a
  set r : ℝ := hρ.isHermitian.eigenvalues a
  have hz : z * star z = (Complex.normSq z : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj]
  have hmul : z * RCLike.ofReal r * star z =
      RCLike.ofReal (r * Complex.normSq z) := by
    rw [show z * RCLike.ofReal r * star z = RCLike.ofReal r * (z * star z) by ring, hz]
    exact (Complex.ofReal_mul r (Complex.normSq z)).symm
  rw [hmul]
  rfl

private theorem unitary_row_normSq (U : Matrix.unitaryGroup n ℂ) (i : n) :
    ∑ a, Complex.normSq ((U : Matrix n n ℂ) i a) = 1 := by
  have hmat : (U : Matrix n n ℂ) * star (U : Matrix n n ℂ) = 1 :=
    Unitary.coe_mul_star_self U
  have hentry : ∑ a, (U : Matrix n n ℂ) i a * star ((U : Matrix n n ℂ) i a) = 1 := by
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] using
      congr_fun (congr_fun hmat i) i
  simp_rw [Complex.star_def, Complex.mul_conj] at hentry
  simpa using congrArg Complex.re hentry

private theorem unitary_col_normSq (U : Matrix.unitaryGroup n ℂ) (a : n) :
    ∑ i, Complex.normSq ((U : Matrix n n ℂ) i a) = 1 := by
  have hmat : star (U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self U
  have hentry : ∑ i, star ((U : Matrix n n ℂ) i a) * (U : Matrix n n ℂ) i a = 1 := by
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] using
      congr_fun (congr_fun hmat a) a
  simp_rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self] at hentry
  simpa using congrArg Complex.re hentry

/-- Jensen's inequality for `x log x` and a probability weight. -/
private theorem mul_log_jensen {ι : Type*} [Fintype ι] (w lam : ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hlam : ∀ a, 0 ≤ lam a) (hsum : ∑ a, w a = 1) :
    (∑ a, w a * lam a) * log (∑ a, w a * lam a) ≤
      ∑ a, w a * (lam a * log (lam a)) := by
  simpa [smul_eq_mul] using convexOn_mul_log.map_sum_le (t := Finset.univ) (w := w)
    (p := lam) (fun a _ => hw a) hsum (fun a _ => Set.mem_Ici.mpr (hlam a))

/-- Equality holds exactly on the eigenvalues that carry positive weight. -/
private theorem mul_log_jensen_eq {ι : Type*} [Fintype ι] (w lam : ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hlam : ∀ a, 0 ≤ lam a) (hsum : ∑ a, w a = 1)
    (heq : (∑ a, w a * lam a) * log (∑ a, w a * lam a) =
      ∑ a, w a * (lam a * log (lam a)))
    ⦃a : ι⦄ (ha : w a ≠ 0) ⦃b : ι⦄ (hb : w b ≠ 0) : lam a = lam b := by
  have hiff := strictConvexOn_mul_log.map_sum_eq_iff_of_nonneg (t := Finset.univ)
    (w := w) (p := lam) (fun a _ => hw a) hsum
    (fun a _ => Set.mem_Ici.mpr (hlam a))
  have hsmul : (∑ a, w a • lam a) * log (∑ a, w a • lam a) =
      ∑ a, w a • (lam a * log (lam a)) := by simpa [smul_eq_mul] using heq
  exact hiff.mp hsmul (j := a) (Finset.mem_univ a) ha (k := b)
    (Finset.mem_univ b) hb

/-- A diagonal positive matrix has the same Shannon data on its diagonal and
on its eigenvalues. -/
private theorem shannon_eigen_eq_diag (k : ℝ) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (hdiag : ρ = diagonal fun i => ρ i i) :
    shannon k hρ.isHermitian.eigenvalues = shannon k (fun i => (ρ i i).re) := by
  have hcoe : ∀ i, ρ i i = RCLike.ofReal ((ρ i i).re) :=
    fun i => hermitian_diag_coe hρ.isHermitian i
  have hroots : ρ.charpoly.roots = Finset.univ.val.map fun i => ρ i i := by
    rw [hdiag, Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hm : Finset.univ.val.map (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues) =
      Finset.univ.val.map fun i => ρ i i := by
    rw [← hρ.isHermitian.roots_charpoly_eq_eigenvalues, hroots]
  have hidx : Finset.univ.val.map (fun i => ρ i i) =
      Finset.univ.val.map (RCLike.ofReal ∘ fun i => (ρ i i).re) :=
    Multiset.map_congr rfl fun i _ => hcoe i
  have hm' := hm.trans hidx
  have hmR : Finset.univ.val.map hρ.isHermitian.eigenvalues =
      Finset.univ.val.map fun i => (ρ i i).re := by
    apply_fun Multiset.map RCLike.re at hm'
    simpa [Function.comp_def, RCLike.ofReal_re] using hm'
  have hsum : (Finset.univ.val.map fun i => hρ.isHermitian.eigenvalues i *
        log (hρ.isHermitian.eigenvalues i)).sum =
      (Finset.univ.val.map fun i => (ρ i i).re * log ((ρ i i).re)).sum := by
    have hmap := congrArg (Multiset.map fun x : ℝ => x * log x) hmR
    simpa [Multiset.map_map, Function.comp_def] using congrArg Multiset.sum hmap
  have hfin : ∑ i, hρ.isHermitian.eigenvalues i * log (hρ.isHermitian.eigenvalues i) =
      ∑ i, (ρ i i).re * log ((ρ i i).re) := hsum
  unfold shannon
  rw [hfin]

/-- **The diagonal bound.** The von Neumann entropy is at most the Shannon
entropy of the diagonal entries. `k` is positive. Conjugating by a unitary
reads the diagonal in any orthonormal basis. -/
theorem vonNeumann_le_diag (k : ℝ) (hk : 0 < k) {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) :
    vonNeumann k ρ ≤ shannon k (fun i => (ρ i i).re) := by
  set u := hρ.isHermitian.eigenvectorUnitary
  set lam : n → ℝ := hρ.isHermitian.eigenvalues
  set d : n → ℝ := fun i => (ρ i i).re
  set w : n → n → ℝ := fun i a => Complex.normSq ((u : Matrix n n ℂ) i a)
  have hlam : ∀ a, 0 ≤ lam a := fun a => hρ.eigenvalues_nonneg a
  have hrow : ∀ i, ∑ a, w i a = 1 := fun i => unitary_row_normSq u i
  have hcol : ∀ a, ∑ i, w i a = 1 := fun a => unitary_col_normSq u a
  have hd : ∀ i, d i = ∑ a, w i a * lam a := by
    intro i
    dsimp only [d]
    rw [diag_re_of_eigen hρ i]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [w, lam, u]
    rw [mul_comm]
  have hrowLe : ∀ i, d i * log (d i) ≤ ∑ a, w i a * (lam a * log (lam a)) := by
    intro i
    rw [hd i]
    exact mul_log_jensen (w i) lam (fun a => Complex.normSq_nonneg _) hlam (hrow i)
  have hcollapse : ∑ i, ∑ a, w i a * (lam a * log (lam a)) =
      ∑ a, lam a * log (lam a) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_mul, hcol a, one_mul]
  have hsumLe : ∑ i, d i * log (d i) ≤ ∑ a, lam a * log (lam a) := by
    calc
      ∑ i, d i * log (d i) ≤ ∑ i, ∑ a, w i a * (lam a * log (lam a)) :=
        Finset.sum_le_sum fun i _ => hrowLe i
      _ = ∑ a, lam a * log (lam a) := hcollapse
  have hneg : -k ≤ 0 := neg_nonpos.mpr hk.le
  rw [vonNeumann_eq_shannon k hρ]
  unfold shannon
  calc
    -k * ∑ a, lam a * log (lam a) ≤ -k * ∑ i, d i * log (d i) :=
      mul_le_mul_of_nonpos_left hsumLe hneg
    _ = -k * ∑ i, (ρ i i).re * log ((ρ i i).re) := by simp [d]

/-- **Equality in the diagonal bound.** The entropies agree exactly when `ρ`
is diagonal. `k` is positive. -/
theorem vonNeumann_eq_diag_iff (k : ℝ) (hk : 0 < k) {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) :
    vonNeumann k ρ = shannon k (fun i => (ρ i i).re) ↔
      ρ = diagonal (fun i => ρ i i) := by
  constructor
  · intro hS
    set u := hρ.isHermitian.eigenvectorUnitary
    set U : Matrix n n ℂ := (u : Matrix n n ℂ)
    set lam : n → ℝ := hρ.isHermitian.eigenvalues
    set d : n → ℝ := fun i => (ρ i i).re
    set w : n → n → ℝ := fun i a => Complex.normSq (U i a)
    have hlam : ∀ a, 0 ≤ lam a := fun a => hρ.eigenvalues_nonneg a
    have hrow : ∀ i, ∑ a, w i a = 1 := fun i => unitary_row_normSq u i
    have hcol : ∀ a, ∑ i, w i a = 1 := fun a => unitary_col_normSq u a
    have hd : ∀ i, d i = ∑ a, w i a * lam a := by
      intro i
      dsimp only [d]
      rw [diag_re_of_eigen hρ i]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [w, lam, U, u]
      rw [mul_comm]
    have hsums : ∑ i, d i * log (d i) = ∑ a, lam a * log (lam a) := by
      have hent : shannon k lam = shannon k d := by
        rw [← vonNeumann_eq_shannon k hρ, hS]
      unfold shannon at hent
      exact (mul_left_cancel₀ (neg_ne_zero.mpr hk.ne') hent).symm
    have hcollapse : ∑ i, ∑ a, w i a * (lam a * log (lam a)) =
        ∑ a, lam a * log (lam a) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_mul, hcol a, one_mul]
    have hrowLe : ∀ i, d i * log (d i) ≤
        ∑ a, w i a * (lam a * log (lam a)) := by
      intro i
      rw [hd i]
      exact mul_log_jensen (w i) lam (fun a => Complex.normSq_nonneg _) hlam
        (hrow i)
    have hgap0 : ∀ i, 0 ≤ ∑ a, w i a * (lam a * log (lam a)) - d i * log (d i) :=
      fun i => sub_nonneg.mpr (hrowLe i)
    have hgapSum : ∑ i, (∑ a, w i a * (lam a * log (lam a)) -
        d i * log (d i)) = 0 := by
      rw [Finset.sum_sub_distrib, hcollapse, hsums, sub_self]
    have hzero : ∀ i, ∑ a, w i a * (lam a * log (lam a)) = d i * log (d i) := by
      intro i
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hgap0 i)).mp
        hgapSum i (Finset.mem_univ _)
      linarith
    have hconst : ∀ i a, w i a ≠ 0 → lam a = d i := by
      intro i a ha
      obtain ⟨b, hb⟩ : ∃ b, w i b ≠ 0 := by
        by_contra hnone
        push Not at hnone
        have hzeroW : ∑ c, w i c = 0 := Finset.sum_eq_zero fun c _ => hnone c
        exact one_ne_zero ((hrow i).symm.trans hzeroW)
      have hsame : lam a = lam b := mul_log_jensen_eq (w i) lam
        (fun c => Complex.normSq_nonneg _) hlam (hrow i)
        (by rw [← hd i]; exact (hzero i).symm) ha hb
      have hdval : d i = lam b := by
        rw [hd i]
        have hreplace : ∑ c, w i c * lam c = ∑ c, w i c * lam b := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rcases eq_or_ne (w i c) 0 with hc | hc
          · simp [hc]
          · rw [mul_log_jensen_eq (w i) lam (fun t => Complex.normSq_nonneg _)
              hlam (hrow i) (by rw [← hd i]; exact (hzero i).symm) hc hb]
        rw [hreplace, ← Finset.sum_mul, hrow i, one_mul]
      rw [hsame, hdval]
    have hcoe : ∀ i, ρ i i = RCLike.ofReal (d i) := by
      intro i
      simpa [d] using hermitian_diag_coe hρ.isHermitian i
    ext i j
    have hunit : ∑ a, U i a * star (U j a) = (1 : Matrix n n ℂ) i j := by
      have hmat : U * star U = 1 := Unitary.coe_mul_star_self u
      simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using
        congr_fun (congr_fun hmat i) j
    have hterm : ∀ a, U i a * RCLike.ofReal (lam a) * star (U j a) =
        RCLike.ofReal (d i) * (U i a * star (U j a)) := by
      intro a
      rcases eq_or_ne (w i a) 0 with ha | ha
      · have hU0 : U i a = 0 := (Complex.normSq_eq_zero).mp (by simpa [w] using ha)
        simp [hU0]
      · rw [hconst i a (by simpa [w] using ha)]
        ring
    have hρij : ρ i j = ∑ a, U i a * RCLike.ofReal (lam a) * star (U j a) := by
      simpa only [U, u, lam] using eigen_entry hρ i j
    have hentry : ρ i j = RCLike.ofReal (d i) * (1 : Matrix n n ℂ) i j := by
      rw [hρij]
      refine (Finset.sum_congr rfl fun a _ => hterm a).trans ?_
      rw [← Finset.mul_sum, hunit]
    rw [hentry]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, mul_one]
      exact (hcoe i).symm
    · calc
        RCLike.ofReal (d i) * (1 : Matrix n n ℂ) i j
            = RCLike.ofReal (d i) * 0 :=
          congrArg (fun z => RCLike.ofReal (d i) * z) (Matrix.one_apply_ne hij)
        _ = 0 := mul_zero _
        _ = (diagonal fun k => ρ k k) i j :=
          (Matrix.diagonal_apply_ne (fun k => ρ k k) hij).symm
  · intro hdiag
    rw [vonNeumann_eq_shannon k hρ, shannon_eigen_eq_diag k hρ hdiag]

/-- **The diagonal bound in a chosen basis.** The columns of `U` are the
orthonormal basis. `k` is positive. -/
theorem vonNeumann_le_diag_basis (k : ℝ) (hk : 0 < k) {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (U : Matrix.unitaryGroup n ℂ) :
    vonNeumann k ρ ≤ shannon k (fun i =>
      ((star (U : Matrix n n ℂ) * ρ * U) i i).re) := by
  set σ : Matrix n n ℂ := star (U : Matrix n n ℂ) * ρ * U
  have hUnit : IsUnit (star (U : Matrix n n ℂ)) := (Unitary.toUnits (star U)).isUnit
  have hσ : σ.PosSemidef := by
    simpa [σ, Unitary.coe_star, star_star] using
      (hUnit.posSemidef_star_right_conjugate_iff.mpr hρ :
        (star (U : Matrix n n ℂ) * ρ * star (star (U : Matrix n n ℂ))).PosSemidef)
  have hS : vonNeumann k σ = vonNeumann k ρ := by
    simpa [σ, Unitary.coe_star, star_star] using vonNeumann_unitary k hρ (star U)
  calc
    vonNeumann k ρ = vonNeumann k σ := hS.symm
    _ ≤ shannon k (fun i => (σ i i).re) := vonNeumann_le_diag k hk hσ
    _ = shannon k (fun i => ((star (U : Matrix n n ℂ) * ρ * U) i i).re) := by
      simp [σ]

/-- **Equality in a chosen basis.** The bound is an equality exactly when `ρ`
is diagonal in the basis given by the columns of `U`. -/
theorem vonNeumann_eq_diag_basis_iff (k : ℝ) (hk : 0 < k) {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (U : Matrix.unitaryGroup n ℂ) :
    vonNeumann k ρ = shannon k (fun i =>
      ((star (U : Matrix n n ℂ) * ρ * U) i i).re) ↔
      star (U : Matrix n n ℂ) * ρ * U =
        diagonal (fun i => (star (U : Matrix n n ℂ) * ρ * U) i i) := by
  set σ : Matrix n n ℂ := star (U : Matrix n n ℂ) * ρ * U
  have hUnit : IsUnit (star (U : Matrix n n ℂ)) := (Unitary.toUnits (star U)).isUnit
  have hσ : σ.PosSemidef := by
    simpa [σ, Unitary.coe_star, star_star] using
      (hUnit.posSemidef_star_right_conjugate_iff.mpr hρ :
        (star (U : Matrix n n ℂ) * ρ * star (star (U : Matrix n n ℂ))).PosSemidef)
  have hS : vonNeumann k σ = vonNeumann k ρ := by
    simpa [σ, Unitary.coe_star, star_star] using vonNeumann_unitary k hρ (star U)
  rw [← hS]
  simpa [σ] using vonNeumann_eq_diag_iff k hk hσ

end Diagonal

section Quantum

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

open Theory.Composite
open scoped Kronecker

/-- The eigenvalues of a positive matrix sum to the real part of its trace. -/
private theorem eigenvalue_sum {p : Type*} [Fintype p] [DecidableEq p]
    {α : Matrix p p ℂ} (hα : α.PosSemidef) :
    ∑ i, hα.isHermitian.eigenvalues i = (α.trace).re := by
  set U : Matrix p p ℂ := (hα.isHermitian.eigenvectorUnitary : Matrix p p ℂ)
  set lam : p → ℝ := hα.isHermitian.eigenvalues
  have hU : star U * U = 1 :=
    Unitary.coe_star_mul_self hα.isHermitian.eigenvectorUnitary
  have hspec : α = U * diagonal (RCLike.ofReal ∘ lam) * star U := by
    simpa only [U, lam, Unitary.conjStarAlgAut_apply, Unitary.coe_star] using
      hα.isHermitian.spectral_theorem
  rw [hspec, Matrix.trace_mul_cycle, hU, one_mul, Matrix.trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply]
  rfl

/-- Subadditivity for a state on a product, together with the equality case.
`ρA = ptraceB ρ` is Alice's reduced state and `ρB = ptraceA ρ` is Bob's. -/
private theorem vonNeumann_subadd_spec (k : ℝ) (hk : 0 < k)
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    vonNeumann k ρ ≤ vonNeumann k (ptraceB ρ) + vonNeumann k (ptraceA ρ) ∧
      (vonNeumann k ρ = vonNeumann k (ptraceB ρ) + vonNeumann k (ptraceA ρ) ↔
        ρ = ptraceB ρ ⊗ₖ ptraceA ρ) := by
  set ρA : Matrix m m ℂ := ptraceB ρ
  set ρB : Matrix n n ℂ := ptraceA ρ
  have hA : ρA.PosSemidef := ptraceB_posSemidef hρ
  have hB : ρB.PosSemidef := ptraceA_posSemidef hρ
  set UA := hA.isHermitian.eigenvectorUnitary
  set UB := hB.isHermitian.eigenvectorUnitary
  set MA : Matrix m m ℂ := (UA : Matrix m m ℂ)
  set MB : Matrix n n ℂ := (UB : Matrix n n ℂ)
  set lamA : m → ℝ := hA.isHermitian.eigenvalues
  set lamB : n → ℝ := hB.isHermitian.eigenvalues
  set DA : Matrix m m ℂ := diagonal (RCLike.ofReal ∘ lamA)
  set DB : Matrix n n ℂ := diagonal (RCLike.ofReal ∘ lamB)
  set V : Matrix (m × n) (m × n) ℂ := MA ⊗ₖ MB
  set σ : Matrix (m × n) (m × n) ℂ := star V * ρ * V
  have hMA : MA * star MA = 1 := Unitary.coe_mul_star_self UA
  have hMA' : star MA * MA = 1 := Unitary.coe_star_mul_self UA
  have hMB : MB * star MB = 1 := Unitary.coe_mul_star_self UB
  have hMB' : star MB * MB = 1 := Unitary.coe_star_mul_self UB
  have hstarV : star V = star MA ⊗ₖ star MB := by
    dsimp only [V]
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose]
  have hVmul : V * star V = 1 := by
    rw [hstarV]
    dsimp only [V]
    rw [← Matrix.mul_kronecker_mul, hMA, hMB, Matrix.one_kronecker_one]
  have hVmul' : star V * V = 1 := by
    rw [hstarV]
    dsimp only [V]
    rw [← Matrix.mul_kronecker_mul, hMA', hMB', Matrix.one_kronecker_one]
  let W : Matrix.unitaryGroup (m × n) ℂ := ⟨V, hVmul', hVmul⟩
  have hUnit : IsUnit (W : Matrix (m × n) (m × n) ℂ) := Unitary.isUnit_coe
  have hσ : σ.PosSemidef := by
    simpa [σ, W] using
      (hUnit.posSemidef_star_left_conjugate_iff.mpr hρ :
        (star (W : Matrix (m × n) (m × n) ℂ) * ρ * W).PosSemidef)
  have hS : vonNeumann k σ = vonNeumann k ρ := by
    simpa [σ, W, Unitary.coe_star, star_star] using vonNeumann_unitary k hρ (star W)
  have hDA : star MA * ρA * MA = DA := by
    have hspec := hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    simp only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] at hspec
    simpa only [MA, ρA, lamA, DA] using hspec
  have hDB : star MB * ρB * MB = DB := by
    have hspec := hB.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    simp only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] at hspec
    simpa only [MB, ρB, lamB, DB] using hspec
  have hρA : ρA = MA * DA * star MA := by
    have hspec := hA.isHermitian.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply] at hspec
    simpa only [MA, ρA, lamA, DA] using hspec
  have hρB : ρB = MB * DB * star MB := by
    have hspec := hB.isHermitian.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply] at hspec
    simpa only [MB, ρB, lamB, DB] using hspec
  have hσA : ptraceB σ = star MA * ρA * MA := by
    dsimp only [σ, V, ρA]
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose]
    exact ptraceB_conj MA MB hMB ρ
  have hσB : ptraceA σ = star MB * ρB * MB := by
    dsimp only [σ, V, ρB]
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose]
    exact ptraceA_conj MA MB hMA ρ
  have hptrA : ptraceB σ = DA := hσA.trans hDA
  have hptrB : ptraceA σ = DB := hσB.trans hDB
  set d : m × n → ℝ := fun t => (σ t t).re
  have hsumσA : ∀ i, ∑ j, σ (i, j) (i, j) = RCLike.ofReal (lamA i) := by
    intro i
    have hpt : ptraceB σ i i = ∑ j, σ (i, j) (i, j) := ptraceB_apply _ _ _
    have hdi : DA i i = RCLike.ofReal (lamA i) := by
      dsimp only [DA]
      rw [Matrix.diagonal_apply_eq, Function.comp_apply]
    have hEq : ptraceB σ i i = DA i i := congr_fun (congr_fun hptrA i) i
    rw [← hpt, hEq, hdi]
  have hsumσB : ∀ j, ∑ i, σ (i, j) (i, j) = RCLike.ofReal (lamB j) := by
    intro j
    have hpt : ptraceA σ j j = ∑ i, σ (i, j) (i, j) := ptraceA_apply _ _ _
    have hdi : DB j j = RCLike.ofReal (lamB j) := by
      dsimp only [DB]
      rw [Matrix.diagonal_apply_eq, Function.comp_apply]
    have hEq : ptraceA σ j j = DB j j := congr_fun (congr_fun hptrB j) j
    rw [← hpt, hEq, hdi]
  have hmargA : ∀ i, ∑ j, d (i, j) = lamA i := by
    intro i
    have hre : ∑ j, d (i, j) = Complex.re (∑ j, σ (i, j) (i, j)) := by
      simp only [d, ← Complex.re_sum]
    rw [hre, hsumσA i, ← RCLike.re_eq_complex_re]
    exact RCLike.ofReal_re (lamA i)
  have hmargB : ∀ j, ∑ i, d (i, j) = lamB j := by
    intro j
    have hre : ∑ i, d (i, j) = Complex.re (∑ i, σ (i, j) (i, j)) := by
      simp only [d, ← Complex.re_sum]
    rw [hre, hsumσB j, ← RCLike.re_eq_complex_re]
    exact RCLike.ofReal_re (lamB j)
  have hd0 : ∀ t, 0 ≤ d t := by
    intro t
    exact (RCLike.nonneg_iff.mp (hσ.diag_nonneg (i := t))).1
  have htrσ : σ.trace = ρ.trace := by
    dsimp only [σ]
    rw [Matrix.trace_mul_cycle, hVmul, one_mul]
  have hdsum : ∑ t, d t = 1 := by
    calc
      ∑ t, d t = ∑ t, (σ t t).re := by simp [d]
      _ = (∑ t, σ t t).re := by rw [← Complex.re_sum]
      _ = (σ.trace).re := by simp [Matrix.trace, Matrix.diag_apply]
      _ = (ρ.trace).re := by rw [htrσ]
      _ = 1 := by rw [htr]; exact Complex.one_re
  have hsumLamA : ∑ i, lamA i = 1 := by
    have htrA : ρA.trace = 1 := by
      dsimp only [ρA]
      rw [ptraceB_trace, htr]
    dsimp only [lamA]
    rw [eigenvalue_sum hA, htrA]
    exact Complex.one_re
  have hsumLamB : ∑ j, lamB j = 1 := by
    have htrB : ρB.trace = 1 := by
      dsimp only [ρB]
      rw [ptraceA_trace, htr]
    dsimp only [lamB]
    rw [eigenvalue_sum hB, htrB]
    exact Complex.one_re
  have hdiagLe : vonNeumann k σ ≤ shannon k d := vonNeumann_le_diag k hk hσ
  have hSA : vonNeumann k ρA = shannon k lamA := by
    simpa [ρA, lamA] using vonNeumann_eq_shannon k hA
  have hSB : vonNeumann k ρB = shannon k lamB := by
    simpa [ρB, lamB] using vonNeumann_eq_shannon k hB
  have hclass : shannon k d ≤ shannon k lamA + shannon k lamB := by
    have hsub := shannon_subadd k hk d hd0 hdsum
    rw [funext hmargA, funext hmargB] at hsub
    exact hsub
  have hineq : vonNeumann k ρ ≤ vonNeumann k ρA + vonNeumann k ρB := by
    calc
      vonNeumann k ρ = vonNeumann k σ := hS.symm
      _ ≤ shannon k d := hdiagLe
      _ ≤ shannon k lamA + shannon k lamB := hclass
      _ = vonNeumann k ρA + vonNeumann k ρB := by rw [← hSA, ← hSB]
  refine ⟨by simpa [ρA, ρB] using hineq, ?_⟩
  constructor
  · intro hEq
    have htot : vonNeumann k σ = vonNeumann k ρA + vonNeumann k ρB := by
      rw [hS, hEq, hSA, hSB]
    have hBd : shannon k d = shannon k lamA + shannon k lamB := by
      apply le_antisymm hclass
      calc
        shannon k lamA + shannon k lamB =
            vonNeumann k ρA + vonNeumann k ρB := by rw [hSA, hSB]
        _ = vonNeumann k σ := htot.symm
        _ ≤ shannon k d := hdiagLe
    have hAd : vonNeumann k σ = shannon k d := by
      calc
        vonNeumann k σ = vonNeumann k ρA + vonNeumann k ρB := htot
        _ = shannon k lamA + shannon k lamB := by rw [hSA, hSB]
        _ = shannon k d := hBd.symm
    have hShannonEq : shannon k d =
        shannon k (fun i => ∑ j, d (i, j)) +
          shannon k (fun j => ∑ i, d (i, j)) := by
      rw [funext hmargA, funext hmargB]
      exact hBd
    have hcell : ∀ i j, d (i, j) = lamA i * lamB j := by
      intro i j
      rw [← hmargA i, ← hmargB j]
      exact (shannon_subadd_eq_iff k hk d hd0 hdsum).mp hShannonEq i j
    have hdiagσ : σ = diagonal fun t => σ t t :=
      (vonNeumann_eq_diag_iff k hk hσ).mp hAd
    have hσdiag : σ = diagonal fun t =>
        (RCLike.ofReal ∘ lamA) t.1 * (RCLike.ofReal ∘ lamB) t.2 := by
      rw [hdiagσ]
      ext t t'
      by_cases htt : t = t'
      · subst htt
        rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
          hermitian_diag_coe hσ.isHermitian t]
        have hre : (σ t t).re = lamA t.1 * lamB t.2 := by
          have hc := hcell t.1 t.2
          simp only [d, Prod.mk.eta] at hc
          exact hc
        rw [hre, RCLike.ofReal_mul, Function.comp_apply, Function.comp_apply]
      · exact (Matrix.diagonal_apply_ne (fun s => σ s s) htt).trans
          (Matrix.diagonal_apply_ne _ htt).symm
    have hσeq : σ = DA ⊗ₖ DB := by
      rw [hσdiag, ← Matrix.diagonal_kronecker_diagonal]
    have hback : V * σ * star V = ρ := by
      dsimp only [σ]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hVmul, one_mul, Matrix.mul_assoc,
        hVmul, mul_one]
    have hfactor : V * (DA ⊗ₖ DB) * (star MA ⊗ₖ star MB) = ρA ⊗ₖ ρB := by
      dsimp only [V]
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← hρA, ← hρB]
    calc
      ρ = V * σ * star V := hback.symm
      _ = V * (DA ⊗ₖ DB) * (star MA ⊗ₖ star MB) := by
        rw [hσeq, hstarV]
      _ = ρA ⊗ₖ ρB := hfactor
      _ = ptraceB ρ ⊗ₖ ptraceA ρ := by simp [ρA, ρB]
  · intro hfactor
    have hσprod : σ = DA ⊗ₖ DB := by
      have hcalc : star V * (ρA ⊗ₖ ρB) * V = DA ⊗ₖ DB := by
        rw [hstarV]
        dsimp only [V]
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hDA, hDB]
      dsimp only [σ]
      rw [hfactor]
      exact hcalc
    have hposD : (DA ⊗ₖ DB).PosSemidef := by simpa [hσprod] using hσ
    have hself : DA ⊗ₖ DB = diagonal fun t => (DA ⊗ₖ DB) t t := by
      rw [Matrix.diagonal_kronecker_diagonal]
      ext t t'
      by_cases htt : t = t'
      · subst htt
        rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
      · exact (Matrix.diagonal_apply_ne _ htt).trans
          (Matrix.diagonal_apply_ne _ htt).symm
    have hre : ∀ t, ((DA ⊗ₖ DB) t t).re = lamA t.1 * lamB t.2 := by
      intro t
      rw [Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_apply_eq,
        Function.comp_apply, Function.comp_apply, ← RCLike.ofReal_mul]
      rfl
    have hlam0A : ∀ i, 0 ≤ lamA i := fun i => hA.eigenvalues_nonneg i
    have hlam0B : ∀ j, 0 ≤ lamB j := fun j => hB.eigenvalues_nonneg j
    calc
      vonNeumann k ρ = vonNeumann k σ := hS.symm
      _ = vonNeumann k (DA ⊗ₖ DB) := by rw [hσprod]
      _ = shannon k (fun t => ((DA ⊗ₖ DB) t t).re) := by
        rw [vonNeumann_eq_shannon k hposD, shannon_eigen_eq_diag k hposD hself]
      _ = shannon k (fun t : m × n => lamA t.1 * lamB t.2) := by
        rw [funext hre]
      _ = shannon k lamA + shannon k lamB := by
        exact shannon_mul (a := lamA) (b := lamB) k hlam0A hlam0B hsumLamA
          hsumLamB
      _ = vonNeumann k ρA + vonNeumann k ρB := by rw [hSA, hSB]
      _ = vonNeumann k (ptraceB ρ) + vonNeumann k (ptraceA ρ) := by simp [ρA, ρB]

/-- **Subadditivity of von Neumann entropy.** For a state on a finite product,
`S(ρ) ≤ S(ρA) + S(ρB)`. `ρA` is `ptraceB ρ` and `ρB` is `ptraceA ρ`. `k` is
positive. Zero eigenvalues are included. -/
theorem vonNeumann_subadd (k : ℝ) (hk : 0 < k)
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    vonNeumann k ρ ≤ vonNeumann k (ptraceB ρ) + vonNeumann k (ptraceA ρ) :=
  (vonNeumann_subadd_spec k hk hρ htr).1

/-- **Equality in subadditivity.** The gap vanishes exactly when the state is
the product of its reduced states. `k` is positive. -/
theorem vonNeumann_subadd_eq_iff (k : ℝ) (hk : 0 < k)
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    vonNeumann k ρ = vonNeumann k (ptraceB ρ) + vonNeumann k (ptraceA ρ) ↔
      ρ = ptraceB ρ ⊗ₖ ptraceA ρ :=
  (vonNeumann_subadd_spec k hk hρ htr).2

/-- `star v ⬝ᵥ v = 2` for the unnormalized singlet vector. -/
private theorem singletVec_normSq : star Locc.singletVec ⬝ᵥ Locc.singletVec = 2 := by
  have h00 : (star Locc.singletVec) (0, 0) * Locc.singletVec (0, 0) = 0 := by
    simp [Pi.star_apply, Locc.singletVec_00, star_zero, mul_zero]
  have h01 : (star Locc.singletVec) (0, 1) * Locc.singletVec (0, 1) = 1 := by
    simp [Pi.star_apply, Locc.singletVec_01, star_one, mul_one]
  have h10 : (star Locc.singletVec) (1, 0) * Locc.singletVec (1, 0) = 1 := by
    simp [Pi.star_apply, Locc.singletVec_10, star_neg, star_one, mul_one]
  have h11 : (star Locc.singletVec) (1, 1) * Locc.singletVec (1, 1) = 0 := by
    simp [Pi.star_apply, Locc.singletVec_11, star_zero, mul_zero]
  rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
    h00, h01, Fin.sum_univ_two, h10, h11]
  norm_num

/-- The singlet is the projector onto `01 - 10`. -/
private theorem singlet_idem : Locc.singlet * Locc.singlet = Locc.singlet := by
  set v : Fin 2 × Fin 2 → ℂ := Locc.singletVec
  set c : ℂ := ((1 / 2 : ℝ) : ℂ)
  have hP : Matrix.vecMulVec v (star v) * Matrix.vecMulVec v (star v) =
      (2 : ℂ) • Matrix.vecMulVec v (star v) := by
    rw [Matrix.vecMulVec_mul_vecMulVec, singletVec_normSq, Matrix.vecMulVec_smul]
  have hc : c * c * 2 = c := by norm_num [c]
  unfold Locc.singlet
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP, smul_smul, hc]

/-- Half the identity on one qubit has entropy `k log 2`. -/
private theorem half_id_entropy (k : ℝ) :
    vonNeumann k (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = k * log 2 := by
  set M : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℝ) : ℂ) • 1
  have hM : M.PosSemidef :=
    Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by norm_num))
  have hform : M = diagonal fun _ : Fin 2 => ((1 / 2 : ℝ) : ℂ) := by
    dsimp only [M]
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    congr
    funext i
    simp [Pi.smul_apply]
  have hpos : (diagonal fun _ : Fin 2 => ((1 / 2 : ℝ) : ℂ)).PosSemidef := by
    rw [← hform]
    exact hM
  have hself : diagonal (fun _ : Fin 2 => ((1 / 2 : ℝ) : ℂ)) =
      diagonal fun i => (diagonal (fun _ : Fin 2 => ((1 / 2 : ℝ) : ℂ))) i i := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    · exact (Matrix.diagonal_apply_ne _ hij).trans
        (Matrix.diagonal_apply_ne _ hij).symm
  rw [hform, vonNeumann_eq_shannon k hpos, shannon_eigen_eq_diag k hpos hself]
  have hre : ∀ i, ((diagonal fun _ : Fin 2 => ((1 / 2 : ℝ) : ℂ)) i i).re =
      1 / (Fintype.card (Fin 2) : ℝ) := by
    intro i
    rw [Matrix.diagonal_apply_eq, Fintype.card_fin]
    rfl
  rw [funext hre]
  exact uniform_entropy k (by simp [Fintype.card_fin])

private theorem singlet_ptraceA_half :
    ptraceA Locc.singlet = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext j j'
  simp only [ptraceA_apply, Locc.singlet_apply, Matrix.smul_apply, Matrix.one_apply,
    Fin.sum_univ_two]
  fin_cases j <;> fin_cases j' <;>
    simp [Locc.singletVec_00, Locc.singletVec_01, Locc.singletVec_10, Locc.singletVec_11,
      star_zero, star_one, star_neg]

private theorem singlet_ptraceB_half :
    ptraceB Locc.singlet = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i i'
  simp only [ptraceB_apply, Locc.singlet_apply, Matrix.smul_apply, Matrix.one_apply,
    Fin.sum_univ_two]
  fin_cases i <;> fin_cases i' <;>
    simp [Locc.singletVec_00, Locc.singletVec_01, Locc.singletVec_10, Locc.singletVec_11,
      star_zero, star_one, star_neg]

/-- **The singlet has entropy zero.** It is the projector on `01 - 10`, so its
eigenvalues are `0` and `1`, and both give `λ log λ = 0`. -/
theorem singlet_entropy (k : ℝ) : vonNeumann k Locc.singlet = 0 := by
  have hρ : Locc.singlet.PosSemidef := Locc.singlet_posSemidef
  have hsub : spectrum ℂ Locc.singlet ⊆ {(0 : ℂ), 1} :=
    IsIdempotentElem.spectrum_subset ℂ singlet_idem
  rw [vonNeumann_eq_shannon k hρ]
  have hzero : ∀ i, hρ.isHermitian.eigenvalues i *
      log (hρ.isHermitian.eigenvalues i) = 0 := by
    intro i
    have hmem : (hρ.isHermitian.eigenvalues i : ℂ) ∈ spectrum ℂ Locc.singlet := by
      rw [hρ.isHermitian.spectrum_eq_image_range]
      exact ⟨hρ.isHermitian.eigenvalues i, ⟨i, rfl⟩, rfl⟩
    have h01 : (hρ.isHermitian.eigenvalues i : ℂ) = 0 ∨
        (hρ.isHermitian.eigenvalues i : ℂ) = 1 := by
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hsub hmem
    rcases h01 with h | h
    · have h0 : hρ.isHermitian.eigenvalues i = 0 := congrArg RCLike.re h
      rw [h0, zero_mul]
    · have h1 : hρ.isHermitian.eigenvalues i = 1 := by
        have hr := congrArg Complex.re h
        rw [Complex.ofReal_re, Complex.one_re] at hr
        exact hr
      rw [h1, log_one, mul_zero]
  unfold shannon
  rw [Finset.sum_congr rfl (fun i _ => hzero i), Finset.sum_const_zero, mul_zero]

/-- **Each half of the singlet has entropy `k log 2`.** Both reduced states are
half the identity on one qubit. -/
theorem singlet_reduced_entropy (k : ℝ) :
    vonNeumann k (ptraceB Locc.singlet) = k * log 2 ∧
      vonNeumann k (ptraceA Locc.singlet) = k * log 2 := by
  constructor
  · rw [singlet_ptraceB_half]
    exact half_id_entropy k
  · rw [singlet_ptraceA_half]
    exact half_id_entropy k

end Quantum

end Theory.Shannon
end

/- math/StrongSubadditivity.lean -/
section
/-!
# Strong subadditivity of von Neumann entropy

For each 0 < t < 1, maximize a quadratic function of a complex matrix X.
In the eigenbases of ρ and I ⊗ ρB, the entries of X can be chosen independently.
Completing a square gives the maximum. Integrating it after division by t
recovers the difference S(B) - S(AB) up to the entropy scale k.

For eigenvalues p of ρ and q of ρB, the integral uses the logarithmic
difference log p - log q with weight p times a squared overlap. The marginal
trace identity shows that this weight vanishes whenever p or q is zero.

Every X on AB gives X ⊗ I on ABC with the same quadratic value.
Comparing the two maxima gives S(B) - S(AB) ≤ S(BC) - S(ABC).
-/

namespace Theory.StrongSubadditivity

open Matrix Real Composite Shannon MeasureTheory Set
open scoped Kronecker ComplexOrder

noncomputable section

private def denom (p q t : ℝ) := (1 - t) * p + t * q

def kernel (w p q t : ℝ) := w * (p - q) / denom p q t

private theorem denom_pos {p q t : ℝ} (hp : 0 < p) (hq : 0 < q) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < denom p q t := by
  unfold denom
  rcases ht.1.eq_or_lt with h|h
  · simp [← h, hp]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hp.le) (mul_pos h hq)

theorem kernel_integral {w p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : w ≠ 0 → p ≠ 0 ∧ q ≠ 0) :
    IntervalIntegrable (kernel w p q) volume 0 1 ∧
    (∫ t in (0 : ℝ)..1, kernel w p q t) = w * (log p - log q) := by
  by_cases hw : w = 0
  · have z : kernel w p q = fun _ => 0 := by ext; simp [kernel, hw]
    rw [z, hw]
    simp
  have hpos : ∀ t ∈ uIcc (0 : ℝ) 1, 0 < denom p q t := by
    rw [uIcc_of_le zero_le_one]
    exact fun t ht => denom_pos (lt_of_le_of_ne hp (h hw).1.symm)
      (lt_of_le_of_ne hq (h hw).2.symm) ht
  have hi : IntervalIntegrable (kernel w p q) volume 0 1 :=
    ContinuousOn.intervalIntegrable (continuousOn_const.div
      (by unfold denom; fun_prop) (fun t ht => (hpos t ht).ne'))
  refine ⟨hi, ?_⟩
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => -w * log (denom p q s)) (kernel w p q t) t := by
    intro t ht
    have d : HasDerivAt (denom p q) (q - p) t := by
      convert! (((hasDerivAt_id' t).const_sub 1).mul_const p).add
        ((hasDerivAt_id' t).mul_const q) using 1
      ring
    convert! ((d.log (hpos t ht).ne').const_mul (-w)) using 1
    unfold kernel
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp [denom]
  ring

private def score (p q t : ℝ) (u z : ℂ) :=
  2 * p * (z * star u).re - p * Complex.normSq u - denom p q t * Complex.normSq z

private theorem best_score {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : t ∈ Ioo (0 : ℝ) 1)
    (u z : ℂ) :
    score p q t u z ≤ t * kernel (p * Complex.normSq u) p q t ∧
    score p q t u ((↑(p / denom p q t) : ℂ) * u) =
      t * kernel (p * Complex.normSq u) p q t := by
  by_cases h : 0 < denom p q t
  · have key (x : ℂ) :
        score p q t u x * denom p q t +
          Complex.normSq ((denom p q t : ℂ) * x - (p : ℂ) * u) =
          t * (p * Complex.normSq u * (p - q)) := by
      simp only [score, Complex.normSq_apply, Complex.star_def, Complex.mul_re,
        Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, denom]
      ring
    unfold kernel
    rw [← mul_div_assoc, le_div_iff₀ h, eq_div_iff h.ne']
    constructor
    · rw [← key z]
      exact le_add_of_nonneg_right (Complex.normSq_nonneg _)
    · have hz : (denom p q t : ℂ) * ((↑(p / denom p q t) : ℂ) * u) = (p : ℂ) * u := by
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ h.ne']
      simpa only [hz, sub_self, map_zero, add_zero] using key ((↑(p / denom p q t) : ℂ) * u)
  · have ha := mul_nonneg (sub_nonneg.mpr ht.2.le) hp
    have hb := mul_nonneg ht.1.le hq
    unfold denom at h
    have hp0 : p = 0 := by
      by_contra hn
      exact h (add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr ht.2) (lt_of_le_of_ne hp (Ne.symm hn))) hb)
    have hq0 : q = 0 := by
      by_contra hn
      exact h (add_pos_of_nonneg_of_pos ha (mul_pos ht.1 (lt_of_le_of_ne hq (Ne.symm hn))))
    simp [score, kernel, denom, hp0, hq0]

variable {N A B C : Type*} [Fintype N] [DecidableEq N] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

def diagR (p : N → ℝ) : Matrix N N ℂ := diagonal (fun i => (p i : ℂ))

def rot (U V X : Matrix N N ℂ) := Uᴴ * X * V

private theorem trace_pair (U V X Y : Matrix N N ℂ) (hv : V * Vᴴ = 1) (p : N → ℝ) :
    ((U * diagR p * Uᴴ * (X * Yᴴ)).trace).re =
      ∑ i, ∑ j, p i * (rot U V X i j * star (rot U V Y i j)).re := by
  have eq : (U * diagR p * Uᴴ * (X * Yᴴ)).trace =
      (diagR p * (rot U V X * (rot U V Y)ᴴ)).trace := by
    simp only [rot, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [mul_assoc U (diagR p), mul_assoc U, trace_mul_comm U]
    simp only [mul_assoc, ← mul_assoc V Vᴴ, hv, one_mul]
  rw [eq, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, diagR, diagonal_mul]
  simp only [Matrix.mul_apply, conjTranspose_apply,
    Complex.re_ofReal_mul, Complex.re_sum, Finset.mul_sum]

/-- A quadratic function of the test matrix X. With σ = I ⊗ ρB, its maximum
divided by t integrates to the negative conditional entropy in natural units. -/
def quadraticTest (ρ σ : Matrix N N ℂ) (t : ℝ) (X : Matrix N N ℂ) :=
  2 * (ρ * X).trace.re - ρ.trace.re -
    ((1 - t) * (ρ * (X * Xᴴ)).trace.re + t * (σ * (Xᴴ * X)).trace.re)

private theorem test_eq (U V X : Matrix N N ℂ) (hu : U * Uᴴ = 1) (hv : V * Vᴴ = 1)
    (p q : N → ℝ) (t : ℝ) :
    quadraticTest (U * diagR p * Uᴴ) (V * diagR q * Vᴴ) t X =
      ∑ i, ∑ j, score (p i) (q j) t (rot U V 1 i j) (rot U V X i j) := by
  have a := trace_pair U V X 1 hv p
  have b := trace_pair U V 1 1 hv p
  have c := trace_pair U V X X hv p
  have d := trace_pair V U Xᴴ Xᴴ hu q
  have flip : rot V U Xᴴ = (rot U V X)ᴴ := by simp [rot, Matrix.mul_assoc]
  rw [flip, conjTranspose_conjTranspose, Finset.sum_comm] at d
  simp only [conjTranspose_one, Matrix.mul_one] at a b
  unfold quadraticTest
  rw [a, b, c, d]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [score, denom, conjTranspose_apply, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_conj]
  ring

def rate (p q : N → ℝ) (W : Matrix N N ℂ) (t : ℝ) :=
  ∑ i, ∑ j, kernel (p i * Complex.normSq (W i j)) (p i) (q j) t

theorem test_max (U V : Matrix N N ℂ) (hu : U * Uᴴ = 1) (hu' : Uᴴ * U = 1)
    (hv : V * Vᴴ = 1) (hv' : Vᴴ * V = 1) (p q : N → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    IsGreatest (Set.range (quadraticTest (U * diagR p * Uᴴ) (V * diagR q * Vᴴ) t))
      (t * rate p q (rot U V 1) t) := by
  unfold rate
  simp only [Finset.mul_sum]
  constructor
  · let Z : Matrix N N ℂ := Matrix.of fun i j =>
      (↑(p i / denom (p i) (q j) t) : ℂ) * rot U V 1 i j
    refine ⟨U * Z * Vᴴ, ?_⟩
    have inv : rot U V (U * Z * Vᴴ) = Z := by
      unfold rot
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu', Matrix.one_mul,
        Matrix.mul_assoc, hv', Matrix.mul_one]
    rw [test_eq U V _ hu hv, inv]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      (best_score (hp i) (hq j) ht (rot U V 1 i j) 0).2
  · rintro _ ⟨X, rfl⟩
    rw [test_eq U V _ hu hv]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      (best_score (hp i) (hq j) ht _ _).1

theorem trace_weights (U V : Matrix N N ℂ) (hv : V * Vᴴ = 1) (hv' : Vᴴ * V = 1)
    (p g : N → ℝ) :
    ((U * diagR p * Uᴴ * (V * diagR g * Vᴴ)).trace).re =
      ∑ i, ∑ j, p i * Complex.normSq (rot U V 1 i j) * g j := by
  have h := trace_pair U V (V * diagR g * Vᴴ) 1 hv p
  have e : rot U V (V * diagR g * Vᴴ) = rot U V 1 * diagR g := by
    simp only [rot, Matrix.mul_one, Matrix.mul_assoc, hv']
  rw [e, conjTranspose_one, Matrix.mul_one] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [diagR, Matrix.mul_diagonal, mul_right_comm, Complex.star_def, Complex.mul_conj,
    ← Complex.ofReal_mul, Complex.ofReal_re, mul_assoc]

theorem diag_trace (U : Matrix N N ℂ) (hu : Uᴴ * U = 1) (p g : N → ℝ) :
    (U * diagR p * Uᴴ * (U * diagR g * Uᴴ)).trace.re = ∑ i, p i * g i := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ Uᴴ U, hu, Matrix.mul_one,
    trace_mul_cycle, ← Matrix.mul_assoc Uᴴ U, hu, Matrix.one_mul]
  simp only [diagR, Matrix.trace, Complex.re_sum, diag_apply, diagonal_mul, diagonal_apply_eq,
    ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem lift_diag (U : Matrix B B ℂ) (p : B → ℝ) :
    let V := (1 : Matrix A A ℂ) ⊗ₖ U
    V * diagR (fun j => p j.2) * Vᴴ = (1 : Matrix A A ℂ) ⊗ₖ (U * diagR p * Uᴴ) := by
  have d : diagR (fun j : A × B => p j.2) = (1 : Matrix A A ℂ) ⊗ₖ diagR p := by
    rw [← Matrix.diagonal_one, diagR, diagR, Matrix.diagonal_kronecker_diagonal]
    simp only [one_mul]
  dsimp only
  rw [d, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]

private theorem column_weights (U : Matrix (A × B) (A × B) ℂ) (T : Matrix B B ℂ)
    (ht : T * Tᴴ = 1) (ht' : Tᴴ * T = 1) (p : A × B → ℝ) (q : B → ℝ)
    (h : ptraceA (U * diagR p * Uᴴ) = T * diagR q * Tᴴ) (g : B → ℝ) :
    let V := (1 : Matrix A A ℂ) ⊗ₖ T
    ∑ i, ∑ j, p i * Complex.normSq (rot U V 1 i j) * g j.2 = ∑ b, q b * g b := by
  intro V
  have hv : V * Vᴴ = 1 := by
    unfold V
    rw [conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, ht, Matrix.one_mul, one_kronecker_one]
  have hv' : Vᴴ * V = 1 := by
    unfold V
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ht',
      Matrix.one_mul, one_kronecker_one]
  rw [← trace_weights U V hv hv' p (fun j => g j.2), lift_diag, reduced_state,
    h, diag_trace T ht']

theorem row_weights (U V : Matrix N N ℂ) (hu : Uᴴ * U = 1) (hv : V * Vᴴ = 1)
    (p : N → ℝ) :
    ∑ i, ∑ j, p i * Complex.normSq (rot U V 1 i j) * log (p i) = ∑ i, p i * log (p i) := by
  have e : rot U V 1 * (rot U V 1)ᴴ = 1 := by
    simp only [rot, Matrix.mul_one, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc V Vᴴ, hv, Matrix.one_mul, hu]
  refine Finset.sum_congr rfl fun i _ => ?_
  have r := congrArg (fun M : Matrix N N ℂ => (M i i).re) e
  simp only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def, Complex.mul_conj,
    Complex.re_sum, Complex.ofReal_re, one_apply_eq, Complex.one_re] at r
  rw [← Finset.sum_mul, ← Finset.mul_sum, r, mul_one]

omit [DecidableEq A] [DecidableEq B] in
private theorem weight_support (W : Matrix (A × B) (A × B) ℂ) (p : A × B → ℝ) (q : B → ℝ)
    (hp : ∀ i, 0 ≤ p i)
    (col : ∀ g : B → ℝ, ∑ i, ∑ j, p i * Complex.normSq (W i j) * g j.2 = ∑ b, q b * g b)
    (i j : A × B) (h : p i * Complex.normSq (W i j) ≠ 0) : p i ≠ 0 ∧ q j.2 ≠ 0 := by
  refine ⟨left_ne_zero_of_mul h, ?_⟩
  intro hz
  let g := fun b => if q b = 0 then (1 : ℝ) else 0
  have hg : ∑ b, q b * g b = 0 := by
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases e : q b = 0 <;> simp [g, e]
  have hn (a b : A × B) : 0 ≤ p a * Complex.normSq (W a b) * g b.2 :=
    mul_nonneg (mul_nonneg (hp a) (Complex.normSq_nonneg _)) (by unfold g; split <;> simp)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => Finset.sum_nonneg fun b _ => hn a b)).mp ((col g).trans hg) i (Finset.mem_univ i)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hn i b)).mp hi j (Finset.mem_univ j)
  exact h (by simpa [g, hz] using hj)

theorem sum_int {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ)
    (h : ∀ i, IntervalIntegrable (f i) volume 0 1) :
    IntervalIntegrable (fun t => ∑ i, f i t) volume 0 1 := by
  simpa only [← Finset.sum_apply] using IntervalIntegrable.sum Finset.univ (fun i _ => h i)

omit [DecidableEq A] [DecidableEq B] in
private theorem rate_integral (W : Matrix (A × B) (A × B) ℂ) (p : A × B → ℝ) (q : B → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (row : ∑ i, ∑ j, p i * Complex.normSq (W i j) * log (p i) = ∑ i, p i * log (p i))
    (col : ∀ g : B → ℝ, ∑ i, ∑ j, p i * Complex.normSq (W i j) * g j.2 = ∑ b, q b * g b) :
    IntervalIntegrable (rate p (fun j => q j.2) W) volume 0 1 ∧
    (∫ t in (0 : ℝ)..1, rate p (fun j => q j.2) W t) =
      (∑ i, p i * log (p i)) - ∑ b, q b * log (q b) := by
  have cell (i j : A × B) :=
    kernel_integral (hp i) (hq j.2) (weight_support W p q hp col i j)
  let f := fun i j => kernel (p i * Complex.normSq (W i j)) (p i) (q j.2)
  have hi (i) := sum_int (f i) (fun j => (cell i j).1)
  refine ⟨sum_int (fun i t => ∑ j, f i j t) hi, ?_⟩
  unfold rate
  rw [intervalIntegral.integral_finsetSum (f := fun i t => ∑ j, f i j t) (fun i _ => hi i),
    ← row, ← col (fun b => log (q b)), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum (f := f i) (fun j _ => (cell i j).1),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (cell i j).2.trans (mul_sub _ _ _)

private theorem spectral {ρ : Matrix N N ℂ} (h : ρ.PosSemidef) :
    ∃ U : Matrix N N ℂ, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      ρ = U * diagR h.isHermitian.eigenvalues * Uᴴ := by
  let u := h.isHermitian.eigenvectorUnitary
  refine ⟨u, Unitary.coe_mul_star_self u, Unitary.coe_star_mul_self u, ?_⟩
  exact h.isHermitian.spectral_theorem

/-- The conditional entropy as an integral of maxima over all complex test matrices.
The formula holds at arbitrary rank and does not require trace normalization. -/
theorem conditional_entropy_variational (k : ℝ) {ρ : Matrix (A × B) (A × B) ℂ}
    (h : ρ.PosSemidef) :
    ∃ f : ℝ → ℝ, IntervalIntegrable f volume 0 1 ∧
      vonNeumann k (ptraceA ρ) - vonNeumann k ρ = k * ∫ t in (0 : ℝ)..1, f t ∧
      ∀ t ∈ Ioo (0 : ℝ) 1,
        IsGreatest (Set.range (quadraticTest ρ ((1 : Matrix A A ℂ) ⊗ₖ ptraceA ρ) t))
          (t * f t) := by
  have hb := ptraceA_posSemidef h
  obtain ⟨U, hu, hu', eu⟩ := spectral h
  obtain ⟨T, ht, ht', et⟩ := spectral hb
  let V := (1 : Matrix A A ℂ) ⊗ₖ T
  let p := h.isHermitian.eigenvalues
  let q := hb.isHermitian.eigenvalues
  have hv : V * Vᴴ = 1 := by
    unfold V
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ht,
      Matrix.one_mul, one_kronecker_one]
  have hv' : Vᴴ * V = 1 := by
    unfold V
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ht',
      Matrix.one_mul, one_kronecker_one]
  have col := column_weights U T ht ht' p q ((congrArg ptraceA eu.symm).trans et)
  have hi := rate_integral (rot U V 1) p q h.eigenvalues_nonneg hb.eigenvalues_nonneg
    (row_weights U V hu' hv p) col
  refine ⟨_, hi.1, ?_, ?_⟩
  · rw [hi.2, vonNeumann_eq_shannon k hb, vonNeumann_eq_shannon k h]
    unfold shannon p q
    ring
  · intro t htm
    have hm := test_max U V hu hu' hv hv' p (fun j => q j.2) h.eigenvalues_nonneg
      (fun j => hb.eigenvalues_nonneg j.2) htm
    have ev : V * diagR (fun j => q j.2) * Vᴴ = (1 : Matrix A A ℂ) ⊗ₖ ptraceA ρ :=
      (lift_diag T q).trans (congrArg (fun M => (1 : Matrix A A ℂ) ⊗ₖ M) et.symm)
    rw [ev, show U * diagR p * Uᴴ = ρ from eu.symm] at hm
    exact hm

/-- Trace out the last system of A ⊗ (B ⊗ C), retaining A ⊗ B. -/
def discardC (ρ : Matrix (A × B × C) (A × B × C) ℂ) :=
  let e := Equiv.prodAssoc A B C
  ptraceB (ρ.submatrix e e)

omit [DecidableEq A] [DecidableEq B] in
private theorem discardC_pos {ρ : Matrix (A × B × C) (A × B × C) ℂ} (h : ρ.PosSemidef) :
    (discardC ρ).PosSemidef :=
  ptraceB_posSemidef (h.submatrix (Equiv.prodAssoc A B C))

omit [DecidableEq A] [Fintype B] [DecidableEq B] [DecidableEq C] in
/-- Tracing out A and C gives the same state of B in either order. -/
theorem discardC_commute (ρ : Matrix (A × B × C) (A × B × C) ℂ) :
    ptraceA (discardC ρ) = ptraceB (ptraceA ρ) := by
  ext i j
  simp only [discardC, ptraceA_apply, ptraceB_apply, submatrix_apply, Equiv.prodAssoc_apply]
  rw [Finset.sum_comm]

omit [Fintype A] [Fintype B] [DecidableEq B] [DecidableEq C] in
private theorem discardC_tensor (σ : Matrix (B × C) (B × C) ℂ) :
    discardC ((1 : Matrix A A ℂ) ⊗ₖ σ) = (1 : Matrix A A ℂ) ⊗ₖ ptraceB σ := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [discardC, ptraceB_apply, submatrix_apply, Equiv.prodAssoc_apply,
    kronecker_apply, Finset.mul_sum]

private def extendC (X : Matrix (A × B) (A × B) ℂ) : Matrix (A × B × C) (A × B × C) ℂ :=
  let e := (Equiv.prodAssoc A B C).symm
  (X ⊗ₖ (1 : Matrix C C ℂ)).submatrix e e

omit [DecidableEq A] [DecidableEq B] in
private theorem extendC_mul (X Y : Matrix (A × B) (A × B) ℂ) :
    extendC (C := C) X * extendC Y = extendC (X * Y) := by
  unfold extendC
  dsimp only
  rw [submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] in
private theorem extendC_star (X : Matrix (A × B) (A × B) ℂ) :
    (extendC (C := C) X)ᴴ = extendC Xᴴ := by
  simp only [extendC, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
private theorem trace_assoc (ρ : Matrix (A × B × C) (A × B × C) ℂ) :
    let e := Equiv.prodAssoc A B C
    (ρ.submatrix e e).trace = ρ.trace :=
  (Equiv.prodAssoc A B C).sum_comp (fun i => ρ i i)

omit [DecidableEq A] [DecidableEq B] in
private theorem trace_extend (ρ : Matrix (A × B × C) (A × B × C) ℂ)
    (X : Matrix (A × B) (A × B) ℂ) :
    (ρ * extendC X).trace = (discardC ρ * X).trace := by
  let e := Equiv.prodAssoc A B C
  rw [← trace_assoc (ρ * extendC X), discardC, ← reduced_state_alice,
    ← submatrix_mul_equiv ρ (extendC X) e e e]
  simp only [e, extendC, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]

omit [DecidableEq A] [DecidableEq B] in
private theorem test_lift (ρ σ : Matrix (A × B × C) (A × B × C) ℂ) (t : ℝ)
    (X : Matrix (A × B) (A × B) ℂ) :
    quadraticTest ρ σ t (extendC X) = quadraticTest (discardC ρ) (discardC σ) t X := by
  have htr : (discardC ρ).trace = ρ.trace := by
    rw [discardC, ptraceB_trace, trace_assoc]
  rw [quadraticTest, quadraticTest, extendC_star, extendC_mul, extendC_mul, trace_extend,
    trace_extend, trace_extend, htr]

/-- Strong subadditivity on arbitrary finite systems, including singular states.
The positive semidefinite matrix need not be normalized. Every test on AB
extends to one on ABC, so the maximum can only increase. -/
theorem strong_subadditivity (k : ℝ) (hk : 0 ≤ k)
    {ρ : Matrix (A × B × C) (A × B × C) ℂ} (h : ρ.PosSemidef) :
    vonNeumann k ρ + vonNeumann k (ptraceB (ptraceA ρ)) ≤
      vonNeumann k (discardC ρ) + vonNeumann k (ptraceA ρ) := by
  obtain ⟨f, hf, ef, mf⟩ := conditional_entropy_variational k h
  obtain ⟨g, hg, eg, mg⟩ := conditional_entropy_variational k (discardC_pos h)
  have hle : (∫ t in (0 : ℝ)..1, g t) ≤ ∫ t in (0 : ℝ)..1, f t := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hg hf ?_
    intro t ht
    refine le_of_mul_le_mul_left ((mg t ht).mono (mf t ht) ?_) ht.1
    rintro _ ⟨X, rfl⟩
    refine ⟨extendC X, ?_⟩
    rw [test_lift, discardC_tensor, discardC_commute]
  rw [discardC_commute] at eg
  have hi := mul_le_mul_of_nonneg_left hle hk
  rw [← eg, ← ef] at hi
  linarith

end

end Theory.StrongSubadditivity
end

/- math/RenyiSpectrum.lean -/
section
/-!
# Reduction of two faithful quantum states to a finite profile

Both spectral bases enter the sum. The operators may fail to
commute. The coefficient of a pair of eigenvalues is the squared
norm of the overlap of the two eigenvectors.
-/
namespace Theory.RenyiRange
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set SymmetricMoments
open scoped Classical

open Matrix StrongSubadditivity
open scoped ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ : Matrix ι ι ℂ} {α f v : ℝ}

def power (ρ : Matrix ι ι ℂ) (a : ℝ) := cfc (fun x : ℝ => x ^ a) ρ

def petz (ρ σ : Matrix ι ι ℂ) (α : ℝ) :=
  (power ρ α * power σ (1-α)).trace.re

def symmetric (ρ σ : Matrix ι ι ℂ) (α : ℝ) := √(petz σ ρ α * petz ρ σ α)

def quantumAffinity (ρ σ : Matrix ι ι ℂ) :=
  (cfc Real.sqrt ρ * cfc Real.sqrt σ).trace.re

def symD (ρ σ : Matrix ι ι ℂ) (α : ℝ) :=
  (log (petz ρ σ α)/(α-1) + log (petz σ ρ α)/(α-1))/2

theorem trace_sum (p : ρ.PosDef) (q : σ.PosDef) :
    ∃ W P Q : ι × ι → ℝ, (∀ i, 0 ≤ W i) ∧ (∀ i, 0 < P i) ∧ (∀ i, 0 < Q i) ∧
      ∀ g h : ℝ → ℝ, (cfc g ρ * cfc h σ).trace.re =
        ∑ i, W i*(g (P i)*h (Q i)) := by
  let U : Matrix ι ι ℂ := p.isHermitian.eigenvectorUnitary
  let V : Matrix ι ι ℂ := q.isHermitian.eigenvectorUnitary
  refine ⟨fun i => Complex.normSq (rot U V 1 i.1 i.2),
    fun i => p.isHermitian.eigenvalues i.1,fun i => q.isHermitian.eigenvalues i.2,
    fun _ => Complex.normSq_nonneg _,fun i => p.eigenvalues_pos i.1,
    fun i => q.eigenvalues_pos i.2,fun g h => ?_⟩
  rw [p.isHermitian.cfc_eq,q.isHermitian.cfc_eq,Fintype.sum_prod_type]
  have k := trace_weights U V (Unitary.coe_mul_star_self q.isHermitian.eigenvectorUnitary)
    (Unitary.coe_star_mul_self q.isHermitian.eigenvectorUnitary)
    (g ∘ p.isHermitian.eigenvalues) (h ∘ q.isHermitian.eigenvalues)
  refine k.trans ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply]
  ring

theorem spectral_pair (p : ρ.PosDef) (q : σ.PosDef) (t : ρ.trace = 1) (u : σ.trace = 1) :
    ∃ W P Q : ι × ι → ℝ, Pair W P Q ∧
      quantumAffinity ρ σ = affinity W P Q ∧
      (∀ α, petz ρ σ α = directed W P Q α) ∧
      ∀ α, petz σ ρ α = directed W Q P α := by
  obtain ⟨W,P,Q,n,x,y,h⟩ := trace_sum p q
  refine ⟨W,P,Q,⟨n,x,y,?_,?_⟩,?_,fun α => h _ _,fun α => ?_⟩
  · have j := h id (fun _ => 1)
    rw [cfc_id ℝ ρ p.isHermitian.isSelfAdjoint,cfc_const_one ℝ σ,Matrix.mul_one,t] at j
    simpa using j.symm
  · have j := h (fun _ => 1) id
    rw [cfc_id ℝ σ q.isHermitian.isSelfAdjoint,cfc_const_one ℝ ρ,Matrix.one_mul,u] at j
    simpa using j.symm
  · rw [quantumAffinity,h,affinity]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.sqrt_mul (x i).le]
  rw [petz,Matrix.trace_mul_comm,power,power,h,directed]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm (P i ^ (1-α))]

end
end Theory.RenyiRange
end

/- math/RelativeEntropy.lean -/
section
/-!
# Quantum relative entropy at arbitrary rank

A state is supported on another if every positive test impossible on
the latter is impossible on the former. Use this criterion directly,
so that the finite value of `Real.log 0` never substitutes for infinity.
-/

namespace Theory.RelativeEntropy

open Matrix Real MeasureTheory StrongSubadditivity
open scoped ComplexOrder
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n] {ρ σ : Matrix n n ℂ}

omit [DecidableEq n] in
/-- Support inclusion, expressed by the positive tests with zero expectation. -/
def Supported (ρ σ : Matrix n n ℂ) : Prop :=
  ∀ E : Matrix n n ℂ, E.PosSemidef → (σ * E).trace.re = 0 → (ρ * E).trace.re = 0

open scoped Classical in
/-- Umegaki relative entropy in nats, with the extended value at a support failure. -/
def relativeEntropy (ρ σ : Matrix n n ℂ) : EReal :=
  if Supported ρ σ then ↑(ρ * (cfc log ρ - cfc log σ)).trace.re else ⊤

theorem of_support (hs : Supported ρ σ) :
    relativeEntropy ρ σ = ↑(ρ * (cfc log ρ - cfc log σ)).trace.re := by
  classical
  exact if_pos hs

theorem top_iff : relativeEntropy ρ σ = ⊤ ↔ ¬Supported ρ σ := by
  classical
  simp [relativeEntropy, EReal.coe_ne_top]

theorem self (ρ : Matrix n n ℂ) : relativeEntropy ρ ρ = 0 := by
  rw [of_support (ρ := ρ) (σ := ρ) (fun _ _ h => h)]
  simp

open scoped MatrixOrder in
private theorem zero_reading (hρ : ρ.PosSemidef) {E : Matrix n n ℂ} (he : E.PosSemidef)
    (hz : (ρ * E).trace.re = 0) : ρ * E = 0 := by
  let A := CFC.sqrt ρ
  let B := CFC.sqrt E
  have ha : Aᴴ = A := (CFC.sqrt_nonneg ρ).posSemidef.isHermitian
  have hb : Bᴴ = B := (CFC.sqrt_nonneg E).posSemidef.isHermitian
  have ea : A * A = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  have eb : B * B = E := CFC.sqrt_mul_sqrt_self E he.nonneg
  have ht : (ρ * E).trace = 0 :=
    Complex.ext hz (Capacity.trace_mul_posSemidef_nonneg ρ E hρ he).2
  have h : A * B = 0 := by
    apply conjTranspose_mul_self_eq_zero.mp
    apply (posSemidef_conjTranspose_mul_self _).trace_eq_zero_iff.mp
    rw [conjTranspose_mul, ha, hb, ← Matrix.mul_assoc, Matrix.mul_assoc B A A, ea,
      trace_mul_cycle, eb, trace_mul_comm, ht]
  rw [← ea, ← eb, ← Matrix.mul_assoc, Matrix.mul_assoc A A B, h, Matrix.mul_zero, Matrix.zero_mul]

/-- The positive-test definition is exactly inclusion of kernels in
the reverse direction. In particular, a single vector in the kernel
of the reference but outside the other kernel forces infinity. -/
theorem supported_iff_kernel (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    Supported ρ σ ↔ ∀ v : n → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0 := by
  constructor
  · intro hs v hv
    have h := posSemidef_vecMulVec_self_star v
    have e := zero_reading hρ h (hs _ h (by rw [mul_vecMulVec, hv, zero_vecMulVec]; simp))
    rw [mul_vecMulVec, vecMulVec_eq_zero, star_eq_zero] at e
    exact e.elim id fun h0 => by simp [h0]
  · intro hk E he hz
    have e := zero_reading hσ he hz
    have h : ρ * E = 0 := by
      ext i j
      have hcol : σ *ᵥ (fun k => E k j) = 0 := funext fun k => congrArg (fun X => X k j) e
      exact congrFun (hk _ hcol) i
    simp [h]

theorem infinite_iff (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    relativeEntropy ρ σ = ⊤ ↔ ∃ v : n → ℂ, σ *ᵥ v = 0 ∧ ρ *ᵥ v ≠ 0 := by
  rw [top_iff, supported_iff_kernel hρ hσ]
  push Not
  rfl

private theorem spectral (h : ρ.PosSemidef) :
    ∃ U : Matrix n n ℂ, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      ρ = U * StrongSubadditivity.diagR h.isHermitian.eigenvalues * Uᴴ ∧
      cfc log ρ = U * StrongSubadditivity.diagR (log ∘ h.isHermitian.eigenvalues) * Uᴴ := by
  let u := h.isHermitian.eigenvectorUnitary
  refine ⟨u, Unitary.coe_mul_star_self u, Unitary.coe_star_mul_self u,
    h.isHermitian.spectral_theorem, ?_⟩
  rw [h.isHermitian.cfc_eq]
  rfl

/-- A nonzero weight in the overlap of the spectral bases only
contributes where both logarithms are finite. -/
private theorem support_cell (hs : Supported ρ σ) (U V : Matrix n n ℂ)
    (hv : V * Vᴴ = 1) (hv' : Vᴴ * V = 1) (p q : n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (er : ρ = U * StrongSubadditivity.diagR p * Uᴴ)
    (es : σ = V * StrongSubadditivity.diagR q * Vᴴ) (i j : n)
    (hw : p i * Complex.normSq (StrongSubadditivity.rot U V 1 i j) ≠ 0) :
    p i ≠ 0 ∧ q j ≠ 0 := by
  refine ⟨left_ne_zero_of_mul hw, ?_⟩
  intro hz
  let g := fun l : n => if l = j then (1 : ℝ) else 0
  let E := V * StrongSubadditivity.diagR g * Vᴴ
  have he : E.PosSemidef := by
    apply PosSemidef.mul_mul_conjTranspose_same
    apply PosSemidef.diagonal
    intro l
    exact Complex.nonneg_iff.mpr ⟨show 0 ≤ g l by unfold g; split <;> norm_num, rfl⟩
  have hez : (σ * E).trace.re = 0 := by
    unfold E
    rw [es, StrongSubadditivity.diag_trace V hv']
    simp [g, mul_ite, hz]
  have ht := hs E he hez
  unfold E at ht
  rw [er, StrongSubadditivity.trace_weights U V hv hv' p g] at ht
  simp [g, mul_ite] at ht
  exact hw ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
    mul_nonneg (hp k) (Complex.normSq_nonneg _))).mp ht i (Finset.mem_univ i))

/-- The spectral formula, with support checked on each pair of eigenvalues. -/
private theorem expansion (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hs : Supported ρ σ) :
    ∃ (U V : Matrix n n ℂ) (p q : n → ℝ),
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ V * Vᴴ = 1 ∧ Vᴴ * V = 1 ∧
      (∀ i, 0 ≤ p i) ∧ (∀ j, 0 ≤ q j) ∧
      ρ = U * StrongSubadditivity.diagR p * Uᴴ ∧ σ = V * StrongSubadditivity.diagR q * Vᴴ ∧
      (∀ i j, p i * Complex.normSq (StrongSubadditivity.rot U V 1 i j) ≠ 0 →
        p i ≠ 0 ∧ q j ≠ 0) ∧
      (ρ * (cfc log ρ - cfc log σ)).trace.re =
        ∑ i, ∑ j, p i * Complex.normSq (StrongSubadditivity.rot U V 1 i j) *
          (log (p i) - log (q j)) := by
  obtain ⟨U, hu, hu', er, lr⟩ := spectral hρ
  obtain ⟨V, hv, hv', es, ls⟩ := spectral hσ
  refine ⟨U, V, _, _, hu, hu', hv, hv', hρ.eigenvalues_nonneg, hσ.eigenvalues_nonneg,
    er, es, support_cell hs U V hv hv' _ _ hρ.eigenvalues_nonneg er es, ?_⟩
  rw [lr, ls]
  nth_rw 1 [er]
  rw [mul_sub, trace_sub, Complex.sub_re,
    StrongSubadditivity.diag_trace U hu', StrongSubadditivity.trace_weights U V hv hv']
  simp only [Function.comp_apply, mul_sub, Finset.sum_sub_distrib]
  rw [StrongSubadditivity.row_weights U V hu' hv]

/-- Relative entropy is the integral of the same pointwise variational
problem that represents negative conditional entropy. -/
theorem variational (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hs : Supported ρ σ) :
    ∃ f : ℝ → ℝ, IntervalIntegrable f volume 0 1 ∧
      relativeEntropy ρ σ = ↑(∫ t in (0 : ℝ)..1, f t) ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        IsGreatest (Set.range (quadraticTest ρ σ t)) (t * f t) := by
  obtain ⟨U, V, p, q, hu, hu', hv, hv', hp, hq, er, es, hc, he⟩ := expansion hρ hσ hs
  let W := StrongSubadditivity.rot U V 1
  let k := fun i j => StrongSubadditivity.kernel (p i * Complex.normSq (W i j)) (p i) (q j)
  have cell i j := StrongSubadditivity.kernel_integral (hp i) (hq j) (hc i j)
  have hi i := StrongSubadditivity.sum_int (k i) (fun j => (cell i j).1)
  refine ⟨StrongSubadditivity.rate p q W,
    StrongSubadditivity.sum_int (fun i t => ∑ j, k i j t) hi, ?_, ?_⟩
  · rw [of_support hs, he]
    congr 1
    unfold StrongSubadditivity.rate
    rw [intervalIntegral.integral_finsetSum (f := fun i t => ∑ j, k i j t) (fun i _ => hi i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum (f := k i) (fun j _ => (cell i j).1)]
    exact Finset.sum_congr rfl fun j _ => (cell i j).2.symm
  · intro t ht
    rw [er, es]
    exact StrongSubadditivity.test_max U V hu hu' hv hv' p q hp hq ht

private theorem cell_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (z : ℂ)
    (hs : a * Complex.normSq z ≠ 0 → a ≠ 0 ∧ b ≠ 0) :
    (a - b) * Complex.normSq z ≤ a * Complex.normSq z * (log a - log b) ∧
    ((a - b) * Complex.normSq z = a * Complex.normSq z * (log a - log b) →
      (a : ℂ) * z = z * (b : ℂ)) := by
  by_cases hz : z = 0
  · simp [hz]
  by_cases he : a = b
  · simp [he, mul_comm]
  have hw : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  suffices a - b < a * (log a - log b) by
    have h := mul_lt_mul_of_pos_right this hw
    rw [mul_right_comm a] at h
    exact ⟨h.le, fun e => (h.ne e).elim⟩
  rcases ha.eq_or_lt with ha | ha
  · subst a
    simp [lt_of_le_of_ne hb he]
  have hbp : 0 < b := lt_of_le_of_ne hb (hs (mul_pos ha hw).ne').2.symm
  have h := mul_lt_mul_of_pos_left (self_sub_one_lt_mul_log (div_pos ha hbp).le
    (show a / b ≠ 1 by rw [ne_eq, div_eq_iff hbp.ne', one_mul]; exact he)) hbp
  rwa [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hbp.ne', mul_one, log_div ha.ne' hbp.ne'] at h

private theorem mass_difference (U V : Matrix n n ℂ) (hu : U * Uᴴ = 1)
    (hv : V * Vᴴ = 1) (hv' : Vᴴ * V = 1) (p q : n → ℝ)
    (er : ρ = U * StrongSubadditivity.diagR p * Uᴴ)
    (es : σ = V * StrongSubadditivity.diagR q * Vᴴ) :
    (∑ i, ∑ j, (p i - q j) * Complex.normSq (StrongSubadditivity.rot U V 1 i j)) =
      ρ.trace.re - σ.trace.re := by
  have a := StrongSubadditivity.trace_weights U V hv hv' p (fun _ => 1)
  have b := StrongSubadditivity.trace_weights U V hv hv' (fun _ => 1) q
  have h1 : StrongSubadditivity.diagR (fun _ : n => 1) = 1 := by
    simp [StrongSubadditivity.diagR]
  rw [← er, h1, Matrix.mul_one, hv, Matrix.mul_one] at a
  rw [← es, h1, Matrix.mul_one, hu, Matrix.one_mul] at b
  simp only [sub_mul, Finset.sum_sub_distrib, a, b, one_mul, mul_comm]

/-- Klein's inequality with its equality condition, also for matrices
of unequal mass or with a nontrivial kernel. -/
theorem klein (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    ↑(ρ.trace.re - σ.trace.re) ≤ relativeEntropy ρ σ ∧
    (↑(ρ.trace.re - σ.trace.re) = relativeEntropy ρ σ → ρ = σ) := by
  by_cases hs : Supported ρ σ
  · obtain ⟨U, V, p, q, hu, _, hv, hv', hp, hq, er, es, hc, he⟩ := expansion hρ hσ hs
    have b i j := cell_bound (hp i) (hq j) _ (hc i j)
    have row i := Finset.sum_le_sum (s := Finset.univ) (fun j _ => (b i j).1)
    rw [of_support hs, he, ← mass_difference U V hu hv hv' p q er es,
      EReal.coe_le_coe_iff, EReal.coe_eq_coe_iff]
    refine ⟨Finset.sum_le_sum (fun i _ => row i), ?_⟩
    intro heq
    have hr := (Finset.sum_eq_sum_iff_of_le (fun i _ => row i)).mp heq
    let W := StrongSubadditivity.rot U V 1
    have hw : StrongSubadditivity.diagR p * W = W * StrongSubadditivity.diagR q := by
      ext i j
      rw [StrongSubadditivity.diagR, StrongSubadditivity.diagR, diagonal_mul, mul_diagonal]
      exact (b i j).2 ((Finset.sum_eq_sum_iff_of_le (fun l _ => (b i l).1)).mp
        (hr i (Finset.mem_univ i)) j (Finset.mem_univ j))
    have hh := congrArg (fun Z : Matrix n n ℂ => U * Z * Vᴴ) hw
    simp only [W, StrongSubadditivity.rot, Matrix.mul_one, ← Matrix.mul_assoc, hu, Matrix.one_mul] at hh
    rw [Matrix.mul_assoc _ V Vᴴ, hv, Matrix.mul_one] at hh
    exact er.trans (hh.trans es.symm)
  · rw [top_iff.mpr hs]
    exact ⟨le_top, fun h => (EReal.coe_ne_top _ h).elim⟩

theorem nonneg (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (ha : ρ.trace = 1) (hb : σ.trace = 1) :
    0 ≤ relativeEntropy ρ σ := by
  simpa [ha, hb] using (klein hρ hσ).1

theorem eq_zero_iff (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (ha : ρ.trace = 1) (hb : σ.trace = 1) :
    relativeEntropy ρ σ = 0 ↔ ρ = σ := by
  refine ⟨fun h => (klein hρ hσ).2 ?_, ?_⟩
  · simp [ha, hb, h]
  · rintro rfl
    exact self _

end
end Theory.RelativeEntropy
end

/- math/PureSpectral.lean -/
section
/-!
# Finite spectral calculus in a chosen orthonormal basis

The prescribed diagonalization may have repeated eigenvalues and a kernel.
It need not be the one chosen by the library.
-/
noncomputable section
namespace Theory.PureSpectral
open Matrix StrongSubadditivity
open scoped ComplexOrder Kronecker

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

theorem diagonal_intertwine {p : n → ℝ} {q : m → ℝ} {W : Matrix n m ℂ}
    (h : diagR p * W = W * diagR q) (f : ℝ → ℝ) :
    diagR (f ∘ p) * W = W * diagR (f ∘ q) := by
  ext i j
  have e := congrArg (fun X => X i j) h
  simp only [diagR,diagonal_mul, Matrix.mul_diagonal,Function.comp_apply] at e ⊢
  by_cases hw : W i j = 0
  · simp [hw]
  rw [mul_comm (W i j)] at e
  have he := Complex.ofReal_injective (mul_right_cancel₀ hw e)
  rw [he,mul_comm]

theorem of_spectrum {A U : Matrix n n ℂ} {p : n → ℝ} (hA : A.IsHermitian)
    (hu : U * Uᴴ = 1) (hu' : Uᴴ * U = 1) (he : A = U * diagR p * Uᴴ)
    (f : ℝ → ℝ) : cfc f A = U * diagR (f ∘ p) * Uᴴ := by
  let V : Matrix n n ℂ := hA.eigenvectorUnitary
  let q := hA.eigenvalues
  have hv : V * Vᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hv' : Vᴴ * V = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have e : A = V * diagR q * Vᴴ := hA.spectral_theorem
  have ef : cfc f A = V * diagR (f ∘ q) * Vᴴ := by rw [hA.cfc_eq]; rfl
  have le : Uᴴ * A = diagR p * Uᴴ := by rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,hu',one_mul]
  have ri : A * V = V * diagR q := by rw [e,Matrix.mul_assoc _ Vᴴ,hv',Matrix.mul_one]
  have w : diagR p * (Uᴴ * V) = Uᴴ * V * diagR q := by
    rw [← Matrix.mul_assoc,← le,Matrix.mul_assoc,ri,Matrix.mul_assoc]
  have z := congrArg (fun X => U * X * Vᴴ) (diagonal_intertwine w f)
  rw [← Matrix.mul_assoc U (diagR _),← Matrix.mul_assoc _ Uᴴ V,
    Matrix.mul_assoc _ V Vᴴ,hv,Matrix.mul_one,
    ← Matrix.mul_assoc U _ (diagR _),← Matrix.mul_assoc U Uᴴ,hu,Matrix.one_mul] at z
  exact ef.trans z.symm

theorem on_diagonal (p : n → ℝ) (f : ℝ → ℝ) : cfc f (diagR p) = diagR (f ∘ p) := by
  have h : (diagR p).IsHermitian := by
    change (diagR p)ᴴ = diagR p
    simp [diagR]
  simpa using of_spectrum (p := p) (U := 1) h (by simp) (by simp) (by simp) f

theorem conjugate {A : Matrix n n ℂ} (hA : A.PosSemidef)
    (W : unitaryGroup n ℂ) (f : ℝ → ℝ) :
    cfc f (W.val * A * W.valᴴ) = W.val * cfc f A * W.valᴴ := by
  let V : Matrix n n ℂ := hA.isHermitian.eigenvectorUnitary
  let p := hA.isHermitian.eigenvalues
  have hv : V * Vᴴ = 1 := Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have hv' : Vᴴ * V = 1 := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hw : W.val * W.valᴴ = 1 := Unitary.coe_mul_star_self W
  have hw' : W.valᴴ * W.val = 1 := Unitary.coe_star_mul_self W
  have e : A = V * diagR p * Vᴴ := hA.isHermitian.spectral_theorem
  have ef : cfc f A = V * diagR (f ∘ p) * Vᴴ := by rw [hA.isHermitian.cfc_eq]; rfl
  rw [of_spectrum (U := W.val * V) (p := p) (hA.mul_mul_conjTranspose_same _).isHermitian
    (by rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc W.val V,hv,Matrix.mul_one,hw])
    (by rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Vᴴ W.valᴴ,hw',Matrix.mul_one,hv'])
    (by rw [e,conjTranspose_mul]; simp only [Matrix.mul_assoc]) f,ef,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end Theory.PureSpectral
end

/- math/RenyiQuantum.lean -/
section
/-!
# Sharp Petz range and commuting qubit realizations

The smaller system preserves the affinity and the specified
symmetrized divergence. The two input matrices need not commute.
-/
namespace Theory.RenyiRange
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set SymmetricMoments
open scoped Classical

open Matrix StrongSubadditivity
open scoped ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ : Matrix ι ι ℂ} {α f v : ℝ}

theorem quantum_window (p : ρ.PosDef) (q : σ.PosDef) (t : ρ.trace = 1) (u : σ.trace = 1)
    (r : 0 < |2*α-1|) (l : |2*α-1| ≠ 1) :
    0 < quantumAffinity ρ σ ∧
      window |2*α-1| (quantumAffinity ρ σ) (symmetric ρ σ α) := by
  obtain ⟨_,_,_,h,i,j,k⟩ := spectral_pair p q t u
  rw [i,symmetric,j,k]
  exact ⟨h.profile.affinity_pos.trans_eq h.affinity_eq,h.necessary r l⟩

theorem quantum_log (p : ρ.PosDef) (q : σ.PosDef) (t : ρ.trace = 1) (u : σ.trace = 1)
    (α : ℝ) : symD ρ σ α = log (symmetric ρ σ α) / (α-1) := by
  obtain ⟨_,_,_,h,_,j,k⟩ := spectral_pair p q t u
  rw [symD,symmetric,j,k]
  exact h.divergence_eq α

theorem diagonal_product (P Q : ι → ℝ) (g h : ℝ → ℝ) :
    (cfc g (diagR P) * cfc h (diagR Q)).trace.re = ∑ i, g (P i)*h (Q i) := by
  rw [PureSpectral.on_diagonal,PureSpectral.on_diagonal]
  simp only [diagR,Matrix.trace,Complex.re_sum,diag_apply,diagonal_mul,
    diagonal_apply_eq,← Complex.ofReal_mul,Complex.ofReal_re,Function.comp_apply]

theorem diagonal_state {P : ι → ℝ} (p : ∀ i, 0 < P i) (t : ∑ i, 1*P i = 1) :
    (diagR P).PosDef ∧ (diagR P).trace = 1 := by
  refine ⟨Matrix.PosDef.diagonal (fun i => ?_),?_⟩
  · exact_mod_cast p i
  simp only [one_mul] at t
  rw [diagR,trace_diagonal,← Complex.ofReal_sum,t,Complex.ofReal_one]

theorem diagonal_reading (P Q : ι → ℝ) (α : ℝ) :
    petz (diagR P) (diagR Q) α = directed (fun _ => 1) P Q α := by
  rw [petz,power,power,diagonal_product,directed]
  simp only [one_mul]

def qubits (α f v : ℝ) :=
  ∃ X Y : Matrix (Fin 2) (Fin 2) ℂ, X.PosDef ∧ Y.PosDef ∧ X.trace = 1 ∧ Y.trace = 1 ∧
    X*Y = Y*X ∧ quantumAffinity X Y = f ∧ symmetric X Y α = v

theorem qubits_iff (r : 0 < |2*α-1|) (l : |2*α-1| ≠ 1) (a : 0 < f) :
    qubits α f v ↔ window |2*α-1| f v := by
  constructor
  · rintro ⟨X,Y,p,q,t,u,_,rfl,rfl⟩
    exact (quantum_window p q t u r l).2
  intro k
  obtain ⟨P,Q,h,d,e⟩ := (exact_range r l a).mpr k
  obtain ⟨p,t⟩ := diagonal_state h.left h.ptotal
  obtain ⟨q,u⟩ := diagonal_state h.right h.qtotal
  refine ⟨_,_,p,q,t,u,?_,?_,?_⟩
  · simp only [diagR,diagonal_mul_diagonal]
    congr 1
    ext i
    exact mul_comm _ _
  · rw [quantumAffinity,diagonal_product,← d,affinity]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.sqrt_mul (h.left i).le,one_mul]
  rw [symmetric,diagonal_reading,diagonal_reading]
  exact e

theorem compress_quantum (p : ρ.PosDef) (q : σ.PosDef) (t : ρ.trace = 1) (u : σ.trace = 1)
    (r : 0 < |2*α-1|) (l : |2*α-1| ≠ 1) :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℂ, X.PosDef ∧ Y.PosDef ∧ X.trace = 1 ∧ Y.trace = 1 ∧
      X*Y = Y*X ∧ quantumAffinity X Y = quantumAffinity ρ σ ∧ symD X Y α = symD ρ σ α := by
  obtain ⟨a,k⟩ := quantum_window p q t u r l
  obtain ⟨X,Y,P,Q,T,U,c,d,e⟩ := (qubits_iff r l a).mpr k
  exact ⟨X,Y,P,Q,T,U,c,d,by rw [quantum_log P Q T U,quantum_log p q t u,e]⟩

end
end Theory.RenyiRange
end

/- math/OverlapSpectral.lean -/
section
/-!
# Petz overlaps of arbitrary finite-dimensional states

Both states may have a kernel. The spectral sum retains a full
column normalization, which limits the contribution of a single
small eigenvalue to the affinity.
-/
namespace Theory.OverlapDimension
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

open Matrix StrongSubadditivity RenyiRange
open scoped ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ : Matrix ι ι ℂ}

theorem unitary_column (U : Matrix ι ι ℂ) (d : Uᴴ * U = 1) (j : ι) :
    ∑ i, Complex.normSq (U i j) = 1 := by
  have e := congrArg (fun X : Matrix ι ι ℂ => (X j j).re) d
  simpa only [Matrix.mul_apply,conjTranspose_apply,Complex.star_def,
    show ∀ x : ℂ, (starRingEnd ℂ) x*x = (Complex.normSq x : ℂ) from
      fun x => (mul_comm _ _).trans (Complex.mul_conj x),
    Complex.re_sum,Complex.ofReal_re,Matrix.one_apply_eq,Complex.one_re] using e

theorem eigen_mass (p : ρ.PosSemidef) (t : ρ.trace = 1) :
    ∑ i, p.isHermitian.eigenvalues i = 1 := by
  rw [p.isHermitian.trace_eq_sum_eigenvalues] at t
  change ∑ i, (p.isHermitian.eigenvalues i : ℂ) = 1 at t
  rw [← Complex.ofReal_sum] at t
  exact_mod_cast t

theorem eig_sum (p : ρ.PosSemidef) (q : σ.PosSemidef) (t : ρ.trace = 1) (u : σ.trace = 1) :
    ∃ (P Q : ι → ℝ) (W : ι → ι → ℝ), (∀ i, 0 ≤ P i) ∧ (∀ i, 0 ≤ Q i) ∧
      (∑ i, P i) = 1 ∧ (∑ i, Q i) = 1 ∧
      (∀ i j, 0 ≤ W i j) ∧ (∀ j, ∑ i, W i j = 1) ∧
      ∀ g h : ℝ → ℝ, (cfc g ρ * cfc h σ).trace.re =
        ∑ j, ∑ i, W i j*(g (P i)*h (Q j)) := by
  let U : Matrix ι ι ℂ := p.isHermitian.eigenvectorUnitary
  let V : Matrix ι ι ℂ := q.isHermitian.eigenvectorUnitary
  have l : U * Uᴴ = 1 := Unitary.coe_mul_star_self p.isHermitian.eigenvectorUnitary
  have r : Vᴴ * V = 1 := Unitary.coe_star_mul_self q.isHermitian.eigenvectorUnitary
  have k : (rot U V 1)ᴴ * rot U V 1 = 1 := by
    rw [rot,Matrix.mul_one,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.mul_assoc,← Matrix.mul_assoc U Uᴴ,l,Matrix.one_mul,r]
  refine ⟨p.isHermitian.eigenvalues,q.isHermitian.eigenvalues,
    fun i j => Complex.normSq (rot U V 1 i j),p.eigenvalues_nonneg,q.eigenvalues_nonneg,
    eigen_mass p t,eigen_mass q u,fun _ _ => Complex.normSq_nonneg _,unitary_column _ k,
    fun g h => ?_⟩
  rw [p.isHermitian.cfc_eq,q.isHermitian.cfc_eq,Finset.sum_comm]
  have z := trace_weights U V (Unitary.coe_mul_star_self q.isHermitian.eigenvectorUnitary) r
    (g ∘ p.isHermitian.eigenvalues) (h ∘ q.isHermitian.eigenvalues)
  refine z.trans ?_
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply]
  ring

def fourth (a : ℝ) := a ^ (1/4 : ℝ)

theorem fourth_prop {a : ℝ} (p : 0 ≤ a) : 0 ≤ fourth a ∧ (fourth a)^4 = a ∧
    (fourth a)^2 = √a ∧ (fourth a)^3 = a^(3/4:ℝ) := by
  unfold fourth
  refine ⟨Real.rpow_nonneg p _,?_,?_,?_⟩
  · rw [← Real.rpow_mul_natCast p]
    norm_num
  · rw [← Real.rpow_mul_natCast p,Real.sqrt_eq_rpow]
    norm_num
  rw [← Real.rpow_mul_natCast p]
  norm_num

end
end Theory.OverlapDimension
end

/- math/OverlapBands.lean -/
section
/-!
# Forcing a spectral value in an open interval

The table is shared across all readings, including readings taken
at different orders. Its dimension is the Hilbert space dimension.
Negative exponents at zero use Lean's real power convention. For
Petz readings of order above one, impose the usual support inclusion.
-/
namespace Theory.OverlapDimension.Bands
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

structure Spectrum (ι : Type*) [Fintype ι] (F : ℝ → ℝ) where
  P : ι → ℝ
  Q : ι → ℝ
  W : ι → ι → ℝ
  lo : ∀ i, 0 ≤ P i
  hi : ∀ i, P i ≤ 1
  nn : ∀ j, 0 ≤ Q j
  total : ∑ j, Q j = 1
  nz : ∀ i j, 0 ≤ W i j
  col : ∀ j, ∑ i, W i j = 1
  mass : ∑ j, ∑ i, W i j * P i = 1
  reads : ∀ s, F s = ∑ j, ∑ i, W i j * sample s (P i) (Q j)

variable {ι : Type*} [Fintype ι] {F : ℝ → ℝ}
variable {a b c θ p q t H X : ℝ}

theorem side (m : a < b) (n : b < c) (z : b < 1) (l : c ≤ 1) (s : b ≠ 0)
    (x : 0 < X) (h : 0 < H) (g : 0 ≤ t) (u : 0 ≤ p) (w : p ≤ 1) (v : 0 ≤ q)
    (k : q ≤ t ∨ H ≤ q) (e : θ = (1-b)/(1-a)) :
    sample b p q ≤ θ*X^(a-b)*sample a p q + (1-θ)*X^(1-b)*t +
      (1/H)^(c-b)*sample c p q := by
  rcases k with y|y
  · exact (low m z s x u v y e).trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (sample_nn _ u v)))
  have j : 0 < 1-a := sub_pos.mpr (m.trans z)
  have i : 0 ≤ θ := by rw [e]; exact (div_pos (sub_pos.mpr z) j).le
  have r : 0 ≤ 1-θ := sub_nonneg.mpr (by rw [e]; exact (div_le_one j).mpr (by linarith))
  have o := sample_nn a u v
  exact (high n l h u w y).trans (le_add_of_nonneg_left (by positivity))

theorem force (D : Spectrum ι F) (m : a < b) (n : b < c) (z : b < 1) (l : c ≤ 1) (s : b ≠ 0)
    (x : 0 < X) (h : 0 < H) (g : 0 ≤ t) (e : θ = (1-b)/(1-a))
    (k : θ*X^(a-b)*F a+(1-θ)*X^(1-b)*(Fintype.card ι*t)+(1/H)^(c-b)*F c < F b) :
    ∃ j, t < D.Q j ∧ D.Q j < H := by
  by_contra! o
  have r (j) : D.Q j ≤ t ∨ H ≤ D.Q j := or_iff_not_imp_left.mpr fun d => o j (not_le.mp d)
  let C := (1-θ)*X^(1-b)*t
  have y : (1-θ)*X^(1-b)*(Fintype.card ι*t) = ∑ j, ∑ i, D.W i j * C := by
    simp only [← sum_mul,D.col,one_mul,sum_const,card_univ,nsmul_eq_mul,C]
    ring
  apply k.not_ge
  rw [y,D.reads a,D.reads b,D.reads c,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have u := side m n z l s x h g (D.lo i) (D.hi i) (D.nn j) (r j) e
  have v := mul_le_mul_of_nonneg_left u (D.nz i j)
  rw [mul_add,mul_add,mul_left_comm _ (θ*X^(a-b)),
    mul_left_comm _ ((1/H)^(c-b))] at v
  exact v

open Matrix RenyiRange
open scoped ComplexOrder MatrixOrder

theorem spectrum [DecidableEq ι] {ρ σ : Matrix ι ι ℂ}
    (p : ρ.PosSemidef) (q : σ.PosSemidef) (t : ρ.trace = 1) (u : σ.trace = 1) :
    Nonempty (Spectrum ι (fun s => petz ρ σ (1-s))) := by
  obtain ⟨P,Q,W,h,k,r,s,n,c,d⟩ := eig_sum p q t u
  have l (i) : P i ≤ 1 := (single_le_sum (f:=P) (fun j _ => h j) (mem_univ i)).trans_eq r
  refine ⟨⟨P,Q,W,h,l,k,s,n,c,?_,fun a => ?_⟩⟩
  · have e := d id (fun _ => 1)
    rw [cfc_id ℝ ρ p.isHermitian.isSelfAdjoint,cfc_const_one ℝ σ,Matrix.mul_one,t] at e
    simpa only [id_eq,mul_one,Complex.one_re] using e.symm
  rw [petz,power,power,sub_sub_cancel,d]
  rfl

end
end Theory.OverlapDimension.Bands
end

/- math/OverlapCounting.lean -/
section
/-!
# A dimension bound by counting disjoint spectral intervals
-/
namespace Theory.OverlapDimension.Bands
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] {F : ℝ → ℝ}
variable {a b c θ p q t H X : ℝ}

theorem bottom (D : Spectrum ι F) (u : 0 ≤ a) (v : 0 ≤ t) (h : F a < t^a) :
    ∃ j, D.Q j < t := by
  by_contra! k
  apply h.not_ge
  calc
    _ = (∑ j, ∑ i, D.W i j * D.P i)*t^a := by rw [D.mass,one_mul]
    _ ≤ F a := by
      rw [D.reads,sum_mul]
      refine sum_le_sum fun j _ => ?_
      rw [sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (Real.self_le_rpow_of_le_one (D.lo i) (D.hi i) (sub_le_self 1 u))
          (Real.rpow_le_rpow v (k j) u) (by positivity) (Real.rpow_nonneg (D.lo i) _)) (D.nz i j)

theorem top (D : Spectrum ι F) (h : (Fintype.card ι:ℝ)*H < 1) :
    ∃ j, H < D.Q j := by
  by_contra! k
  have g := sum_le_sum (s:=univ) (fun j _ => k j)
  rw [D.total,sum_const,card_univ,nsmul_eq_mul] at g
  exact h.not_ge g

theorem count {κ : Type*} [Fintype κ] (Q : ι → ℝ)
    {A B : κ → ℝ} (y : ∀ i, ∃ j, A i < Q j ∧ Q j < B i)
    (sep : ∀ i k, i ≠ k → B i ≤ A k ∨ B k ≤ A i)
    (r : t ≤ H) (lo : ∀ i, t ≤ A i) (hi : ∀ i, B i ≤ H)
    (p : ∃ j, Q j < t) (q : ∃ j, H < Q j) :
    Fintype.card κ + 2 ≤ Fintype.card ι := by
  choose J a b using y
  obtain ⟨l,c⟩ := p
  obtain ⟨u,d⟩ := q
  have e : Function.Injective J := by
    intro i k h
    by_contra n
    rcases sep i k n with v|v
    · exact ((b i).trans_le v).not_ge (h.symm ▸ (a k).le)
    exact ((b k).trans_le v).not_ge (h ▸ (a i).le)
  have ne : l ≠ u := fun h => (c.trans_le r).not_ge (h.symm ▸ d.le)
  have w : l ∉ univ.image J := by
    rintro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact c.not_ge ((lo i).trans (a i).le)
  have z : u ∉ univ.image J := by
    rintro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact d.not_ge ((b i).le.trans (hi i))
  have o := card_le_univ (insert l (insert u (univ.image J)))
  rw [card_insert_of_notMem (by simpa only [mem_insert, not_or] using And.intro ne w),
    card_insert_of_notMem z,card_image_of_injective _ e,card_univ] at o
  exact o

end
end Theory.OverlapDimension.Bands
end

/- math/OverlapBandTest.lean -/
section
/-!
# Checking arbitrarily many spectral intervals at once

The inequalities depend only on the supplied power sums and
a proposed dimension bound. Each tested interval uses three
orders, which may overlap those of other intervals.
-/
namespace Theory.OverlapDimension.Bands
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] {F : ℝ → ℝ}
variable {a b c θ p q t H X : ℝ}

def Certified (F : ℝ → ℝ) (d : ℕ) (t H : ℝ) :=
  ∃ a b c X θ : ℝ, a < b ∧ b < c ∧ b < 1 ∧ c ≤ 1 ∧ b ≠ 0 ∧
    0 < X ∧ 0 < H ∧ 0 ≤ t ∧ θ = (1-b)/(1-a) ∧
    θ*X^(a-b)*F a+(1-θ)*X^(1-b)*(d*t)+(1/H)^(c-b)*F c < F b

variable {κ : Type*} [Fintype κ] {d : ℕ} {A B : κ → ℝ}

theorem Certified.locate (h : Certified F d t H) (D : Spectrum ι F) (l : Fintype.card ι ≤ d) :
    ∃ j, t < D.Q j ∧ D.Q j < H := by
  obtain ⟨a,b,c,X,θ,m,n,z,j,s,x,y,g,e,k⟩ := h
  have u : 0 ≤ 1-θ :=
    sub_nonneg.mpr (by rw [e]; exact (div_le_one (sub_pos.mpr (m.trans z))).mpr (by linarith))
  refine force D m n z j s x y g e (lt_of_le_of_lt ?_ k)
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by exact_mod_cast l) g) (by positivity))) le_rfl

theorem exclude (D : Spectrum ι F) (hd : Fintype.card ι ≤ d) (hn : d < Fintype.card κ + 2)
    (u : 0 ≤ a) (v : 0 ≤ t) (r : t ≤ H)
    (j : F a < t^a) (k : (d:ℝ)*H < 1)
    (p : ∀ i, Certified F d (A i) (B i))
    (sep : ∀ i l, i ≠ l → B i ≤ A l ∨ B l ≤ A i)
    (lo : ∀ i, t ≤ A i) (hi : ∀ i, B i ≤ H) : False := by
  have w : (Fintype.card ι:ℝ)*H < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (v.trans r)) k
  exact (hd.trans_lt hn).not_ge
    (count D.Q (fun i => (p i).locate D hd) sep r lo hi (bottom D u v j) (top D w))

open Matrix RenyiRange
open scoped ComplexOrder MatrixOrder

theorem dimension [DecidableEq ι] {ρ σ : Matrix ι ι ℂ} (p : ρ.PosSemidef) (q : σ.PosSemidef)
    (hρ : ρ.trace = 1) (hσ : σ.trace = 1) (hn : d < Fintype.card κ + 2)
    (u : 0 ≤ a) (v : 0 ≤ t) (r : t ≤ H)
    (j : petz ρ σ (1-a) < t^a) (k : (d:ℝ)*H < 1)
    (m : ∀ i, Certified (fun s => petz ρ σ (1-s)) d (A i) (B i))
    (sep : ∀ i l, i ≠ l → B i ≤ A l ∨ B l ≤ A i)
    (lo : ∀ i, t ≤ A i) (hi : ∀ i, B i ≤ H) :
    d < Fintype.card ι := by
  obtain ⟨D⟩ := spectrum p q hρ hσ
  exact lt_of_not_ge fun hd => exclude D hd hn u v r j k m sep lo hi

end
end Theory.OverlapDimension.Bands
end

/- math/OverlapWindow.lean -/
section
/-!
# Every triple on the same exponential scale forces a spectral interval

The bounds apply uniformly to all fits inside the stated error bars.
-/
namespace Theory.OverlapDimension.Bands
noncomputable section
set_option autoImplicit false

open Real Finset Filter Topology
open scoped Classical

variable {a b c L : ℝ}

theorem window_eventually (d : ℕ) (A D U : ℝ)
    (h : 0 < a) (j : a < b) (k : b < c) (l : c < 1) (q : 0 < L) :
    ∀ᶠ T in atTop, ∀ F : ℝ → ℝ,
      F a ≤ U*decay (A+D*a) T →
      L*decay (A+D*b) T ≤ F b →
      F c ≤ U*decay (A+D*c) T →
      Certified F d (decay (A+D+2) T) (decay (D-1) T) := by
  let θ := (1-b)/(1-a)
  have x := k.trans l
  have z := sub_pos.mpr (j.trans x)
  have p : 0 ≤ θ := (div_pos (sub_pos.mpr x) z).le
  have s : 0 ≤ 1-θ := sub_nonneg.mpr ((div_le_one z).mpr (by linarith))
  have r : 0 < L/3 := by positivity
  have ha : A+D*b < (-(D+1))*(a-b)+(A+D*a) := by linarith only [j]
  have hb : A+D*b < (-(D+1))*(1-b)+(A+D+2) := by linarith only [h,j]
  have hc : A+D*b < (-(D-1))*(c-b)+(A+D*c) := by linarith only [k]
  filter_upwards [smaller (θ*U) ha r,smaller ((1-θ)*d) hb r, smaller (1*U) hc r] with T u v w
  intro F m n o
  let X := decay (-(D+1)) T
  let H := decay (D-1) T
  have xx : 0 < X := exp_pos _
  have yy : 0 < H := exp_pos _
  refine ⟨a,b,c,X,θ,j,k,x,l.le,(h.trans j).ne',xx,yy,(exp_pos _).le,rfl,?_⟩
  have e : 1/H = decay (-(D-1)) T := by
    rw [one_div]
    unfold H decay
    rw [← Real.exp_neg]
    congr 1
    ring
  have i : θ*X^(a-b)*F a < L/3*decay (A+D*b) T := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left m (by positivity))
    unfold X
    rw [power_exp,mul_decay]
    exact u
  have f : (1-θ)*X^(1-b)*(d*decay (A+D+2) T) < L/3*decay (A+D*b) T := by
    unfold X
    rw [power_exp,mul_decay]
    exact v
  have g : (1/H)^(c-b)*F c < L/3*decay (A+D*b) T := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left o (by positivity))
    rw [e,power_exp,← one_mul (decay (_*_) T),mul_decay]
    exact w
  change _+_+(1/H)^(c-b)*F c < F b
  linarith only [i,f,g,n]

end
end Theory.OverlapDimension.Bands
end

/- math/OverlapSeparation.lean -/
section
/-!
# Counting levels for all nearby fits

The threshold in T works simultaneously for every smaller dimension,
every pair of spectra and every choice of transition weights.
-/
namespace Theory.OverlapDimension.Bands
noncomputable section
set_option autoImplicit false

open Real Finset Filter Topology
open scoped Classical

namespace Orders

variable {n i j : ℕ} {s T : ℝ}
variable (R : Orders n)

variable {L U : ℝ}

def Tracks (F : ℝ → ℝ) (L U T : ℝ) :=
  ∀ i < n, F (R.a i) ≤ U*decay (R.line i (R.a i)) T ∧
    L*decay (R.line i (R.b i)) T ≤ F (R.b i) ∧
    F (R.a (i+1)) ≤ U*decay (R.line i (R.a (i+1))) T

theorem small_at_first (U : ℝ) :
    ∀ᶠ T in atTop, U*decay (R.line 0 (R.a 0)) T < R.lowEnd 0 T ^ R.a 0 := by
  have j : (R.A 0+R.D 0+2)*R.a 0 < R.line 0 (R.a 0) := by
    unfold line
    linarith only [R.start]
  filter_upwards [smaller U j zero_lt_one] with T k
  rw [one_mul,← power_exp] at k
  exact k

theorem windows (d : ℕ) (q : 0 < L) (U : ℝ) :
    ∀ᶠ T in atTop, ∀ F, R.Tracks F L U T →
      ∀ i : Fin n, Certified F d (R.lowEnd i T) (R.highEnd i T) := by
  have e : ∀ᶠ T in atTop, ∀ i : Fin n, ∀ F : ℝ → ℝ,
      F (R.a i) ≤ U*decay (R.line i (R.a i)) T →
      L*decay (R.line i (R.b i)) T ≤ F (R.b i) →
      F (R.a (i+1)) ≤ U*decay (R.line i (R.a (i+1))) T →
      Certified F d (R.lowEnd i T) (R.highEnd i T) := by
    rw [eventually_all]
    intro i
    have z := R.steps i i.isLt
    exact window_eventually d (R.A i) (R.D i) U (R.inside i.isLt.le).1
      z.1 z.2 (R.inside i.isLt).2 q
  filter_upwards [e] with T f
  intro F h i
  obtain ⟨a,b,c⟩ := h i i.isLt
  exact f i F a b c

universe u

theorem exclusion (h : 0 < n) (p : 0 < L) (U : ℝ) :
    ∀ᶠ T in atTop, ∀ F, R.Tracks F L U T → ∀ (ι : Type u) [Fintype ι],
      Spectrum ι F → n+2 ≤ Fintype.card ι := by
  have m : ∀ᶠ T in atTop, ((n+1:ℕ):ℝ)*exp (-T) < 1 := by
    have f := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul ((n+1:ℕ):ℝ)
    rw [mul_zero] at f
    exact f.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [eventually_gt_atTop (0:ℝ),R.small_at_first U,R.windows (n+1) p U,m]
    with T y z w s
  intro F b ι _ D
  by_contra! no
  have l : R.lowEnd 0 T ≤ exp (-T) := (R.low_le h y).trans (R.high_le h y)
  refine exclude D (by omega : Fintype.card ι ≤ n+1) (by rw [Fintype.card_fin]; omega)
    R.first.le (exp_pos _).le l ((b 0 h).1.trans_lt z) s (w F b) ?_
    (fun i => R.first_le i.isLt y) (fun i => R.high_le i.isLt y)
  intro i j ne
  rcases lt_or_gt_of_ne ne with a|a
  · exact Or.inl (R.ordered a j.isLt.le y)
  exact Or.inr (R.ordered a i.isLt.le y)

end Orders

end
end Theory.OverlapDimension.Bands
end

/- math/OverlapPadding.lean -/
section
/-!
# Two strictly positive laws with two extra levels

A small filler weight on each extra level keeps both laws faithful.
It decays quickly enough at every observed order.
-/
namespace Theory.OverlapDimension.Bands
noncomputable section
set_option autoImplicit false

open Real Finset Filter Topology
open scoped Classical

namespace Orders

variable {n i j : ℕ} {s T : ℝ}
variable (R : Orders n)

def padding := (R.A 0+R.D 0)/min (R.a 0) (1-R.a n)

theorem pad_pos (h : 0 < n) : 0 < R.padding :=
  div_pos (add_pos (R.pos h.le) (lt_of_lt_of_le (by norm_num) (R.slope h)))
    (lt_min R.first (sub_pos.mpr R.last))

theorem pad_bound (h : i < n) (l : R.a i ≤ s) (r : s ≤ R.a (i+1)) :
    R.line i s ≤ R.padding * s ∧ R.line i s ≤ R.padding * (1-s) := by
  have z : 0 < n := Nat.zero_lt_of_lt h
  have lt := (R.increasing h le_rfl).trans_lt R.last
  have u : R.line i s ≤ R.A 0+R.D 0 := by
    apply (R.minimum h z l r).trans
    exact add_le_add le_rfl (mul_le_of_le_one_right (by linarith only [R.slope z]) (r.trans lt.le))
  have e : R.padding * min (R.a 0) (1-R.a n) = R.A 0+R.D 0 :=
    div_mul_cancel₀ _ (lt_min R.first (sub_pos.mpr R.last)).ne'
  rw [← e] at u
  exact ⟨u.trans (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans
    ((R.increasing (Nat.zero_le _) h.le).trans l)) (R.pad_pos z).le),
    u.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
      (sub_le_sub_left (r.trans (R.increasing h le_rfl)) 1)) (R.pad_pos z).le)⟩

def smallP (T : ℝ) (i : Fin n) := decay (R.A i) T
def smallQ (T : ℝ) (i : Fin n) := decay (R.A i+R.D i) T

def residual (f : Fin n → ℝ) (T : ℝ) := 1-((∑ i, f i)+decay R.padding T)

def P (T : ℝ) : Fin n ⊕ Fin 2 → ℝ :=
  Sum.elim (R.smallP T) ![R.residual (R.smallP T) T,decay R.padding T]

def Q (T : ℝ) : Fin n ⊕ Fin 2 → ℝ :=
  Sum.elim (R.smallQ T) ![decay R.padding T,R.residual (R.smallQ T) T]

theorem totals (T : ℝ) :
    (∑ i, R.P T i) = 1 ∧ (∑ i, R.Q T i) = 1 := by
  simp only [P,Q,Fintype.sum_sum_type,Fin.sum_univ_two,Sum.elim_inl,Sum.elim_inr,
    Matrix.cons_val_zero,Matrix.cons_val_one,residual]
  constructor <;> ring

theorem small_limits :
    Tendsto (fun T => ∑ i, R.smallP T i) atTop (𝓝 0) ∧
      Tendsto (fun T => ∑ i, R.smallQ T i) atTop (𝓝 0) := by
  have e : (∑ _ : Fin n, (0:ℝ)) = 0 := by simp
  constructor
  · rw [← e]
    exact tendsto_finsetSum _ fun i _ => vanish (R.pos i.isLt.le)
  rw [← e]
  exact tendsto_finsetSum _ fun i _ =>
    vanish (add_pos (R.pos i.isLt.le) (lt_of_lt_of_le (by norm_num) (R.slope i.isLt)))

theorem positive (h : 0 < n) :
    ∀ᶠ T in atTop, (∀ i, 0 < R.P T i) ∧ (∀ i, 0 < R.Q T i) := by
  have i := R.small_limits.1.add (vanish (R.pad_pos h))
  have j := R.small_limits.2.add (vanish (R.pad_pos h))
  rw [zero_add] at i j
  filter_upwards [i.eventually (gt_mem_nhds zero_lt_one),
    j.eventually (gt_mem_nhds zero_lt_one)] with T p q
  constructor
  · rintro (k|k)
    · exact exp_pos _
    fin_cases k
    · exact sub_pos.mpr p
    exact exp_pos _
  rintro (k|k)
  · exact exp_pos _
  fin_cases k
  · exact exp_pos _
  exact sub_pos.mpr q

end Orders

end
end Theory.OverlapDimension.Bands
end

/- math/OverlapScales.lean -/
section
/-!
# Lower and upper bounds on each observed power sum
-/
namespace Theory.OverlapDimension.Bands
noncomputable section
set_option autoImplicit false

open Real Finset Filter Topology
open scoped Classical

namespace Orders

variable {n i j : ℕ} {s T : ℝ}
variable (R : Orders n)

def value (T s : ℝ) := ∑ i, sample s (R.P T i) (R.Q T i)

theorem exact_line (i : Fin n) (T s : ℝ) :
    sample s (R.P T (.inl i)) (R.Q T (.inl i)) = decay (R.line i s) T := by
  change decay (R.A i) T ^ (1-s) * decay (R.A i+R.D i) T ^ s = _
  rw [power_exp,power_exp,decay,decay,decay,← exp_add,line]
  congr 1
  ring

theorem bound (p : 0 < T) (h : i < n) (l : R.a i ≤ s) (r : s ≤ R.a (i+1))
    (x : ∀ j, 0 < R.P T j) (y : ∀ j, 0 < R.Q T j) (j : Fin n ⊕ Fin 2) :
    sample s (R.P T j) (R.Q T j) ≤ decay (R.line i s) T := by
  have u := (R.inside h.le).1.trans_le l
  have v := r.trans_lt (R.inside h).2
  have b := R.pad_bound h l r
  have o := Real.rpow_le_one (x j).le
    ((single_le_sum (f:=R.P T) (fun k _ => (x k).le) (mem_univ j)).trans_eq (R.totals T).1)
    (sub_nonneg.mpr v.le)
  have m := Real.rpow_le_one (y j).le
    ((single_le_sum (f:=R.Q T) (fun k _ => (y k).le) (mem_univ j)).trans_eq (R.totals T).2) u.le
  rcases j with j|j
  · rw [R.exact_line]
    exact increasing_scale p (R.minimum h j.isLt l r)
  fin_cases j
  · unfold sample
    apply (mul_le_of_le_one_left (Real.rpow_nonneg (y _).le _) o).trans
    change decay R.padding T ^ s ≤ _
    rw [power_exp]
    exact increasing_scale p b.1
  unfold sample
  apply (mul_le_of_le_one_right (Real.rpow_nonneg (x _).le _) m).trans
  change decay R.padding T ^ (1-s) ≤ _
  rw [power_exp]
  exact increasing_scale p b.2

theorem scale (p : 0 < T) (h : i < n) (l : R.a i ≤ s) (r : s ≤ R.a (i+1))
    (x : ∀ j, 0 < R.P T j) (y : ∀ j, 0 < R.Q T j) :
    decay (R.line i s) T ≤ R.value T s ∧
      R.value T s ≤ (n+2:ℝ)*decay (R.line i s) T := by
  unfold value
  constructor
  · rw [← R.exact_line ⟨i,h⟩]
    exact single_le_sum (f:=fun j => sample s (R.P T j) (R.Q T j))
      (fun k _ => sample_nn _ (x k).le (y k).le) (mem_univ _)
  have k := sum_le_sum (s:=univ) (fun j _ => R.bound p h l r x y j)
  simpa only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_sum,Fintype.card_fin,
    Nat.cast_add,Nat.cast_ofNat] using k

end Orders

end
end Theory.OverlapDimension.Bands
end

/- math/OverlapSharp.lean -/
section
/-!
# Sharp lower bound for every interlaced list inside (0,1)

For any 2n+1 distinct increasing orders with n ≥ 1 the example has
dimension n+2, strictly positive spectra and commuting matrices.
It excludes every smaller Hilbert space even with independent
relative errors and unrestricted eigenbases.
-/
namespace Theory.OverlapDimension.Bands
noncomputable section
set_option autoImplicit false

open Real Finset Filter Topology
open scoped Classical

namespace Orders

variable {n i j : ℕ} {s T : ℝ}
variable (R : Orders n)

open Matrix StrongSubadditivity RenyiRange
open scoped ComplexOrder MatrixOrder

universe u
variable {δ : ℝ}

def observed (s : ℝ) :=
  (∃ i ≤ n, s = R.a i) ∨ (∃ i < n, s = R.b i)

theorem nearby (p : 0 < T) (x : ∀ j, 0 < R.P T j) (y : ∀ j, 0 < R.Q T j)
    (z : 0 ≤ δ) (l : δ < 1) (F : ℝ → ℝ)
    (e : ∀ s, R.observed s →
      (1-δ)*R.value T s ≤ F s ∧ F s ≤ (1+δ)*R.value T s) :
    R.Tracks F (1-δ) ((1+δ)*(n+2:ℝ)) T := by
  intro i h
  have k := R.steps i h
  have r := (k.1.trans k.2).le
  obtain ⟨_,a⟩ := e _ (Or.inl ⟨i,h.le,rfl⟩)
  obtain ⟨b,_⟩ := e _ (Or.inr ⟨i,h,rfl⟩)
  obtain ⟨_,c⟩ := e _ (Or.inl ⟨i+1,h,rfl⟩)
  rw [mul_assoc (1+δ),mul_assoc (1+δ) _ (decay _ _)]
  exact ⟨a.trans (mul_le_mul_of_nonneg_left (R.scale p h le_rfl r x y).2 (by positivity)),
    (mul_le_mul_of_nonneg_left (R.scale p h k.1.le k.2.le x y).1 (sub_nonneg.mpr l.le)).trans b,
    c.trans (mul_le_mul_of_nonneg_left (R.scale p h r le_rfl x y).2 (by positivity))⟩

theorem reading (T s : ℝ) :
    petz (diagR (R.P T)) (diagR (R.Q T)) (1-s) = R.value T s := by
  simp only [diagonal_reading,directed,sub_sub_cancel,one_mul,value,sample]

theorem sharp (h : 0 < n) (z : 0 ≤ δ) (l : δ < 1) :
    ∃ X Y : Matrix (Fin n ⊕ Fin 2) (Fin n ⊕ Fin 2) ℂ,
      X.PosDef ∧ Y.PosDef ∧ X.trace = 1 ∧ Y.trace = 1 ∧ X*Y = Y*X ∧
      (∀ s : ℝ, 0 < petz X Y (1-s)) ∧
      ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ),
        ρ.PosSemidef → σ.PosSemidef → ρ.trace = 1 → σ.trace = 1 →
        (∀ s, R.observed s →
          (1-δ)*petz X Y (1-s) ≤ petz ρ σ (1-s) ∧
          petz ρ σ (1-s) ≤ (1+δ)*petz X Y (1-s)) → n+2 ≤ Fintype.card ι := by
  obtain ⟨T,p,⟨x,y⟩,w⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((R.positive h).and (R.exclusion.{u} h (sub_pos.mpr l) ((1+δ)*(n+2:ℝ))))).exists
  obtain ⟨a,b⟩ := diagonal_state x (by simpa only [one_mul] using (R.totals T).1)
  obtain ⟨c,d⟩ := diagonal_state y (by simpa only [one_mul] using (R.totals T).2)
  refine ⟨_,_,a,c,b,d,?_,fun s => ?_,?_⟩
  · simp only [diagR,diagonal_mul_diagonal]
    congr 1
    ext i
    exact mul_comm _ _
  · rw [R.reading,value]
    exact sum_pos (fun j _ => mul_pos (Real.rpow_pos_of_pos (x j) _) (Real.rpow_pos_of_pos (y j) _))
      ⟨.inr 0,mem_univ _⟩
  intro ι _ _ ρ σ a b c d e
  obtain ⟨D⟩ := spectrum a b c d
  simp_rw [R.reading] at e
  exact w _ (R.nearby p x y z l _ e) ι D

end Orders

end
end Theory.OverlapDimension.Bands
end

/- math/OverlapGram.lean -/
section
/-!
# Gram inequalities for three Petz readings

The end moments are both one. The two middle vectors can be
projected away from the first vector before applying Cauchy--Schwarz.
-/
namespace Theory.OverlapDimension
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] {f u v a b d e w t : ℝ}

structure Allowed (f u v : ℝ) : Prop where
  f_nn : 0 ≤ f
  f_le : f ≤ 1
  u_nn : 0 ≤ u
  v_nn : 0 ≤ v
  square : u^2 ≤ f
  middle : f^2 ≤ u*v
  gram : (v-u*f)^2 ≤ (f-u^2)*(1-f^2)

theorem weighted_cs (W x y : ι → ℝ) (p : ∀ i, 0 ≤ W i) :
    (∑ i, W i * (x i * y i))^2 ≤
      (∑ i, W i * (x i)^2)*(∑ i, W i * (y i)^2) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => √(W i) * x i)
    (fun i => √(W i) * y i)
  simpa only [mul_pow,fun i => mul_mul_mul_comm (√(W i)) (x i) (√(W i)) (y i),
    ← sq,fun i => Real.sq_sqrt (p i)] using h

theorem gram_test (W X Y Z : ι → ℝ) (p : ∀ i, 0 ≤ W i)
    (a : ∑ i, W i*X i^2 = 1) (b : ∑ i, W i*Y i^2 = f)
    (c : ∑ i, W i*Z i^2 = 1) (d : ∑ i, W i*(X i*Y i) = u)
    (e : ∑ i, W i*(X i*Z i) = f) (k : ∑ i, W i*(Y i*Z i) = v) :
    (v-u*f)^2 ≤ (f-u^2)*(1-f^2) := by
  have cross : ∑ i, W i*((Y i-u*X i)*(Z i-f*X i)) = v-u*f := by
    calc
      _ = ∑ i, (W i*(Y i*Z i)-u*(W i*(X i*Z i))-f*(W i*(X i*Y i))
          +u*f*(W i*X i^2)) := sum_congr rfl fun i _ => by ring
      _ = _ := by rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,
        ← mul_sum,← mul_sum,a,d,e,k]; ring
  have residual (T : ι → ℝ) (r y : ℝ) (h : ∑ i, W i*(X i*T i) = r)
      (l : ∑ i, W i*T i^2 = y) : ∑ i, W i*(T i-r*X i)^2 = y-r^2 := by
    calc
      _ = ∑ i, (W i*T i^2-2*r*(W i*(X i*T i))+r^2*(W i*X i^2)) :=
        sum_congr rfl fun i _ => by ring
      _ = _ := by rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,l,h,a]; ring
  have m := weighted_cs W (fun i => Y i-u*X i) (fun i => Z i-f*X i) p
  rwa [cross,residual Y u f d b,residual Z f 1 e c] at m

theorem gram_allowed (W A B : ι → ℝ) (p : ∀ i, 0 ≤ W i) (h : ∀ i, 0 ≤ A i)
    (l : ∀ i, 0 ≤ B i) (x : ∑ i, W i*A i^4 = 1) (y : ∑ i, W i*B i^4 = 1)
    (d : ∑ i, W i*(A i^3*B i) = u) (e : ∑ i, W i*(A i^2*B i^2) = f)
    (g : ∑ i, W i*(A i*B i^3) = v) : Allowed f u v := by
  let X := fun i => A i^2
  let Y := fun i => A i*B i
  let Z := fun i => B i^2
  have xx : ∑ i, W i*X i^2 = 1 := (sum_congr rfl fun i _ => by unfold X; ring).trans x
  have yy : ∑ i, W i*Y i^2 = f := (sum_congr rfl fun i _ => by unfold Y; ring).trans e
  have zz : ∑ i, W i*Z i^2 = 1 := (sum_congr rfl fun i _ => by unfold Z; ring).trans y
  have xy : ∑ i, W i*(X i*Y i) = u := (sum_congr rfl fun i _ => by unfold X Y; ring).trans d
  have yz : ∑ i, W i*(Y i*Z i) = v := (sum_congr rfl fun i _ => by unfold Y Z; ring).trans g
  refine ⟨?_,?_,?_,?_,?_,?_,gram_test W X Y Z p xx yy zz xy e yz⟩
  · rw [← e]; exact sum_nonneg fun i _ => mul_nonneg (p i) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  · have o := weighted_cs W X Z p
    rw [xx,zz,show ∑ i, W i*(X i*Z i) = f from e] at o
    nlinarith only [o,sq_nonneg (f-1)]
  · rw [← d]; exact sum_nonneg fun i _ => mul_nonneg (p i) (mul_nonneg (pow_nonneg (h i) _) (l i))
  · rw [← g]; exact sum_nonneg fun i _ => mul_nonneg (p i) (mul_nonneg (h i) (pow_nonneg (l i) _))
  · have o := weighted_cs W X Y p
    rwa [xx,yy,xy,one_mul] at o
  let V := fun i => W i*(A i*B i)
  have i : ∑ i, V i*A i^2 = u := (sum_congr rfl fun i _ => by unfold V; ring).trans d
  have j : ∑ i, V i*B i^2 = v := (sum_congr rfl fun i _ => by unfold V; ring).trans g
  have k : ∑ i, V i*(A i*B i) = f := (sum_congr rfl fun i _ => by unfold V; ring).trans e
  have o := weighted_cs V A B fun i => mul_nonneg (p i) (mul_nonneg (h i) (l i))
  rwa [i,j,k] at o

end
end Theory.OverlapDimension
end

/- math/OverlapQuadrature.lean -/
section
/-!
# Constructing a two-point law from the first three moments

Only the fourth moment may fall short of one. The remaining mass
will populate an outcome seen only by the second state.
-/
namespace Theory.OverlapDimension
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] {f u v a b d e w t : ℝ}

def nodes (w d e : ℝ) (n : ℕ) := w*d^n+(1-w)*e^n

def TwoNodes (f u v w d e : ℝ) :=
  0 ≤ d ∧ d ≤ e ∧ 0 ≤ w ∧ w ≤ 1 ∧ nodes w d e 1 = u ∧ nodes w d e 2 = f ∧
  nodes w d e 3 = v ∧ nodes w d e 4 ≤ 1

theorem node_recurrence (w : ℝ) (h : d+e = a) (k : d*e = b) (n : ℕ) :
    nodes w d e (n+2) = a*nodes w d e (n+1)-b*nodes w d e n := by
  rw [← h,← k]
  simp only [nodes,pow_add,pow_one]
  ring

theorem find_nodes (p : 0 ≤ u) (q : 0 ≤ b) (k : u^2-a*u+b < 0) :
    ∃ d e, 0 ≤ d ∧ d < u ∧ u < e ∧ d+e = a ∧ d*e = b := by
  let F := fun x : ℝ => x^2-a*x+b
  have c : Continuous F := by unfold F; fun_prop
  have g : 0 ≤ F 0 := by simpa [F] using q
  obtain ⟨d,⟨h,l⟩,t⟩ := intermediate_value_Icc' p c.continuousOn
    (show (0:ℝ) ∈ Set.Icc (F u) (F 0) from ⟨k.le,g⟩)
  have x : d < u := l.lt_of_ne fun r => k.ne (by rw [← r]; exact t)
  have y : (u-d)*(u-(a-d)) < 0 := by unfold F at t; linarith only [k,t]
  refine ⟨d,a-d,h,x,?_,by ring,?_⟩
  · exact sub_neg.mp (neg_of_mul_neg_right y (sub_pos.mpr x).le)
  unfold F at t
  linarith only [t]

theorem assemble (h : Allowed f u v) (k : u^2 < f) :
    ∃ w d e, TwoNodes f u v w d e := by
  let a := (v-u*f)/(f-u^2)
  let b := (u*v-f^2)/(f-u^2)
  have t := sub_pos.mpr k
  have bp : 0 ≤ b := div_nonneg (sub_nonneg.mpr h.middle) t.le
  have i : a*u-b = f := by unfold a b; field_simp; ring
  have j : a*f-b*u = v := by unfold a b; field_simp; ring
  have m : a*v-b*f ≤ 1 := by
    unfold a b
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← sub_div,div_le_iff₀ t]
    linarith only [h.gram]
  obtain ⟨d,e,p,q,r,l,o⟩ := find_nodes h.u_nn bp (show u^2-a*u+b < 0 by linarith only [i,k])
  let w := (e-u)/(e-d)
  have z := sub_pos.mpr (q.trans r)
  have f0 : nodes w d e 0 = 1 := by simp [nodes]
  have f1 : nodes w d e 1 = u := by unfold w nodes; field_simp; ring
  have f2 : nodes w d e 2 = f := by
    rw [node_recurrence w l o 0,f0,f1,mul_one,i]
  have f3 : nodes w d e 3 = v := by
    rw [node_recurrence w l o 1,f1,f2,j]
  refine ⟨w,d,e,p,(q.trans r).le,(div_pos (sub_pos.mpr r) z).le,
    (div_le_one z).mpr (by linarith only [q]),f1,f2,f3,?_⟩
  rw [node_recurrence w l o 2,f2,f3]
  exact m

theorem build_nodes (h : Allowed f u v) :
    ∃ w d e, TwoNodes f u v w d e := by
  rcases h.square.eq_or_lt with k|k
  · have x : v = u*f := by
      have e := h.gram
      rw [k,sub_self,zero_mul] at e
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm e (sq_nonneg _)))
    have l : u^4 ≤ 1 := by
      rw [show u^4 = (u^2)^2 by ring,k]
      exact pow_le_one₀ h.f_nn h.f_le
    refine ⟨1,u,u,h.u_nn,le_rfl,zero_le_one,le_rfl,?_,?_,?_,?_⟩
    · simp [nodes]
    · simpa [nodes] using k
    · simp [nodes,x,← k,pow_succ]
      ring
    simpa [nodes] using l
  exact assemble h k

end
end Theory.OverlapDimension
end

/- math/OverlapDiagonals.lean -/
section
/-!
# Explicit diagonal states from a two-point measure

The third coordinate carries only the shortfall of the fourth
moment. All powers have positive exponents, also on a zero entry.
-/
namespace Theory.OverlapDimension
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] {f u v a b d e w t : ℝ}

open Matrix StrongSubadditivity RenyiRange
open scoped ComplexOrder MatrixOrder

def lawP (w : ℝ) : Fin 3 → ℝ := ![w,1-w,0]
def lawQ (w d e : ℝ) : Fin 3 → ℝ := ![w*d^4,(1-w)*e^4,1-nodes w d e 4]

theorem diagonal_density {P : Fin 3 → ℝ} (p : ∀ i, 0 ≤ P i) (q : ∑ i, P i = 1) :
    (diagR P).PosSemidef ∧ (diagR P).trace = 1 := by
  constructor
  · apply Matrix.PosSemidef.diagonal
    intro i
    exact Complex.nonneg_iff.mpr ⟨p i,rfl⟩
  rw [diagR,trace_diagonal,← Complex.ofReal_sum,q,Complex.ofReal_one]

theorem lawP_state (p : 0 ≤ w) (q : w ≤ 1) :
    (diagR (lawP w)).PosSemidef ∧ (diagR (lawP w)).trace = 1 := by
  apply diagonal_density
  · intro i
    fin_cases i
    · exact p
    · exact sub_nonneg.mpr q
    exact le_rfl
  simp [lawP,Fin.sum_univ_succ]

theorem lawQ_state (p : 0 ≤ w) (q : w ≤ 1) (k : nodes w d e 4 ≤ 1) :
    (diagR (lawQ w d e)).PosSemidef ∧ (diagR (lawQ w d e)).trace = 1 := by
  apply diagonal_density
  · intro i
    fin_cases i
    · exact mul_nonneg p (by positivity : 0 ≤ d^4)
    · exact mul_nonneg (sub_nonneg.mpr q) (by positivity : 0 ≤ e^4)
    exact sub_nonneg.mpr k
  simp [lawQ,nodes,Fin.sum_univ_succ]
  ring

theorem coordinate (p : 0 ≤ w) (q : 0 ≤ d) :
    √w*√(w*d^4) = w*d^2 ∧
    w^(3/4:ℝ)*(w*d^4)^(1/4:ℝ) = w*d ∧
    (w*d^4)^(3/4:ℝ)*w^(1/4:ℝ) = w*d^3 := by
  have a : w^(3/4:ℝ)*w^(1/4:ℝ) = w := by
    change w^(3/4:ℝ) * fourth w = w
    rw [← (fourth_prop p).2.2.2,← pow_succ,(fourth_prop p).2.1]
  refine ⟨?_,?_,?_⟩
  · rw [Real.sqrt_mul p,← mul_assoc,Real.mul_self_sqrt p,
      show d^4 = (d^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
  · rw [Real.mul_rpow p (by positivity),← mul_assoc,a,
      ← Real.rpow_natCast_mul q,show (↑(4:ℕ):ℝ)*(1/4) = 1 by norm_num,Real.rpow_one]
  rw [Real.mul_rpow p (by positivity),mul_right_comm,a,
    ← Real.rpow_natCast_mul q,show (↑(4:ℕ):ℝ)*(3/4) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]

theorem compute (x : 0 ≤ d) (y : 0 ≤ e) (p : 0 ≤ w) (q : w ≤ 1) :
    quantumAffinity (diagR (lawP w)) (diagR (lawQ w d e)) = nodes w d e 2 ∧
    petz (diagR (lawP w)) (diagR (lawQ w d e)) (3/4) = nodes w d e 1 ∧
    petz (diagR (lawQ w d e)) (diagR (lawP w)) (3/4) = nodes w d e 3 := by
  obtain ⟨a,b,c⟩ := coordinate p x
  obtain ⟨i,j,k⟩ := coordinate (sub_nonneg.mpr q) y
  rw [quantumAffinity,diagonal_product,diagonal_reading,diagonal_reading,
    directed,directed,show 1-(3/4:ℝ) = 1/4 by norm_num]
  simp only [Fin.sum_univ_succ,lawP,lawQ,Matrix.cons_val_zero,Matrix.cons_val_succ,
    a,b,c,i,j,k,one_mul,Real.zero_rpow (by norm_num : (3/4:ℝ) ≠ 0),
    Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0),Real.sqrt_zero,mul_zero,zero_mul]
  simp [nodes]

end
end Theory.OverlapDimension
end

/- math/OverlapLimits.lean -/
section
/-!
# Necessary conditions on three readings in every dimension

The same matrix eigenbases represent all three readings, including
when either state has a kernel.
-/
namespace Theory.OverlapDimension
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

open Matrix StrongSubadditivity RenyiRange
open scoped ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ : Matrix ι ι ℂ}

theorem necessary (p : ρ.PosSemidef) (q : σ.PosSemidef) (t : ρ.trace = 1) (u : σ.trace = 1) :
    Allowed (quantumAffinity ρ σ) (petz ρ σ (3/4)) (petz σ ρ (3/4)) := by
  obtain ⟨P,Q,W,h,k,_,_,n,_,d⟩ := eig_sum p q t u
  have x i := fourth_prop (h i)
  have y i := fourth_prop (k i)
  apply gram_allowed (fun i : ι × ι => W i.2 i.1)
    (fun i => fourth (P i.2)) (fun i => fourth (Q i.1))
    (fun i => n i.2 i.1) (fun i => (x i.2).1) (fun i => (y i.1).1)
  · have e := d id (fun _ => 1)
    rw [cfc_id ℝ ρ p.isHermitian.isSelfAdjoint,cfc_const_one ℝ σ,Matrix.mul_one,t] at e
    simpa only [Fintype.sum_prod_type,fun i => (x i).2.1,id_eq,mul_one,Complex.one_re] using e.symm
  · have e := d (fun _ => 1) id
    rw [cfc_id ℝ σ q.isHermitian.isSelfAdjoint,cfc_const_one ℝ ρ,Matrix.one_mul,u] at e
    simpa only [Fintype.sum_prod_type,fun j => (y j).2.1,id_eq,one_mul,Complex.one_re] using e.symm
  · rw [petz,power,power,show 1-(3/4:ℝ) = 1/4 by norm_num,d,Fintype.sum_prod_type]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by
      rw [(x i).2.2.2]
      rfl
  · rw [quantumAffinity,d,Fintype.sum_prod_type]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [(x i).2.2.1,(y j).2.2.1]
  rw [petz,Matrix.trace_mul_comm,power,power,show 1-(3/4:ℝ) = 1/4 by norm_num,d,
    Fintype.sum_prod_type]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by
    rw [(y j).2.2.2]
    rfl

end
end Theory.OverlapDimension
end

/- math/OverlapRange.lean -/
section
/-!
# Complete finite-dimensional test at the quarter orders

All admissible triples come from two diagonal three-dimensional
density matrices, including every equality case.
-/
namespace Theory.OverlapDimension
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

open Matrix StrongSubadditivity RenyiRange
open scoped ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ : Matrix ι ι ℂ}

def possible {n : Type*} [Fintype n] [DecidableEq n]
    (X Y : Matrix n n ℂ) (f u v : ℝ) :=
  X.PosSemidef ∧ Y.PosSemidef ∧ X.trace = 1 ∧ Y.trace = 1 ∧
    quantumAffinity X Y = f ∧ petz X Y (3/4) = u ∧ petz Y X (3/4) = v

theorem qutrit_iff {f u v : ℝ} :
    (∃ X Y : Matrix (Fin 3) (Fin 3) ℂ, X*Y = Y*X ∧ possible X Y f u v) ↔ Allowed f u v := by
  constructor
  · rintro ⟨_,_,_,p,q,t,h,rfl,rfl,rfl⟩
    exact necessary p q t h
  intro g
  obtain ⟨w,d,e,h,k,p,q,i,j,l,c⟩ := build_nodes g
  have a := lawP_state p q
  have b := lawQ_state p q c
  obtain ⟨m,n,o⟩ := compute h (h.trans k) p q
  refine ⟨_,_,?_,a.1,b.1,a.2,b.2,m.trans j,n.trans i,o.trans l⟩
  simp only [diagR,diagonal_mul_diagonal]
  congr 1
  ext z
  exact mul_comm _ _

theorem compress_three (p : ρ.PosSemidef) (q : σ.PosSemidef) (t : ρ.trace = 1) (u : σ.trace = 1) :
    ∃ X Y : Matrix (Fin 3) (Fin 3) ℂ, X*Y = Y*X ∧
      possible X Y (quantumAffinity ρ σ) (petz ρ σ (3/4)) (petz σ ρ (3/4)) :=
  qutrit_iff.mpr (necessary p q t u)

end
end Theory.OverlapDimension
end

/- math/OverlapCells.lean -/
section
/-!
# A dimension test from the orders one quarter, one half and three quarters

Here a and b are fourth roots of eigenvalues. The residual is
nonnegative for arbitrary spectra and admits two useful stronger
bounds in different parts of the qubit domain.
-/
namespace Theory.OverlapDimension
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

variable {a b f u v : ℝ}

def cell (a b : ℝ) := a*b*(3*a-4*b)^2

theorem cell_nn (p : 0 ≤ a) (q : 0 ≤ b) : 0 ≤ cell a b :=
  mul_nonneg (mul_nonneg p q) (sq_nonneg _)

theorem cell_mid (p : 0 ≤ a) (u : a ≤ 1) (q : 1/4 ≤ b) :
    9/20*a^4-a^2*b^2 ≤ cell a b := by
  have h : 0 ≤ a*(b-a/4)*(3*a-4*b)^2 :=
    mul_nonneg (mul_nonneg p (by linarith only [u,q])) (sq_nonneg _)
  unfold cell
  linarith only [h,sq_nonneg (a*(3*a-5*b))]

theorem cell_high (p : 0 ≤ a) (u : a ≤ 1) (q : 399/400 ≤ b) (v : b ≤ 1) :
    49/50*(a^2*b^2) ≤ cell a b := by
  have i : 99/100 ≤ 4*b-3*a := by linarith only [u,q]
  have j : 49/50 ≤ (3*a-4*b)^2 := by
    have k := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 99/100) i 2
    linarith only [k]
  have m := mul_nonneg p (show 0 ≤ b by linarith only [q])
  have r : a*b ≤ 1 := mul_le_one₀ u (by linarith only [q]) v
  have d : a^2*b^2 ≤ a*b := by
    rw [← mul_pow,sq]
    exact mul_le_of_le_one_right m r
  rw [cell,mul_comm (a*b)]
  exact mul_le_mul j d (by positivity) (sq_nonneg _)

theorem low_root (p : 0 ≤ a) (u : a ≤ 1) (q : 0 ≤ b) (v : b < 1/4) :
    a^2*b^2 ≤ 1/16 := by
  have h := pow_le_pow_left₀ q v.le 2
  have i := pow_le_pow_left₀ p u 2
  linarith only [mul_le_mul i h (sq_nonneg b) (by norm_num)]

theorem opposite_root (p : 0 ≤ a) (q : 0 ≤ b) (u : a < 1/4) (v : a^4+b^4 = 1) :
    399/400 ≤ b := by
  by_contra! h
  linarith only [pow_le_pow_left₀ p u.le 4,pow_le_pow_left₀ q h.le 4,v]

theorem noise {f u v : ℝ} (h : (1-3/200)*(1/4) ≤ f)
    (p : u ≤ (1+3/200)*(1/3)) (q : v ≤ (1+3/200)*(3/16)) :
    9*u+16*v-24*f < min (9/20-f) (49/50*(f-1/16)) := by
  rw [lt_min_iff]
  constructor <;> linarith only [h,p,q]

end
end Theory.OverlapDimension
end

/- math/OverlapTable.lean -/
section
/-!
# Sharp separation of a three-level example from qubit data

No row may contain a negative transition weight. The normalization
of each column bounds how much affinity can come from a small
eigenvalue of the second state.
-/
namespace Theory.OverlapDimension
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical


structure Table where
  x : Fin 2 → ℝ
  y : Fin 2 → ℝ
  w : Fin 2 → Fin 2 → ℝ
  lo : ∀ i, 0 ≤ x i
  hi : ∀ i, x i ≤ 1
  low : ∀ j, 0 ≤ y j
  high : ∀ j, y j ≤ 1
  nn : ∀ i j, 0 ≤ w i j
  col : ∀ j, ∑ i, w i j = 1
  mass : ∑ j, ∑ i, w i j * x i ^4 = 1
  spectrum : y 0 ^ 4 + y 1 ^ 4 = 1

namespace Table

variable (D : Table)

def F (j : Fin 2) := ∑ i, D.w i j * (D.x i ^2 * D.y j ^2)
def T (j : Fin 2) := ∑ i, D.w i j * cell (D.x i) (D.y j)
def overlap := ∑ j, D.F j
def penalty := ∑ j, D.T j

theorem penalty_nn (j) : 0 ≤ D.T j :=
  sum_nonneg fun i _ => mul_nonneg (D.nn i j) (cell_nn (D.lo i) (D.low j))

theorem all_mid (h : ∀ j, 1/4 ≤ D.y j) : 9/20 - D.overlap ≤ D.penalty := by
  have e : 9/20 - D.overlap =
      ∑ j, ∑ i, D.w i j * (9/20*D.x i ^4-D.x i ^2*D.y j ^2) := by
    calc
      _ = 9/20*(∑ j, ∑ i, D.w i j * D.x i ^4) - ∑ j, D.F j := by
        rw [D.mass,mul_one,overlap]
      _ = _ := by
        rw [mul_sum,← sum_sub_distrib]
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum,F,← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by ring
  rw [e]
  exact sum_le_sum fun j _ => sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (cell_mid (D.lo i) (D.hi i) (h j)) (D.nn i j)

theorem small {j : Fin 2} (h : D.y j < 1/4) : D.F j ≤ 1/16 := by
  calc
    _ ≤ ∑ i, D.w i j * (1/16) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (low_root (D.lo i) (D.hi i) (D.low j) h) (D.nn i j)
    _ = _ := by rw [← sum_mul,D.col,one_mul]

theorem large {j : Fin 2} (h : 399/400 ≤ D.y j) : 49/50*D.F j ≤ D.T j := by
  rw [F,mul_sum,T]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (cell_high (D.lo i) (D.hi i) h (D.high j)) (D.nn i j)

theorem qubit_floor :
    min (9/20-D.overlap) (49/50*(D.overlap-1/16)) ≤ D.penalty := by
  by_cases h : ∀ j, 1/4 ≤ D.y j
  · exact min_le_of_left_le (D.all_mid h)
  push Not at h
  obtain ⟨j,k⟩ := h
  apply min_le_of_right_le
  rw [overlap,Fin.sum_univ_two,penalty,Fin.sum_univ_two]
  fin_cases j
  · have m := D.large (opposite_root (D.low 0) (D.low 1) k D.spectrum)
    have b : D.y 0 < 1/4 := k
    linarith only [m,D.small b,D.penalty_nn 0]
  have m := D.large (opposite_root (D.low 1) (D.low 0) k ((add_comm _ _).trans D.spectrum))
  have b : D.y 1 < 1/4 := k
  linarith only [m,D.small b,D.penalty_nn 1]

end Table

end
end Theory.OverlapDimension
end

/- math/OverlapSmall.lean -/
section
/-!
# A second qubit inequality for small overlaps

The small eigenvalue contributes at most the square of the forward
reading. In the other column the fourth root is at least five sixths.
-/
namespace Theory.OverlapDimension
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical


namespace Table

variable (D : Table)

def U := ∑ j, ∑ i, D.w i j * (D.x i ^ 3 * D.y j)
def Vcol (j) := ∑ i, D.w i j * (D.x i * D.y j ^ 3)
def V := ∑ j, D.Vcol j

theorem Vcol_nn (j : Fin 2) : 0 ≤ D.Vcol j :=
  sum_nonneg fun i _ => mul_nonneg (D.nn i j) (mul_nonneg (D.lo i) (pow_nonneg (D.low j) _))

theorem min_le_forward (j : Fin 2) (h : ∀ k, D.y j ≤ D.y k) : D.y j ≤ D.U := by
  calc
    _ = ∑ k, ∑ i, D.w i k * (D.x i^4 * D.y j) := by
      simp_rw [← mul_assoc,← sum_mul,D.mass,one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun k _ => sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left ?_ (D.nn i k)
      exact mul_le_mul (pow_le_pow_of_le_one (D.lo i) (D.hi i) (by decide : 3 ≤ 4))
        (h k) (D.low j) (pow_nonneg (D.lo i) _)

theorem min_column (j : Fin 2) (h : ∀ k, D.y j ≤ D.y k) : D.F j ≤ D.U^2 := by
  calc
    _ ≤ ∑ i, D.w i j * D.y j ^2 := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (D.nn i j)
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (D.lo i) (D.hi i))
    _ = D.y j ^2 := by rw [← sum_mul,D.col,one_mul]
    _ ≤ _ := pow_le_pow_left₀ (D.low j) (D.min_le_forward j h) _

theorem max_column (j : Fin 2) (h : 1/2 ≤ D.y j ^4) : D.F j ≤ 6/5 * D.V := by
  have l : 5/6 ≤ D.y j := by
    by_contra! k
    linarith only [h,pow_le_pow_left₀ (D.low j) k.le 4]
  have e : D.Vcol j ≤ D.V := single_le_sum (f:=D.Vcol)
    (fun k _ => D.Vcol_nn k) (mem_univ j)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 6/5))
  rw [Vcol,mul_sum,F]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm (6/5:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (D.nn i j)
  have u : D.x i ≤ 6/5*D.y j := by linarith only [l,D.hi i]
  linarith only [mul_le_mul_of_nonneg_left u (mul_nonneg (D.lo i) (sq_nonneg (D.y j)))]

theorem simple : D.overlap ≤ D.U^2 + 6/5 * D.V := by
  rw [overlap,Fin.sum_univ_two]
  rcases le_total (D.y 0) (D.y 1) with h|h
  · have e : 1/2 ≤ D.y 1 ^4 := by
      linarith only [pow_le_pow_left₀ (D.low 0) h 4,D.spectrum]
    exact add_le_add (D.min_column 0 (by intro j; fin_cases j; exact le_rfl; exact h))
      (D.max_column 1 e)
  have e : 1/2 ≤ D.y 0 ^4 := by
    linarith only [pow_le_pow_left₀ (D.low 1) h 4,D.spectrum]
  rw [add_comm (D.F 0)]
  exact add_le_add (D.min_column 1 (by intro j; fin_cases j; exact h; exact le_rfl))
    (D.max_column 0 e)

end Table

end
end Theory.OverlapDimension
end

/- math/OverlapQubit.lean -/
section
/-!
# A necessary inequality for every pair of qubit states

Combining transition weights in both eigenbases allows for arbitrary
relative orientation. The hypotheses include singular states.
-/
namespace Theory.OverlapDimension
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

open Matrix StrongSubadditivity RenyiRange
open scoped ComplexOrder MatrixOrder
variable {ρ σ : Matrix (Fin 2) (Fin 2) ℂ}

theorem convert_table (p : ρ.PosSemidef) (q : σ.PosSemidef) (t : ρ.trace = 1) (u : σ.trace = 1) :
    ∃ D : Table, D.overlap = quantumAffinity ρ σ ∧
      D.U = petz ρ σ (3/4) ∧ D.V = petz σ ρ (3/4) ∧ D.penalty =
      9*petz ρ σ (3/4) + 16*petz σ ρ (3/4) - 24*quantumAffinity ρ σ := by
  obtain ⟨P,Q,W,h,k,r,s,n,c,d⟩ := eig_sum p q t u
  have l (i) : P i ≤ 1 := (single_le_sum (f:=P) (fun j _ => h j) (mem_univ i)).trans_eq r
  have j (i) : Q i ≤ 1 := (single_le_sum (f:=Q) (fun j _ => k j) (mem_univ i)).trans_eq s
  have x i := fourth_prop (h i)
  have y i := fourth_prop (k i)
  have m : ∑ b, ∑ a, W a b * fourth (P a) ^4 = 1 := by
    have e := d id (fun _ => 1)
    rw [cfc_id ℝ ρ p.isHermitian.isSelfAdjoint,cfc_const_one ℝ σ,Matrix.mul_one,t] at e
    simpa only [fun i => (x i).2.1,id_eq,mul_one,Complex.one_re] using e.symm
  have o : fourth (Q 0)^4 + fourth (Q 1)^4 = 1 := by
    rw [(y 0).2.1,(y 1).2.1,← Fin.sum_univ_two]
    exact s
  let D : Table := ⟨fourth ∘ P,fourth ∘ Q,W,fun i => (x i).1,
    fun i => Real.rpow_le_one (h i) (l i) (by norm_num),
    fun i => (y i).1,fun i => Real.rpow_le_one (k i) (j i) (by norm_num),n,c,m,o⟩
  have a : D.overlap = quantumAffinity ρ σ := by
    rw [quantumAffinity,d]
    unfold Table.overlap Table.F
    simp only [D,Function.comp_apply,fun i => (x i).2.2.1,fun j => (y j).2.2.1]
  refine ⟨D,a,?_,?_,?_⟩
  · rw [petz,power,power,show 1-(3/4:ℝ) = 1/4 by norm_num,d,Table.U]
    exact sum_congr rfl fun b _ => sum_congr rfl fun i _ => by
      change W i b * (fourth (P i)^3 * fourth (Q b)) = _
      rw [(x i).2.2.2]
      rfl
  · rw [petz,Matrix.trace_mul_comm,power,power,show 1-(3/4:ℝ) = 1/4 by norm_num,d,Table.V]
    exact sum_congr rfl fun b _ => sum_congr rfl fun i _ => by
      change W i b * (fourth (P i) * fourth (Q b)^3) = _
      rw [(y b).2.2.2]
      rfl
  rw [petz,petz,Matrix.trace_mul_comm (power σ _),power,power,power,power,
    show 1-(3/4:ℝ) = 1/4 by norm_num,d,d,← a]
  rw [Table.penalty,Table.overlap,mul_sum,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [Table.T,Table.F,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  simp only [D,Function.comp_apply,cell,← (x a).2.2.2,← (y b).2.2.2]
  change W a b * _ = 9*(W a b*(fourth (P a)^3*fourth (Q b))) +
    16*(W a b*(fourth (P a)*fourth (Q b)^3)) - _
  ring

theorem floor (p : ρ.PosSemidef) (q : σ.PosSemidef) (t : ρ.trace = 1) (u : σ.trace = 1) :
    min (9/20-quantumAffinity ρ σ) (49/50*(quantumAffinity ρ σ-1/16)) ≤
      9*petz ρ σ (3/4) + 16*petz σ ρ (3/4) - 24*quantumAffinity ρ σ := by
  obtain ⟨D,i,_,_,j⟩ := convert_table p q t u
  simpa only [i,j] using D.qubit_floor

theorem witness (p : ρ.PosSemidef) (q : σ.PosSemidef) (t : ρ.trace = 1) (u : σ.trace = 1)
    (a : (1-3/200)*(1/4) ≤ quantumAffinity ρ σ)
    (b : petz ρ σ (3/4) ≤ (1+3/200)*(1/3))
    (c : petz σ ρ (3/4) ≤ (1+3/200)*(3/16)) : False :=
  (floor p q t u).not_gt (noise a b c)


theorem qubit (p : ρ.PosSemidef) (q : σ.PosSemidef) (t : ρ.trace = 1) (u : σ.trace = 1) :
    0 ≤ petz ρ σ (3/4) ∧
      quantumAffinity ρ σ ≤ petz ρ σ (3/4)^2 + 6/5*petz σ ρ (3/4) := by
  obtain ⟨D,i,j,k,_⟩ := convert_table p q t u
  rw [← i,← j,← k]
  exact ⟨sum_nonneg fun a _ => sum_nonneg fun b _ => mul_nonneg (D.nn b a)
    (mul_nonneg (pow_nonneg (D.lo b) _) (D.low a)),D.simple⟩

end
end Theory.OverlapDimension
end

/- math/OverlapThree.lean -/
section
/-!
# A diagonal qutrit pair with explicit exact readings

Only the first outcome is shared. The two other outcomes account
for the remaining mass of the respective states.
-/
namespace Theory.OverlapDimension
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

open Matrix StrongSubadditivity RenyiRange
open scoped ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ : Matrix ι ι ℂ}

def first : Fin 3 → ℝ := ![4/9,5/9,0]
def second : Fin 3 → ℝ := ![9/64,0,55/64]

theorem product_eval {a b : ℝ} (p : 0 < a) (q : 0 < b) (e : a*b = 1/16) :
    a ^ (3/4:ℝ) * b ^ (1/4:ℝ) = √a / 2 := by
  have z : ((1/16:ℝ) ^ (1/4:ℝ)) = 1/2 := by
    rw [show (1/16:ℝ) = (1/2)^4 by norm_num,
      ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num
  rw [show (3/4:ℝ) = (1/2)+(1/4) by ring,Real.rpow_add p,mul_assoc,← Real.mul_rpow p.le q.le,
    e,z,Real.sqrt_eq_rpow]
  ring

theorem first_state : (diagR first).PosSemidef ∧ (diagR first).trace = 1 := by
  constructor
  · apply Matrix.PosSemidef.diagonal
    intro i
    have p : 0 ≤ first i := by fin_cases i <;> norm_num [first]
    exact Complex.nonneg_iff.mpr ⟨p,rfl⟩
  rw [diagR,trace_diagonal,← Complex.ofReal_sum]
  norm_num [first,Fin.sum_univ_succ]

theorem second_state : (diagR second).PosSemidef ∧ (diagR second).trace = 1 := by
  constructor
  · apply Matrix.PosSemidef.diagonal
    intro i
    have p : 0 ≤ second i := by fin_cases i <;> norm_num [second]
    exact Complex.nonneg_iff.mpr ⟨p,rfl⟩
  rw [diagR,trace_diagonal,← Complex.ofReal_sum]
  norm_num [second,Fin.sum_univ_succ]

theorem qutrit :
    quantumAffinity (diagR first) (diagR second) = 1/4 ∧
    petz (diagR first) (diagR second) (3/4) = 1/3 ∧
    petz (diagR second) (diagR first) (3/4) = 3/16 := by
  have a := product_eval (by norm_num : (0:ℝ) < 4/9) (by norm_num : (0:ℝ) < 9/64) (by norm_num)
  have b := product_eval (by norm_num : (0:ℝ) < 9/64) (by norm_num : (0:ℝ) < 4/9) (by norm_num)
  have c : √(4/9:ℝ) = 2/3 := by rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
  have d : √(9/64:ℝ) = 3/8 := by rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
  rw [quantumAffinity,diagonal_product,diagonal_reading,diagonal_reading,
    directed,directed,show 1-(3/4:ℝ) = 1/4 by norm_num]
  simp only [Fin.sum_univ_succ,first,second,Matrix.cons_val_zero,Matrix.cons_val_succ,
    a,b,c,d,one_mul,Real.zero_rpow (by norm_num : (3/4:ℝ) ≠ 0),
    Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0),Real.sqrt_zero,mul_zero,zero_mul]
  norm_num

end
end Theory.OverlapDimension
end

/- math/OverlapFamily.lean -/
section
/-!
# A continuum of three-level sources

Only the shared component changes the three overlaps. It has
probability r in the first state and r^5 in the second.
-/
namespace Theory.OverlapDimension
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

open Matrix StrongSubadditivity RenyiRange
open scoped ComplexOrder MatrixOrder
variable {ρ σ : Matrix (Fin 2) (Fin 2) ℂ}

variable {r : ℝ}

def sourceP (r : ℝ) : Fin 3 → ℝ := ![r,1-r,0]
def sourceQ (r : ℝ) : Fin 3 → ℝ := ![r^5,0,1-r^5]

theorem stateP (p : 0 < r) (q : r ≤ 1) :
    (diagR (sourceP r)).PosSemidef ∧ (diagR (sourceP r)).trace = 1 := by
  constructor
  · apply Matrix.PosSemidef.diagonal
    intro i
    have h : 0 ≤ sourceP r i := by
      fin_cases i
      · exact p.le
      · exact sub_nonneg.mpr q
      exact le_rfl
    exact Complex.nonneg_iff.mpr ⟨h,rfl⟩
  rw [diagR,trace_diagonal,← Complex.ofReal_sum]
  simp [sourceP,Fin.sum_univ_succ]

theorem stateQ (p : 0 < r) (q : r ≤ 1) :
    (diagR (sourceQ r)).PosSemidef ∧ (diagR (sourceQ r)).trace = 1 := by
  constructor
  · apply Matrix.PosSemidef.diagonal
    intro i
    have h : 0 ≤ sourceQ r i := by
      fin_cases i
      · exact (pow_pos p 5).le
      · exact le_rfl
      exact sub_nonneg.mpr (pow_le_one₀ p.le q)
    exact Complex.nonneg_iff.mpr ⟨h,rfl⟩
  rw [diagR,trace_diagonal,← Complex.ofReal_sum]
  simp [sourceQ,Fin.sum_univ_succ]

theorem family (p : 0 < r) :
    quantumAffinity (diagR (sourceP r)) (diagR (sourceQ r)) = r^3 ∧
    petz (diagR (sourceP r)) (diagR (sourceQ r)) (3/4) = r^2 ∧
    petz (diagR (sourceQ r)) (diagR (sourceP r)) (3/4) = r^4 := by
  have a : r^(3/4:ℝ) * (r^5)^(1/4:ℝ) = r^2 := by
    rw [← Real.rpow_natCast_mul p.le,← Real.rpow_add p]
    norm_num
  have b : (r^5)^(3/4:ℝ) * r^(1/4:ℝ) = r^4 := by
    rw [← Real.rpow_natCast_mul p.le,← Real.rpow_add p,
      show (↑(5:ℕ):ℝ)*(3/4)+1/4 = ↑(4:ℕ) by norm_num,Real.rpow_natCast]
  have c : √r * √(r^5) = r^3 := by
    rw [← Real.sqrt_mul p.le,show r*r^5 = (r^3)^2 by ring,Real.sqrt_sq (pow_pos p _).le]
  rw [quantumAffinity,diagonal_product,diagonal_reading,diagonal_reading,
    directed,directed,show 1-(3/4:ℝ) = 1/4 by norm_num]
  simp only [Fin.sum_univ_succ,sourceP,sourceQ,Matrix.cons_val_zero,Matrix.cons_val_succ,
    a,b,c,one_mul,Real.zero_rpow (by norm_num : (3/4:ℝ) ≠ 0),
    Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0),Real.sqrt_zero,mul_zero,zero_mul]
  simp

end
end Theory.OverlapDimension
end

/- math/OverlapRobust.lean -/
section
/-!
# Qubit exclusion at any prescribed relative error below one

The construction varies with the error budget. The overlaps
approach zero as the tolerance increases. Only one side of each
reported interval is needed for rejection.
-/
namespace Theory.OverlapDimension
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

open Matrix StrongSubadditivity RenyiRange
open scoped ComplexOrder MatrixOrder
variable {ρ σ : Matrix (Fin 2) (Fin 2) ℂ}

variable {r δ : ℝ}

theorem reject (p : ρ.PosSemidef) (q : σ.PosSemidef) (t : ρ.trace = 1) (u : σ.trace = 1)
    (k : 0 < r) (e : ((1+δ)^2+6/5*(1+δ))*r < 1-δ)
    (a : (1-δ)*r^3 ≤ quantumAffinity ρ σ)
    (b : petz ρ σ (3/4) ≤ (1+δ)*r^2)
    (c : petz σ ρ (3/4) ≤ (1+δ)*r^4) : False := by
  obtain ⟨n,w⟩ := qubit p q t u
  have h := (a.trans w).trans (add_le_add (pow_le_pow_left₀ n b 2)
    (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ) ≤ 6/5)))
  linarith only [h,mul_lt_mul_of_pos_right e (pow_pos k 3)]

theorem half_error (p : ρ.PosSemidef) (q : σ.PosSemidef) (t : ρ.trace = 1) (u : σ.trace = 1)
    (a : (1-1/2)*(1/729) ≤ quantumAffinity ρ σ)
    (b : petz ρ σ (3/4) ≤ (1+1/2)*(1/81))
    (c : petz σ ρ (3/4) ≤ (1+1/2)*(1/6561)) : False := by
  apply reject (r:=1/9) (δ:=1/2) p q t u (by norm_num) (by norm_num)
  · linarith only [a]
  · linarith only [b]
  linarith only [c]

theorem relative (d : 0 ≤ δ) (l : δ < 1) :
    ∃ X Y : Matrix (Fin 3) (Fin 3) ℂ,
      X.PosSemidef ∧ Y.PosSemidef ∧ X.trace = 1 ∧ Y.trace = 1 ∧ X*Y = Y*X ∧
      0 < quantumAffinity X Y ∧ 0 < petz X Y (3/4) ∧ 0 < petz Y X (3/4) ∧
      ∀ ρ σ : Matrix (Fin 2) (Fin 2) ℂ, ρ.PosSemidef → σ.PosSemidef →
        ρ.trace = 1 → σ.trace = 1 →
        (1-δ)*quantumAffinity X Y ≤ quantumAffinity ρ σ →
        petz ρ σ (3/4) ≤ (1+δ)*petz X Y (3/4) →
        petz σ ρ (3/4) ≤ (1+δ)*petz Y X (3/4) → False := by
  let r := (1-δ)/7
  have k : 0 < r := div_pos (sub_pos.mpr l) (by norm_num)
  have z : r ≤ 1 := by unfold r; linarith only [d]
  have e : ((1+δ)^2 + 6/5*(1+δ))*r < 1-δ := by
    have h : (1+δ)^2 + 6/5*(1+δ) < 7 := by
      have m := pow_le_pow_left₀ (show 0 ≤ 1+δ by positivity)
        (show 1+δ ≤ 2 by linarith) 2
      linarith only [m,l]
    exact (mul_lt_mul_of_pos_right h k).trans_eq (by unfold r; ring)
  obtain ⟨a,b,c⟩ := family k
  refine ⟨_,_,(stateP k z).1,(stateQ k z).1,(stateP k z).2,(stateQ k z).2,?_,
    (pow_pos k 3).trans_eq a.symm,(pow_pos k 2).trans_eq b.symm,
    (pow_pos k 4).trans_eq c.symm,fun ρ σ p q t u => ?_⟩
  · simp only [diagR,diagonal_mul_diagonal]
    congr 1
    ext i
    exact mul_comm _ _
  rw [a,b,c]
  exact reject p q t u k e

end
end Theory.OverlapDimension
end

/- math/OverlapBoundary.lean -/
section
/-!
# Two observations can be moved to the boundary

The missing reading can always be chosen to make the Gram
determinant zero. This also holds when the missing entry is the
affinity.
-/
namespace Theory.OverlapDimension
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] {f u v a b d e w t : ℝ}

def boundary (f u v : ℝ) := (v-u*f)^2 = (f-u^2)*(1-f^2)

def det (f u v : ℝ) := (f-u^2)*(1-f^2) - (v-u*f)^2

theorem Allowed.swap (h : Allowed f u v) : Allowed f v u := by
  have i : (u-v*f)^2 ≤ (f-v^2)*(1-f^2) := by linarith only [h.gram]
  have k : v^2 ≤ f := by
    rcases h.f_le.eq_or_lt with rfl|p
    · have n := h.gram
      norm_num at n
      have e : v = u := by nlinarith only [n,sq_nonneg (v-u)]
      rw [e]
      exact h.square
    have d := sub_pos.mpr (pow_lt_one₀ h.f_nn p (by decide : (2:ℕ) ≠ 0))
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left ((sq_nonneg _).trans i) d)
  exact ⟨h.f_nn,h.f_le,h.v_nn,h.u_nn,k,by rw [mul_comm]; exact h.middle,i⟩

theorem fix_fu (h : Allowed f u v) :
    ∃ z, Allowed f u z ∧ boundary f u z := by
  let z := u*f + √((f-u^2)*(1-f^2))
  have p : 0 ≤ (f-u^2)*(1-f^2) :=
    mul_nonneg (sub_nonneg.mpr h.square) (sub_nonneg.mpr (pow_le_one₀ h.f_nn h.f_le))
  have r : v ≤ z := by
    have i := Real.sqrt_le_sqrt h.gram
    rw [Real.sqrt_sq_eq_abs] at i
    exact sub_le_iff_le_add'.mp ((le_abs_self _).trans i)
  have q : boundary f u z := by
    unfold z boundary
    rw [add_sub_cancel_left,Real.sq_sqrt p]
  exact ⟨z,⟨h.f_nn,h.f_le,h.u_nn,h.v_nn.trans r,h.square,h.middle.trans
    (mul_le_mul_of_nonneg_left r h.u_nn),le_of_eq q⟩,q⟩

theorem fix_uv (h : Allowed f u v) :
    ∃ z, Allowed z u v ∧ boundary z u v := by
  have c : Continuous (fun z => det z u v) := by unfold det; fun_prop
  have d : det (u^2) u v ≤ 0 := by rw [det,sub_self,zero_mul,zero_sub]; exact neg_nonpos.mpr (sq_nonneg _)
  obtain ⟨z,k,e⟩ := intermediate_value_Icc h.square c.continuousOn
    (show (0:ℝ) ∈ Set.Icc (det (u^2) u v) (det f u v) from ⟨d,sub_nonneg.mpr h.gram⟩)
  have n := (sq_nonneg u).trans k.1
  have b : boundary z u v := (sub_eq_zero.mp e).symm
  exact ⟨z,⟨n,k.2.trans h.f_le,h.u_nn,h.v_nn,k.1,
    (pow_le_pow_left₀ n k.2 2).trans h.middle,le_of_eq b⟩,b⟩

end
end Theory.OverlapDimension
end

/- math/OverlapTwo.lean -/
section
/-!
# Commuting qubits from a vanishing Gram determinant

If the first variance is positive the fourth moment of the two
nodes is exactly one. If it vanishes, use one shared component and
one additional component in the second state.
-/
namespace Theory.OverlapDimension
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] {f u v a b d e w t : ℝ}

open Matrix StrongSubadditivity RenyiRange
open scoped ComplexOrder MatrixOrder

def binary (f u v : ℝ) :=
  ∃ X Y : Matrix (Fin 2) (Fin 2) ℂ, X*Y = Y*X ∧ possible X Y f u v

theorem of_two {P Q : Fin 2 → ℝ}
    (p : ∀ i, 0 ≤ P i) (q : ∀ i, 0 ≤ Q i) (k : P 0 + P 1 = 1) (l : Q 0 + Q 1 = 1)
    (a : √(P 0)*√(Q 0)+√(P 1)*√(Q 1) = f)
    (b : P 0^(3/4:ℝ)*Q 0^(1/4:ℝ)+P 1^(3/4:ℝ)*Q 1^(1/4:ℝ) = u)
    (c : Q 0^(3/4:ℝ)*P 0^(1/4:ℝ)+Q 1^(3/4:ℝ)*P 1^(1/4:ℝ) = v) : binary f u v := by
  have m {A : Fin 2 → ℝ} (h : A 0 + A 1 = 1) : (diagR A).trace = 1 := by
    rw [diagR,trace_diagonal,← Complex.ofReal_sum,Fin.sum_univ_two,h,Complex.ofReal_one]
  refine ⟨diagR P,diagR Q,?_,Matrix.PosSemidef.diagonal (fun i =>
    Complex.nonneg_iff.mpr ⟨p i,rfl⟩),Matrix.PosSemidef.diagonal
    (fun i => Complex.nonneg_iff.mpr ⟨q i,rfl⟩),m k,m l,?_,?_,?_⟩
  · simp only [diagR,diagonal_mul_diagonal]
    congr 1
    ext i
    exact mul_comm _ _
  · rw [quantumAffinity,diagonal_product,Fin.sum_univ_two]
    exact a
  · rw [diagonal_reading,directed,Fin.sum_univ_two,show 1-(3/4:ℝ)=1/4 by norm_num,
      one_mul,one_mul,b]
  rw [diagonal_reading,directed,Fin.sum_univ_two,show 1-(3/4:ℝ)=1/4 by norm_num,
    one_mul,one_mul,c]

theorem nodes_binary (m : TwoNodes f u v w d e) (k : nodes w d e 4 = 1) : binary f u v := by
  obtain ⟨x,y,p,q,h,i,j,_⟩ := m
  have z := x.trans y
  have r := sub_nonneg.mpr q
  let P : Fin 2 → ℝ := ![w,1-w]
  let Q : Fin 2 → ℝ := ![w*d^4,(1-w)*e^4]
  obtain ⟨a,b,c⟩ := coordinate p x
  obtain ⟨l,s,t⟩ := coordinate r z
  refine of_two (P:=P) (Q:=Q) (fun n => ?_) (fun n => ?_) (by simp [P]) k ?_ ?_ ?_
  · fin_cases n
    · exact p
    exact r
  · fin_cases n
    · exact mul_nonneg p (by positivity)
    exact mul_nonneg r (by positivity)
  · rw [show √(P 0)*√(Q 0) = w*d^2 from a,show √(P 1)*√(Q 1) = (1-w)*e^2 from l]
    exact i
  · have m := congrArg₂ (· + ·) b s
    exact m.trans (by simpa only [nodes,pow_one] using h)
  exact (congrArg₂ (· + ·) c t).trans j

theorem single_binary (h : Allowed f u v) (k : u^2 = f) : binary f u v := by
  have b := h.gram
  rw [k,sub_self,zero_mul] at b
  have a : v = u*f := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm b (sq_nonneg _)))
  have m : 0 ≤ 1-u^4 := by
    rw [show u^4 = (u^2)^2 by ring,k]
    exact sub_nonneg.mpr (pow_le_one₀ h.f_nn h.f_le)
  have n := h.u_nn
  let P : Fin 2 → ℝ := ![1,0]
  let Q : Fin 2 → ℝ := ![1*u^4,1-u^4]
  obtain ⟨r,s,t⟩ := coordinate zero_le_one n
  refine of_two (P:=P) (Q:=Q) (fun i => ?_) (fun i => ?_) (by norm_num [P]) (by simp [Q])
    ?_ ?_ ?_
  · fin_cases i <;> norm_num [P]
  · fin_cases i
    · change 0 ≤ 1*u^4; positivity
    exact m
  · rw [show P 1 = 0 from rfl,Real.sqrt_zero,zero_mul,add_zero]
    exact r.trans ((one_mul _).trans k)
  · rw [show P 1 = 0 from rfl,Real.zero_rpow (by norm_num),zero_mul,add_zero]
    exact s.trans (one_mul _)
  rw [show P 1 = 0 from rfl,Real.zero_rpow (by norm_num),mul_zero,add_zero]
  exact t.trans (by rw [a,← k]; ring)

end
end Theory.OverlapDimension
end

/- math/OverlapMinimal.lean -/
section
/-!
# Every two of the three readings can be matched by commuting qubits

The pair of states used for a two-reading match may depend on
the omitted reading.
-/
namespace Theory.OverlapDimension
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] {f u v a b d e w t : ℝ}

open Matrix RenyiRange
open scoped ComplexOrder MatrixOrder

theorem fourth_identity (d e w : ℝ) :
    (nodes w d e 2-(nodes w d e 1)^2)*(nodes w d e 4-(nodes w d e 2)^2) =
      (nodes w d e 3-nodes w d e 1*nodes w d e 2)^2 := by
  unfold nodes
  ring

theorem boundary_binary (h : Allowed f u v) (k : boundary f u v) : binary f u v := by
  rcases h.square.eq_or_lt with m|m
  · exact single_binary h m
  obtain ⟨w,d,e,g⟩ := build_nodes h
  have l := fourth_identity d e w
  have ⟨_,_,_,_,a,b,c,_⟩ := g
  rw [a,b,c,k] at l
  exact nodes_binary g (sub_left_inj.mp (mul_left_cancel₀ (sub_pos.mpr m).ne' l))

theorem all_pairs (h : Allowed f u v) :
    (∃ z, binary f u z) ∧ (∃ z, binary f z v) ∧ (∃ z, binary z u v) := by
  obtain ⟨a,m,n⟩ := fix_fu h
  obtain ⟨b,o,p⟩ := fix_fu h.swap
  obtain ⟨c,i,j⟩ := fix_uv h
  refine ⟨⟨a,boundary_binary m n⟩,⟨b,boundary_binary o.swap ?_⟩,⟨c,boundary_binary i j⟩⟩
  unfold boundary at p ⊢
  linarith only [p]

theorem minimal [DecidableEq ι] (ρ σ : Matrix ι ι ℂ)
    (p : ρ.PosSemidef) (q : σ.PosSemidef) (x : ρ.trace = 1) (y : σ.trace = 1) :
    (∃ z, binary (quantumAffinity ρ σ) (petz ρ σ (3/4)) z) ∧
    (∃ z, binary (quantumAffinity ρ σ) z (petz σ ρ (3/4))) ∧
    (∃ z, binary z (petz ρ σ (3/4)) (petz σ ρ (3/4))) :=
  all_pairs (necessary p q x y)

end
end Theory.OverlapDimension
end

/- Named claims in the paper. -/
#check Theory.OverlapDimension.qutrit_iff
#check Theory.OverlapDimension.compress_three
#check Theory.OverlapDimension.minimal
#check Theory.OverlapDimension.witness
#check Theory.OverlapDimension.relative
#check Theory.OverlapDimension.half_error
#check Theory.OverlapDimension.Bands.dimension
#check Theory.OverlapDimension.Bands.Orders.sharp

#print axioms Theory.OverlapDimension.qutrit_iff
#print axioms Theory.OverlapDimension.compress_three
#print axioms Theory.OverlapDimension.minimal
#print axioms Theory.OverlapDimension.witness
#print axioms Theory.OverlapDimension.relative
#print axioms Theory.OverlapDimension.half_error
#print axioms Theory.OverlapDimension.Bands.dimension
#print axioms Theory.OverlapDimension.Bands.Orders.sharp
