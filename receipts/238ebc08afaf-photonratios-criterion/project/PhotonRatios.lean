import Mathlib

/-!
# PhotonRatios

Source revision: https://github.com/kuprel/physics-lean/tree/adea852dae7b83f2e16bb6fd43adadd630dc578d/lean/math
The modules below follow dependency order, with imports collected above.
Each source block keeps its own scope. The closing checks name the results.
-/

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

/- math/HolographyBenchmarks.lean -/
section
/-!
# Completed mathematical benchmarks for holography and clocks

The original names are preserved for the solution and axiom checks.
These finite-model results carry no open-question IDs.
-/
open Filter Set
open scoped Topology ComplexOrder
noncomputable section
namespace UnsolvedTargets

/-! ## Finite-rank singlets and scalar return probabilities

Each question specifies a reduced model. In particular the Wick sum
below is a free-field test for a proposed extension of the two-point
dictionary. The interacting theories in U23 have additional requirements.
-/

namespace SingletProbe

/-- The first two legs belong to insertion 0 and the last two to insertion 1. -/
def slot : Fin 4 → Fin 2 := ![0,0,1,1]

abbrev Propagator := Fin 2 → Fin 2 → ℂ

/-- Every bijection of the four incoming legs with the four outgoing
legs contributes its propagators provided the colours agree. -/
def wick (D : ℕ) (G : Propagator) : ℂ :=
  (∑ σ : Equiv.Perm (Fin 4), ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
    ∏ i : Fin 4, if ![a,b] (slot i) = ![c,e] (slot (σ i))
      then G (slot i) (slot (σ i)) else 0) / (2*(D:ℂ))^2

def free (G : Propagator) := (G 0 0 * G 1 1)^2 + (G 0 1 * G 1 0)^2

def cross (G : Propagator) := G 0 0 * G 1 1 * G 0 1 * G 1 0

end SingletProbe

/-- Solved singlet-four-point. See `Theory.SingletFour.solution` in `SingletFourPoint.lean`.

What correction to a free bulk scalar is forced by the first nontrivial
four-point test? Take D = N²−1 independent free complex components with
N ≥ 2. At two incoming and two outgoing sites insert the quadratic singlet
∑ₐ φₐ²/√(2D) and its conjugate. Let Gᵢⱼ be the constituent propagator
from incoming i to outgoing j. Sum all 24 Wick bijections with matching
colours. Prove that after subtracting (G₀₀G₁₁)² + (G₀₁G₁₀)² the answer
is (4/D)G₀₀G₁₁G₀₁G₁₀. Characterize exactly when the correction vanishes. -/
def singletFourPoint : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ G : SingletProbe.Propagator,
    let D := N^2-1
    SingletProbe.wick D G - SingletProbe.free G = 4/(D:ℂ)*SingletProbe.cross G ∧
    (SingletProbe.wick D G = SingletProbe.free G ↔ SingletProbe.cross G = 0)

namespace ScalarProbe
open scoped InnerProductSpace Quaternion

/-- x is the squared sine of half the time or angular separation.
u is the squared spatial radius on the future unit hyperboloid. -/
def signal (d : ℕ) (u x : ℝ) := ((1+u*x)^(2*d))⁻¹

def fitted (d : ℕ) (B : ℝ) := (B⁻¹) ^ (1/(2*(d:ℝ))) - 1
def curve (d : ℕ) (B x : ℝ) := signal d (fitted d B) x
def separation (d : ℕ) (B x : ℝ) := curve (d+1) B x - curve d B x

/-- The reference B at x = 1 is exact. A single decoder must work for
every dimension on both sides of the cut, for every allowed error. -/
def decodes (d : ℕ) (B x ε : ℝ) : Prop :=
  ∃ cutoff : Set ℝ, ∀ j : ℕ, 2 ≤ j → ∀ u : ℝ, 0 < u → signal j u 1 = B →
    ∀ y : ℝ, |y - signal j u x| ≤ ε → (y ∈ cutoff ↔ j ≤ d)

structure Clock where
  d : ℕ
  valid : 2 ≤ d
  u : ℝ
  positive : 0 < u
  step : ℝ
  branch : step ∈ Ioo 0 Real.pi
  distinct : Real.cos (3*step) ≠ 1

def Clock.read (a : Clock) (n : ℕ) :=
  signal a.d a.u ((1-Real.cos (n*a.step))/2)

structure Shell (n : ℕ) where
  d : ℕ
  valid : 2 ≤ d
  u : ℝ
  positive : 0 < u
  axis : Fin n → ℍ
  unit : ∀ i, ‖axis i‖ = 1
  distinct : Function.Injective axis

def Shell.table {n : ℕ} (a : Shell n) (i j : Fin n) :=
  signal a.d a.u ((1-⟪a.axis i,a.axis j⟫_ℝ)/2)

def Shell.distance {n : ℕ} (a : Shell n) (i j : Fin n) :=
  Real.arcosh (1+a.u*(1-⟪a.axis i,a.axis j⟫_ℝ))

end ScalarProbe

open ScalarProbe in
/-- Solved scalar-resolution. See `Theory.ScalarSeparation.solution` in `ScalarOptimum.lean`.

For scalar packets let P(d,u,x) = (1+ux)^(−2d), where d ≥ 2 is an integer,
u > 0 is the squared spatial radius on the unit hyperboloid and x is the
squared sine of half the time or angular separation. Fix the exact
reference return B = P(d,u,1) in (0,1). Write Fⱼ(x) = P(j,B^(−1/(2j))−1,x).
For any cut d and 0 < x < 1, prove a single reading with absolute error
at most ε distinguishes all j ≤ d from all j > d exactly when
2ε < F_{d+1}(x)−F_d(x). Prove this gap has a unique maximizing separation
x in (0,1) over the full interval [0,1]. -/
def scalarResolution : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ B ∈ Ioo (0:ℝ) 1,
    (∀ x ∈ Ioo (0:ℝ) 1, 0 < separation d B x ∧
      ∀ ε : ℝ, 0 ≤ ε → (decodes d B x ε ↔ 2*ε < separation d B x)) ∧
    ∃ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, y ≠ x → separation d B y < separation d B x

/-- Solved three-return-clock. See `Theory.ThreeReturns.solution` in `ThreeReturnClock.lean`.

With P from the scalar resolution problem, sample one packet after n equal steps of unknown duration θ.
The nth return is P(d,u,(1−cos(nθ))/2). Assume 0 < θ < π and cos(3θ) ≠ 1
so that the first four phases including launch are distinct. Prove that
returns 1, 2 and 3 determine d, u and θ and hence all later returns.
Exhibit two different dimensions with the same first two readings and
different third readings. -/
def threeReturnClock : Prop :=
  (∀ a b : ScalarProbe.Clock, a.read 1 = b.read 1 → a.read 2 = b.read 2 →
    a.read 3 = b.read 3 → a.d = b.d ∧ a.u = b.u ∧ a.step = b.step ∧
      ∀ n, a.read n = b.read n) ∧
  ∃ a b : ScalarProbe.Clock, a.d ≠ b.d ∧ a.read 1 = b.read 1 ∧ a.read 2 = b.read 2 ∧
    a.read 3 ≠ b.read 3

/-- Solved six-state-geometry. See `Theory.SixStateGeometry.solution` in `SixStateGeometry.lean`.

Place six distinct directions vᵢ on the unit three-sphere in ℝ⁴. At a
common unknown u > 0 measure all P(d,u,(1−vᵢ·vⱼ)/2), with unknown integer
d ≥ 2. Prove that any two such fits have the same d and the same labelled
hyperbolic distances arcosh(1+u(1−vᵢ·vⱼ)). Give a five-point ambiguity
changing both the dimension and the distance table. No center is supplied. -/
def sixStateGeometry : Prop :=
  (∀ a b : ScalarProbe.Shell 6, a.table = b.table →
    a.d = b.d ∧ a.distance = b.distance) ∧
  ∃ a b : ScalarProbe.Shell 5, a.table = b.table ∧ a.d ≠ b.d ∧ a.distance ≠ b.distance

/-! ## Emissions in the reduced droplet model -/

namespace DropletProbe
open MeasureTheory

/-- Norm of a projected vacancy with charge k, including the vacuum k = 0. -/
def column (N k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k+1),
    (-1:ℝ)^j * (Nat.factorial (N-k+j):ℝ) / ((N:ℝ)^j * Nat.factorial j)

def allowed (N : ℕ) (s : Finset (ℕ × ℕ)) :=
  ∀ z ∈ s, 2 ≤ z.2 ∧ z.2 ≤ z.1 ∧ z.1 ≤ N ∧ z.1-z.2 ≠ 1

def moment (μ : Measure ℝ) (i : ℕ) := ∫ x, x^i ∂μ

/-- The radial variable is |z|². A gain per order absorbs all
charge-independent normalizations of the corresponding probe. -/
def fits (N : ℕ) (s : Finset (ℕ × ℕ)) : Prop :=
  ∃ μ : Measure ℝ, ∃ g : ℕ → ℝ, (∀ᵐ x ∂μ, 0 ≤ x) ∧
    (∀ j : ℕ, Integrable (fun x => x^j) μ ∧ 0 < moment μ j) ∧ (∀ q, 0 < g q) ∧
    ∀ z ∈ s, g z.2 * (moment μ (N-z.1+z.2) / moment μ (N-z.1)) =
      column N (z.1-z.2) / column N z.1

end DropletProbe

open DropletProbe in
/-- Solved droplet-moment-threshold. See `Theory.Droplet.MomentFit.solution` in `DropletThreshold.lean`.

For 2 ≤ q ≤ k ≤ N with k−q ≠ 1, the projected vacancy power in units
depending only on q is H_{k−q}/H_k, with
H_k = ∑_{j=0}^k (−1)^j (N−k+j)!/(N^j j!). Include the vacuum endpoint.
Can one positive measure on x = |z|² ≥ 0, with finite positive moments
Mⱼ of every order, fit the selected powers as g_q M_{N−k+q}/M_{N−k}
for one positive gain per order? Prove or refute these sharp thresholds.
Every set fits at ranks 2 through 6, but at most seven readings suffice
to rule out a fit at rank 7. One reading always fits. Every pair fits
below rank 26, where the pair (6,2), (5,2) first rules out a fit. -/
def dropletMomentThreshold : Prop :=
  (∀ N : ℕ, 2 ≤ N → ∀ s, allowed N s →
    (N ≤ 6 ∨ s.card ≤ 1 ∨ (N < 26 ∧ s.card ≤ 2)) → fits N s) ∧
  (∃ s, allowed 7 s ∧ s.card ≤ 7 ∧ ¬fits 7 s) ∧
  ¬fits 26 {(6,2),(5,2)}

namespace HeightProbe

/-- A normalized radial matrix element. The window for an emission
of order q has exponent q+2. Exponent zero gives a constant factor. -/
structure Window where
  degree : ℕ
  exponent : ℕ

def Window.value (w : Window) (h : ℝ) :=
  (∫ x : ℝ in Ioi 0, x^w.degree * Real.exp (-x) *
    ((1+x/h^2)⁻¹)^w.exponent) / (Nat.factorial w.degree : ℝ)

def Window.loss (w : Window) := (w.exponent:ℝ)*(w.degree+1:ℝ)

/-- A product of a direct and a split emission contains three windows. -/
structure Term where
  coeff : ℝ
  a : Window
  b : Window
  c : Window

def Term.loss (t : Term) := t.a.loss + t.b.loss + t.c.loss

structure Product where
  terms : List Term
  balanced : (terms.map Term.coeff).sum = 1

def Product.value (p : Product) (h : ℝ) :=
  (p.terms.map (fun t => t.coeff * (t.a.value h * t.b.value h * t.c.value h))).sum

def Product.slope (p : Product) := (p.terms.map (fun t => -t.coeff*t.loss)).sum
def Product.budget (p : Product) := (p.terms.map (fun t => |t.coeff| * (1+t.loss)^2)).sum

def distinguish (P ε : ℝ) : Prop :=
  Disjoint (Icc (P-ε) (P+ε)) (Icc (1-ε) (1+ε))

end HeightProbe

open HeightProbe in
/-- Solved finite-height-resolution. See `Theory.RadialEnvelope.solution` in `RadialResolution.lean`.

In the droplet detector compare the products of one direct and one split
amplitude for the two assignments of incoming charges. Normalize each
product to one at infinite height. Model each by a finite signed sum
of terms b W₁W₂W₃ with ∑ b = 1 and
W_{m,p}(h) = ∫₀^∞ x^m exp(−x)(1+x/h²)^(−p) dx / m!, m,p ≥ 0 integers.
A probe of order q uses p = q+2. For each term set L = ∑ᵢ pᵢ(mᵢ+1).
Let c > 0 be the difference of the two slopes −∑ bL, and let M be one
plus the sum of |b|(1+L)² over both products. For h > 0 with h² ≥ 16M,
prove both products are nonzero and their squared ratio P satisfies
|P−1−2c/h²| ≤ E = 2000M²/h⁴. For absolute error ε on either hypothesis,
certify separation from the far-field value 1 if 2ε < 2c/h²−E and
indistinguishability for some allowed observation if 2ε ≥ 2c/h²+E. -/
def finiteHeightResolution : Prop :=
  ∀ X Y : HeightProbe.Product, 0 < X.slope - Y.slope →
    let c := X.slope - Y.slope
    let M := 1 + X.budget + Y.budget
    ∀ h : ℝ, 0 < h → 16*M ≤ h^2 →
      let P := (X.value h / Y.value h)^2
      let E := 2000*M^2/h^4
      X.value h ≠ 0 ∧ Y.value h ≠ 0 ∧ |P-1-2*c/h^2| ≤ E ∧
      ∀ ε : ℝ, 0 ≤ ε →
        (2*ε < 2*c/h^2-E → distinguish P ε) ∧
        (2*c/h^2+E ≤ 2*ε → ¬distinguish P ε)

/-! ## Finite precision for moving and gravitating clocks -/

namespace MovingProbe

/-- One normal Jacobi channel. A and B are the two fundamental solutions.
The launch direction and speed are fixed by the choice of channel. -/
structure Run (h : ℝ) where
  K : ℝ → ℝ
  A : ℝ → ℝ
  B : ℝ → ℝ
  v : ℝ → ℝ
  w : ℝ → ℝ
  t : ℝ
  time : t ∈ Icc h (2*h)
  start : A 0 = 1 ∧ B 0 = 0 ∧ v 0 = 0 ∧ w 0 = 1
  bounded : ∀ s ∈ Icc 0 (2*h), |K s| ≤ 1
  variation : ∀ s ∈ Icc 0 (2*h), ∀ r ∈ Icc 0 (2*h), |K s-K r| ≤ |s-r|
  motion : ∀ s ∈ Icc 0 (2*h), HasDerivAt A (v s) s ∧ HasDerivAt B (w s) s ∧
    HasDerivAt v (-(K s)*A s) s ∧ HasDerivAt w (-(K s)*B s) s

abbrev Report := ℝ × ℝ

/-- Observations are in units of −log(probability)/π. -/
def Run.reports {h : ℝ} (r : Run h) (ε : ℝ) (x : Report) : Prop :=
  let C := r.A r.t ^ 2 + r.B r.t ^ 2
  |x.1-C| ≤ ε ∧ |x.2-(C+1+2*r.B r.t)| ≤ ε

def density {h : ℝ} (rest tilted : Run h) := tilted.K 0 - 4*rest.K 0

def succeeds (h ε R : ℝ) : Prop :=
  ∃ f : Report → Report → ℝ, ∀ a b : Run h, ∀ x y, a.reports ε x → b.reports ε y →
    |f x y - density a b| ≤ R

end MovingProbe

/-- Solved moving-clock-density. See `Theory.JacobiBounds.solution` in `JacobiAmbiguity.lean`.

Two independent scalar Jacobi probes at rest and in the oblique launch
of the spherical model read the density combination K₂(0)−4K₁(0).
In each channel |K| ≤ 1 and K is 1-Lipschitz on [0,2h]. Let A,B solve
y″ = −Ky with initial data (1,0) and (0,1). At an unknown time t in [h,2h]
read A(t)²+B(t)² and A(t)²+B(t)²+1+2B(t), in units of −log(probability)/π.
For 0 < h ≤ 1/1000 and absolute error ε in [0,h²] per cost, prove the
sharp order r = h+ε/h². Construct a decoder with worst error at most
4096r and prove no decoder can guarantee error at most r/1000000. -/
def movingClockDensity : Prop :=
  ∀ h : ℝ, 0 < h → h ≤ 1/1000 → ∀ ε ∈ Icc (0:ℝ) (h^2),
    let r := h + ε/h^2
    MovingProbe.succeeds h ε (4096*r) ∧ ¬MovingProbe.succeeds h ε (r/1000000)

namespace ExpandingProbe

/-- The source fractions are fixed by the two calibrated spin preparations. -/
structure Parameters where
  κ : ℝ
  Λ : ℝ
  k : ℝ
  matter : κ ∈ Icc 2 4
  vacuum : |Λ| ≤ 1/100
  curvature : |k| ≤ 1/100

def Parameters.speedSq (p : Parameters) (a : ℝ) :=
  (p.κ*(18/25*a+7/25) + p.Λ*a^4)/3 - p.k*a^2

/-- The independent variable is conformal time. No coordinate times
are supplied to the observer. -/
structure History (p : Parameters) where
  a : ℝ → ℝ
  τ : ℝ → ℝ
  start : a 0 = 1 ∧ τ 0 = 0
  evolves : ∀ x ∈ Icc (0:ℝ) (1/4), a x ∈ Icc 1 2 ∧
    HasDerivAt a (Real.sqrt (p.speedSq (a x))) x ∧ HasDerivAt τ (a x) x

def times (x : Fin 3 → ℝ) :=
  ∀ i, x i ∈ Icc ((2*(i.val:ℝ)+1)/32) ((2*(i.val:ℝ)+2)/32)

def fringe (p x : ℝ) := 1-2*p*(1-p)*(1-Real.cos x)

def close {p q : Parameters} (A : History p) (B : History q) (x y : Fin 3 → ℝ) (ε : ℝ) :=
  ∀ i, |fringe (7/25) (x i) - fringe (7/25) (y i)| ≤ ε ∧
    |fringe (24/25) (3/4*A.τ (x i)) - fringe (24/25) (3/4*B.τ (y i))| ≤ ε

end ExpandingProbe

open ExpandingProbe in
/-- Solved three-constant-recovery. See `Theory.ExpandingHistory.solution` in `ThreeConstantRecovery.lean`.

Can two gravitating clocks distinguish matter coupling κ, vacuum term Λ
and spatial curvature k with a uniform linear error bound? Take 2 ≤ κ ≤ 4,
|Λ|,|k| ≤ 1/100. In conformal time x in [0,1/4] start at a = 1, τ = 0
and solve τ′ = a, a′ = √((κ(18a/25+7/25)+Λa⁴)/3−ka²), with 1 ≤ a ≤ 2.
Prove existence for every parameter triple. Take one unknown time in
each of [1,2]/32, [3,4]/32 and [5,6]/32. At each observe the two returns
F(7/25,x), F(24/25,3τ/4), where F(p,z)=1−2p(1−p)(1−cos z).
Prove that whenever two such six-entry tables differ by at most ε
per entry, even with different event times, the sum of absolute changes
in κ, Λ and k is at most Cε for one finite C independent of both fits. -/
def threeConstantRecovery : Prop :=
  (∀ p : Parameters, Nonempty (History p)) ∧
  ∃ C : ℝ, 0 < C ∧ ∀ p q : Parameters, ∀ A : History p, ∀ B : History q,
    ∀ x y, times x → times y → ∀ ε : ℝ, 0 ≤ ε → ExpandingProbe.close A B x y ε →
      |p.κ-q.κ| + |p.Λ-q.Λ| + |p.k-q.k| ≤ C*ε

end UnsolvedTargets
end
end

/- math/DropletCellSeries.lean -/
section
/-!
# Removing the independent translation oscillator

Use the generating series of squared moments with two factorials.
Adding one complex Gaussian coordinate of variance t convolves
the coefficients with exp(tX). The inverse is exp(-tX). This
identity is formal at every degree and needs no convergence input.
-/
namespace Theory.Droplet.Cell
noncomputable section
set_option autoImplicit false
open PowerSeries Finset

def series (w : ℕ → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (fun j => w j / (j.factorial:ℝ)^2)

def shift (t : ℝ) (w : ℕ → ℝ) (q : ℕ) :=
  ∑ r ∈ range (q+1), t^r / r.factorial * (q.descFactorial r:ℝ)^2 * w (q-r)

theorem series_coeff (w : ℕ → ℝ) (j : ℕ) :
    coeff j (series w) = w j / (j.factorial:ℝ)^2 := coeff_mk _ _

theorem series_injective : Function.Injective series := by
  intro w v e
  funext j
  have d := congrArg (coeff j) e
  rw [series_coeff,series_coeff] at d
  exact (div_left_inj' (by positivity : (j.factorial:ℝ)^2 ≠ 0)).mp d

theorem series_shift (t : ℝ) (w : ℕ → ℝ) :
    series (shift t w) = rescale t (exp ℝ) * series w := by
  ext q
  rw [series_coeff,shift,sum_div,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro r hr
  rw [coeff_rescale,coeff_exp,series_coeff,map_div₀,map_one,map_natCast]
  rw [← Nat.factorial_mul_descFactorial (mem_range_succ_iff.mp hr),Nat.cast_mul]
  have c : 0 < (q.descFactorial r:ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (mem_range_succ_iff.mp hr)
  field_simp

theorem compose (t u : ℝ) (w : ℕ → ℝ) :
    shift t (shift u w) = shift (t+u) w := by
  apply series_injective
  rw [series_shift,series_shift,series_shift,← mul_assoc,exp_mul_exp_eq_exp_add]

theorem unchanged (w : ℕ → ℝ) : shift 0 w = w := by
  apply series_injective
  rw [series_shift,rescale_zero,RingHom.comp_apply,constantCoeff_exp,map_one,one_mul]

theorem inverse (t : ℝ) (w : ℕ → ℝ) : shift (-t) (shift t w) = w := by
  rw [compose,neg_add_cancel,unchanged]

theorem recover {t : ℝ} {v w : ℕ → ℝ} :
    shift t v = w ↔ v = shift (-t) w := by
  constructor
  · rintro rfl
    exact (inverse _ _).symm
  rintro rfl
  rw [compose,add_neg_cancel,unchanged]

theorem shift_choose (t : ℝ) (w : ℕ → ℝ) (q : ℕ) :
    shift t w q = ∑ r ∈ range (q+1),
      (q.choose r:ℝ)^2 * r.factorial * t^r * w (q-r) := by
  apply sum_congr rfl
  intro r _
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  field_simp

end
end Theory.Droplet.Cell
end

/- math/DropletVacancySeries.lean -/
section
/-!
# Translation on a finite ladder

Multiplication of the ordinary generating series by exp(tX)
accounts for the independent displacement oscillator. At fixed
charge this is a finite sum. The reverse map replaces t by -t.
-/
namespace Theory.Droplet.Vacancy
noncomputable section
set_option autoImplicit false
open PowerSeries Finset

def series (u : ℕ → ℝ) : PowerSeries ℝ := PowerSeries.mk u

def shift (t : ℝ) (u : ℕ → ℝ) (k : ℕ) :=
  ∑ r ∈ range (k+1), t^r / r.factorial * u (k-r)

def raw (N k : ℕ) : ℝ := if k ≤ N then ↑(N-k).factorial else 0

def weight (N : ℕ) := shift (-(N:ℝ)⁻¹) (raw N)

theorem series_shift (t : ℝ) (u : ℕ → ℝ) :
    series (shift t u) = rescale t (exp ℝ) * series u := by
  ext k
  rw [series,series,coeff_mk,shift,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro r _
  rw [coeff_rescale,coeff_exp,coeff_mk]
  simp [div_eq_mul_inv,mul_comm]

theorem compose (s t : ℝ) (u : ℕ → ℝ) : shift s (shift t u) = shift (s+t) u := by
  have d : series (shift s (shift t u)) = series (shift (s+t) u) := by
    rw [series_shift,series_shift,series_shift,← mul_assoc,exp_mul_exp_eq_exp_add]
  funext k
  simpa only [series,coeff_mk] using congrArg (coeff k) d

theorem recover {s : ℝ} {u v : ℕ → ℝ} : shift s v = u ↔ v = shift (-s) u := by
  have e (w : ℕ → ℝ) : shift 0 w = w := by
    funext k
    rw [shift,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · simp
    intro r _ p
    simp [zero_pow p]
  constructor
  · rintro rfl
    rw [compose,neg_add_cancel,e]
  rintro rfl
  rw [compose,add_neg_cancel,e]

theorem local_recover {s : ℝ} {u v : ℕ → ℝ} {N : ℕ} :
    (∀ k ≤ N, shift s v k = u k) ↔ ∀ k ≤ N, v k = shift (-s) u k := by
  have cong (t : ℝ) (f g : ℕ → ℝ) (e : ∀ k ≤ N, f k = g k) (k : ℕ) (h : k ≤ N) :
      shift t f k = shift t g k := by
    apply sum_congr rfl
    intro r _
    rw [e (k-r) (by omega)]
  constructor
  · intro h k d
    rw [← cong (-s) _ _ h k d,← recover.mp (rfl : shift s v = shift s v)]
  intro h k d
  rw [cong s _ _ h k d,recover.mpr (rfl : shift (-s) u = shift (-s) u)]

end
end Theory.Droplet.Vacancy
end

/- math/DropletVacancyPositive.lean -/
section
/-!
# Positivity after eliminating translation from a vacancy

The absolute values in the inverse transform decrease. Once
the charge exceeds one the first decrease is strict. The
charge-one state has zero norm and disappears from the space.
-/
namespace Theory.Droplet.Vacancy
noncomputable section
set_option autoImplicit false
open Finset

def term (N k r : ℕ) := ((N-k+r).factorial:ℝ) / ((N:ℝ)^r * r.factorial)

theorem alternating (f : ℕ → ℝ) (n : ℕ) (p : ∀ j, 0 ≤ f j)
    (d : ∀ j < n, f (j+1) ≤ f j) :
    f 0 - f 1 ≤ ∑ j ∈ range (n+1), (-1:ℝ)^j * f j ∧
    ∑ j ∈ range (n+1), (-1:ℝ)^j * f j ≤ f 0 := by
  induction n generalizing f with
  | zero => simpa using p 1
  | succ n ih =>
    have a := ih (fun j => f (j+1)) (fun _ => p _) (fun j h => d (j+1) (by omega))
    have b : 0 ≤ ∑ j ∈ range (n+1), (-1:ℝ)^j * f (j+1) := by
      rcases n with _|n
      · simpa using p 1
      exact le_trans (sub_nonneg.mpr (d 1 (by omega))) a.1
    rw [sum_range_succ']
    simp only [pow_succ,mul_neg_one,neg_mul,sum_neg_distrib,pow_zero,one_mul]
    exact ⟨by linarith [a.2],by linarith⟩

variable {N k r : ℕ}

theorem formula (h : k ≤ N) :
    weight N k = ∑ r ∈ range (k+1), (-1:ℝ)^r * term N k r := by
  rw [weight,shift]
  apply sum_congr rfl
  intro r b
  have a := mem_range_succ_iff.mp b
  rw [raw,if_pos (by omega),show N-(k-r) = N-k+r by omega,term,neg_pow,inv_pow]
  ring

theorem decreasing (h : k ≤ N) (d : r < k) : term N k (r+1) ≤ term N k r := by
  have n : 0 < N := by omega
  have b : ((N-k+r+1:ℕ):ℝ) ≤ (N:ℝ) * ((r:ℝ)+1) := by
    exact_mod_cast (show N-k+r+1 ≤ N*(r+1) from le_trans (by omega : N-k+r+1 ≤ N)
      (Nat.le_mul_of_pos_right _ (by omega)))
  rw [term,term,← Nat.add_assoc,Nat.factorial_succ,Nat.factorial_succ r,pow_succ,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_succ r]
  field_simp
  exact b

theorem weight_zero (N : ℕ) : weight N 0 = (N.factorial:ℝ) := by
  simp [formula (Nat.zero_le N),term]

theorem weight_one (h : 0 < N) : weight N 1 = 0 := by
  rw [formula h]
  simp [sum_range_succ,term,Nat.sub_add_cancel h]
  rw [show N.factorial = N*(N-1).factorial by
    cases N with
    | zero => omega
    | succ j => simp [Nat.factorial_succ]]
  push_cast
  field_simp
  ring

theorem weight_positive (h : k ≤ N) (d : k ≠ 1) : 0 < weight N k := by
  rcases k.eq_zero_or_pos with z|v
  · rw [z,weight_zero]; positivity
  have n : 0 < N := by omega
  have b : term N k 1 < term N k 0 := by
    simp [term,Nat.factorial_succ]
    field_simp
    exact_mod_cast (show N-k+1 < N by omega)
  rw [formula h]
  exact lt_of_lt_of_le (sub_pos.mpr b)
    (alternating (term N k) k (fun _ => by unfold term; positivity) (fun _ => decreasing h)).1

theorem weight_nonneg (h : k ≤ N) : 0 ≤ weight N k := by
  by_cases d : k = 1
  · subst k; rw [weight_one h]
  exact (weight_positive h d).le

end
end Theory.Droplet.Vacancy
end

/- math/DropletMomentFit.lean -/
section
/-!
# Positive radial laws for projected vacancies

The column in the measurement problem is the translated ladder weight.
We use ordinary finite positive measures, with all moments finite and
strictly positive. Finite atomic formulas therefore give actual fits,
including when only some ratios are specified.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false
open MeasureTheory UnsolvedTargets.DropletProbe

variable {N k q i j : ℕ} {s : Finset (ℕ × ℕ)}

theorem column_eq (h : k ≤ N) : column N k = Vacancy.weight N k := by
  rw [Vacancy.formula h]
  simp only [column, Vacancy.term, mul_div_assoc]

theorem positive (h : k ≤ N) (n : k ≠ 1) : 0 < column N k := by
  rw [column_eq h]
  exact Vacancy.weight_positive h n

def target (N k q : ℕ) := column N (k-q) / column N k

theorem target_pos (a : 2 ≤ q) (b : q ≤ k) (c : k ≤ N) (d : k-q ≠ 1) :
    0 < target N k q := div_pos (positive (by omega) d) (positive c (by omega))

structure Law (μ : Measure ℝ) : Prop where
  support : ∀ᵐ x ∂μ, 0 ≤ x
  finite : ∀ j : ℕ, Integrable (fun x => x^j) μ
  pos : ∀ j, 0 < moment μ j

def Represents (m : ℕ → ℝ) := ∃ μ : Measure ℝ, Law μ ∧ ∀ j, moment μ j = m j

theorem atom {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    Represents (fun j => a*x^j) := by
  let μ := ENNReal.ofReal a • Measure.dirac x
  have f (j : ℕ) : moment μ j = a*x^j := by
    simp [moment,μ,integral_smul_measure,ENNReal.toReal_ofReal ha.le]
  refine ⟨μ,⟨?_,?_,fun j => by rw [f]; positivity⟩,f⟩
  · apply Measure.ae_smul_measure
    rw [ae_dirac_eq]
    exact hx.le
  intro j
  exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

theorem Represents.add {m n : ℕ → ℝ} (a : Represents m) (b : Represents n) :
    Represents (fun j => m j + n j) := by
  obtain ⟨μ,hμ,e⟩ := a
  obtain ⟨ν,hν,f⟩ := b
  have k (j : ℕ) : moment (μ+ν) j = m j + n j := by
    rw [← e,← f,moment,moment,moment,integral_add_measure (hμ.finite j) (hν.finite j)]
  refine ⟨μ+ν,⟨ae_add_measure_iff.mpr ⟨hμ.support,hν.support⟩,
    fun j => (hμ.finite j).add_measure (hν.finite j),?_⟩,k⟩
  intro j
  rw [k,← e,← f]
  exact add_pos (hμ.pos j) (hν.pos j)

theorem unit : Represents (fun _ => 1) := by
  simpa using (atom (a := 1) (x := 1) zero_lt_one zero_lt_one)

theorem realize {m : ℕ → ℝ} (a : Represents m) {g : ℕ → ℝ} (b : ∀ q, 0 < g q)
    (e : ∀ z ∈ s, g z.2 * (m (N-z.1+z.2) / m (N-z.1)) = target N z.1 z.2) :
    fits N s := by
  obtain ⟨μ,h,k⟩ := a
  refine ⟨μ,g,h.support,fun j => ⟨h.finite j,h.pos j⟩,b,fun z hz => ?_⟩
  rw [k,k]
  exact e z hz

theorem all_readings {m : ℕ → ℝ} (a : Represents m)
    (e : ∀ k ≤ N, k ≠ 1 → m (N-k) = column N k) (h : allowed N s) : fits N s := by
  refine realize a (g := fun _ => 1) (fun _ => zero_lt_one) ?_
  rintro ⟨k,q⟩ hz
  have u := h _ hz
  dsimp at u ⊢
  rw [one_mul,show N-k+q = N-(k-q) by omega,e _ (by omega) (by omega),
    e k (by omega) (by omega),target]

theorem gain_only (h : allowed N s) (inj : Set.InjOn Prod.snd (s : Set (ℕ × ℕ))) :
    fits N s := by
  classical
  let P := fun q => ∃ z ∈ s, z.2 = q
  let g := fun q => if e : P q then target N e.choose.1 q else 1
  have f (z : ℕ × ℕ) (hz : z ∈ s) : g z.2 = target N z.1 z.2 := by
    have p : P z.2 := ⟨z,hz,rfl⟩
    have k := inj p.choose_spec.1 hz p.choose_spec.2
    simp only [g,dif_pos p,k]
  refine realize unit (g := g) ?_ (fun z hz => by simp [f z hz])
  intro q
  by_cases e : P q
  · obtain ⟨z,hz,rfl⟩ := e
    rw [f z hz]
    exact target_pos (h z hz).1 (h z hz).2.1 (h z hz).2.2.1 (h z hz).2.2.2
  simp [g,e]

theorem singleton (h : allowed N s) (l : s.card ≤ 1) : fits N s :=
  gain_only h (fun _ ha _ hb _ => Finset.card_le_one.mp l _ ha _ hb)

end
end Theory.Droplet.MomentFit
end

/- math/SymmetricMomentsRadial.lean -/
section
/-!
# The radial moment criterion away from the zeroth moment

Tilting by the central power turns a moment law into a weighted
exponential law. A possible atom at zero vanishes under all five
positive powers.
-/
namespace Theory.SymmetricMoments
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical

open UnsolvedTargets.DropletProbe (moment)
open Droplet.MomentFit (Law Represents atom)
variable {μ : Measure ℝ} {m a b k : ℕ} {A B w t : ℝ}

def spread (μ : Measure ℝ) (m k : ℕ) :=
  √(moment μ (m-k)*moment μ (m+k)) / moment μ m

theorem terms {x : ℝ} (p : 0 ≤ x) (u : k < m) :
    x^m * exp (-((k:ℝ)*log x)) = x^(m-k) ∧
    x^m * exp ((k:ℝ)*log x) = x^(m+k) := by
  rcases p.eq_or_lt with rfl|r
  · simp [zero_pow (by omega : m ≠ 0),zero_pow (by omega : m-k ≠ 0),
      zero_pow (by omega : m+k ≠ 0)]
  rw [exp_neg,exp_nat_mul,exp_log r,pow_add]
  refine ⟨?_,rfl⟩
  rw [← div_eq_mul_inv,div_eq_iff (pow_ne_zero _ r.ne'),← pow_add,Nat.sub_add_cancel u.le]

theorem radial (l : Law μ) (u : k < m) :
    Sample μ (fun x => x^m) log k (moment μ (m-k)) (moment μ (m+k)) := by
  have lo : (fun x => x^m * exp (-((k:ℝ)*log x))) =ᵐ[μ] fun x => x^(m-k) :=
    l.support.mono fun x p => (terms p u).1
  have hi : (fun x => x^m * exp ((k:ℝ)*log x)) =ᵐ[μ] fun x => x^(m+k) :=
    l.support.mono fun x p => (terms p u).2
  exact ⟨(l.finite _).congr lo.symm,(l.finite _).congr hi.symm,
    integral_congr_ae lo,integral_congr_ae hi⟩

theorem radial_forced (l : Law μ) (p : 0 < a) (q : a < b) (u : b < m) :
    allowed a b (spread μ m a) (spread μ m b) :=
  forced (radial l (q.trans u)) (radial l u) (by exact_mod_cast p) (by exact_mod_cast q)
    (l.pos _) (l.pos _) (l.pos _) (l.pos _) (l.finite _)
    (l.support.mono fun _ h => pow_nonneg h _) (l.pos _) rfl

def powers (m : ℕ) (w t : ℝ) (j : ℕ) := mix w t ((j:ℝ)-m)

theorem realizes_powers (m : ℕ) (p : 0 < w) (q : w < 1) (t : ℝ) :
    Represents (powers m w t) := by
  have e : powers m w t = fun j => (w*exp (-(m*t)))*(exp t)^j +
      ((1-w)*exp (m*t))*(exp (-t))^j := by
    funext j
    simp only [powers,mix,← exp_nat_mul,mul_assoc,← exp_add]
    congr 3 <;> ring
  rw [e]
  exact (atom (mul_pos p (exp_pos _)) (exp_pos _)).add
    (atom (mul_pos (sub_pos.mpr q) (exp_pos _)) (exp_pos _))

theorem realize_spread (e : ∀ j, moment μ j = powers m w t j) (u : k ≤ m)
    (h : realizes (distribution w t) k A) (p : 0 < w) (q : w < 1) : spread μ m k = A := by
  obtain ⟨L,R,_,_,d,rfl⟩ := h
  have r := sample p.le q.le t k
  have x := d.low.symm.trans r.low
  have y := d.high.symm.trans r.high
  rw [spread,e,e,e,x,y,powers,powers,powers,Nat.cast_sub u,Nat.cast_add,
    sub_right_comm,sub_self,zero_sub,add_sub_cancel_left]
  have z : mix w t 0 = 1 := by simp [mix]
  rw [z,div_one]

theorem radial_complete (p : 0 < a) (q : a < b) (u : b < m) :
    (∃ μ, Law μ ∧ spread μ m a = A ∧ spread μ m b = B) ↔ allowed a b A B := by
  constructor
  · rintro ⟨_,l,rfl,rfl⟩
    exact radial_forced l p q u
  intro h
  obtain ⟨w,t,x,y,r,s⟩ := two_point (by exact_mod_cast p) (by exact_mod_cast q) h
  obtain ⟨μ,l,e⟩ := realizes_powers m x y t
  exact ⟨μ,l,realize_spread e (q.trans u).le r x y,realize_spread e u.le s x y⟩

end
end Theory.SymmetricMoments
end

/- math/SymmetricMomentsReadings.lean -/
section
/-!
# Four readings at two orders with independent unknown gains

For m > b > a > 0 the pairs have orders b-a and b. The two gains
cancel separately. No gain is required to agree across the orders.
-/
namespace Theory.SymmetricMoments
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical

open UnsolvedTargets.DropletProbe (moment)
open Droplet.MomentFit (Law Represents atom)
variable {μ : Measure ℝ} {m a b k : ℕ} {A B w t : ℝ}

variable {P Q R S x y : ℝ}

def readings (μ : Measure ℝ) (m a b : ℕ) (P Q R S : ℝ) :=
  ∃ g h : ℝ, 0 < g ∧ 0 < h ∧
    g * (moment μ (m-a)/moment μ (m-b)) = P ∧
    g * (moment μ (m+b)/moment μ (m+a)) = Q ∧
    h * (moment μ m/moment μ (m-b)) = R ∧
    h * (moment μ (m+b)/moment μ m) = S

def accepts (a b x y : ℝ) :=
  allowed a b (√(x/y)) (√(1/y))

theorem remove_gains (l : Law μ) (q : 0 < Q) (s : 0 < S) :
    readings μ m a b P Q R S ↔
      P/Q = (moment μ (m-a)*moment μ (m+a))/(moment μ (m-b)*moment μ (m+b)) ∧
      R/S = moment μ m ^ 2/(moment μ (m-b)*moment μ (m+b)) := by
  have ha := l.pos (m-a)
  have hb := l.pos (m-b)
  have hc := l.pos m
  have hd := l.pos (m+a)
  have he := l.pos (m+b)
  constructor
  · rintro ⟨g,h,u,v,rfl,rfl,rfl,rfl⟩
    constructor <;> field_simp
  rintro ⟨u,v⟩
  refine ⟨Q*moment μ (m+a)/moment μ (m+b),S*moment μ m/moment μ (m+b),
    by positivity,by positivity,?_,by field_simp,?_,by field_simp⟩
  · field_simp at u ⊢
    linarith only [u]
  field_simp at v ⊢
  linarith only [v]

theorem spread_pos (l : Law μ) (m a : ℕ) : 0 < spread μ m a :=
  div_pos (sqrt_pos.mpr (mul_pos (l.pos _) (l.pos _))) (l.pos _)

theorem spread_sq (l : Law μ) (m a : ℕ) :
    spread μ m a ^ 2 = (moment μ (m-a)*moment μ (m+a)) / (moment μ m)^2 := by
  rw [spread,div_pow,sq_sqrt (mul_pos (l.pos _) (l.pos _)).le]

theorem table_iff (l : Law μ) (p : 0 < P) (q : 0 < Q) (r : 0 < R) (s : 0 < S) :
    readings μ m a b P Q R S ↔
      spread μ m a = √(P/Q/(R/S)) ∧ spread μ m b = √(1/(R/S)) := by
  have i {u v : ℝ} (h : 0 < u) (k : 0 < v) : u = √v ↔ u^2 = v := by
    rw [← sqrt_inj (sq_nonneg u) k.le,sqrt_sq h.le]
  rw [remove_gains l q s,i (spread_pos l m a) (div_pos (div_pos p q) (div_pos r s)),
    i (spread_pos l m b) (one_div_pos.mpr (div_pos r s)),spread_sq l,spread_sq l]
  have hc := l.pos m
  have hb := l.pos (m-b)
  have he := l.pos (m+b)
  constructor
  · rintro ⟨u,v⟩
    rw [u,v]
    constructor <;> field_simp
  rintro ⟨u,v⟩
  have h : R/S = moment μ m ^ 2/(moment μ (m-b)*moment μ (m+b)) := by
    field_simp at v ⊢
    linarith only [v]
  refine ⟨?_,h⟩
  rw [h] at u
  field_simp at u ⊢
  linarith only [u]

theorem classification (ha : 0 < a) (hb : a < b) (hm : b < m)
    (p : 0 < P) (q : 0 < Q) (r : 0 < R) (s : 0 < S) :
    (∃ μ : Measure ℝ, Law μ ∧ readings μ m a b P Q R S) ↔ accepts a b (P/Q) (R/S) := by
  rw [accepts,← radial_complete ha hb hm]
  apply exists_congr
  intro μ
  exact and_congr_right fun l => table_iff l p q r s

end
end Theory.SymmetricMoments
end

/- math/PhotonStatisticsPoisson.lean -/
section
/-!
# From a mixture of Poisson laws to ordinary positive moments

For a nonnegative random intensity, n! times the probability of
count n is the nth moment of the law weighted by exp(-intensity).
All these moments are finite without moment assumptions on the input.
-/
namespace Theory.PhotonStatistics
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical
open UnsolvedTargets.DropletProbe (moment)
open Droplet.MomentFit (Law)

variable {ν : Measure ℝ} {P : ℕ → ℝ} {n m a b : ℕ}

def poisson (x : ℝ) (n : ℕ) := exp (-x) * (x^n/n.factorial)

def counts (ν : Measure ℝ) (n : ℕ) := ∫ x, poisson x n ∂ν

def data (P : ℕ → ℝ) (n : ℕ) := (n.factorial:ℝ)*P n

def mixed (P : ℕ → ℝ) :=
  ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν, 0 ≤ x) ∧ P = counts ν

def tilted (ν : Measure ℝ) := ν.withDensity (fun x => ENNReal.ofReal (exp (-x)))

theorem poisson_sum (x : ℝ) : HasSum (poisson x) 1 := by
  have e : HasSum (fun n : ℕ => x^n / n.factorial) (exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have h := e.mul_left (exp (-x))
  rw [← exp_add,neg_add_cancel,exp_zero] at h
  exact h

theorem poisson_pos {x : ℝ} (p : 0 ≤ x) (n : ℕ) : 0 ≤ poisson x n := by
  unfold poisson
  positivity

theorem finite [IsProbabilityMeasure ν] (p : ∀ᵐ x ∂ν, 0 ≤ x) (n : ℕ) :
    Integrable (fun x => poisson x n) ν := by
  refine (integrable_const (1:ℝ)).mono' (by unfold poisson; fun_prop) ?_
  filter_upwards [p] with x u
  rw [Real.norm_of_nonneg (poisson_pos u _)]
  exact le_hasSum (poisson_sum x) n fun i _ => poisson_pos u i

theorem density_meas : Measurable (fun x : ℝ => ENNReal.ofReal (exp (-x))) := by fun_prop

theorem density_eq (x : ℝ) (n : ℕ) :
    (ENNReal.ofReal (exp (-x))).toReal • x^n = (n.factorial:ℝ) * poisson x n := by
  rw [ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul,poisson]
  field_simp

theorem moment_value [IsProbabilityMeasure ν] (n : ℕ) :
    moment (tilted ν) n = data (counts ν) n := by
  rw [moment,tilted,integral_withDensity_eq_integral_toReal_smul density_meas
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),data,counts,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => density_eq x n)

theorem all_moments [IsProbabilityMeasure ν] (p : ∀ᵐ x ∂ν, 0 ≤ x) (n : ℕ) :
    Integrable (fun x => x^n) (tilted ν) := by
  rw [tilted,integrable_withDensity_iff_integrable_smul' density_meas
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact ((finite p n).const_mul (n.factorial:ℝ)).congr
    (ae_of_all _ fun x => (density_eq x n).symm)

theorem lift (h : mixed P) (u : ∀ n, 0 < P n) :
    ∃ μ, Law μ ∧ ∀ n, moment μ n = data P n := by
  obtain ⟨ν,d,p,rfl⟩ := h
  refine ⟨tilted ν,⟨?_,all_moments p,?_⟩,moment_value⟩
  · exact (ae_withDensity_iff density_meas).mpr (p.mono fun _ h _ => h)
  intro n
  rw [moment_value,data]
  exact mul_pos (by positivity) (u n)

end
end Theory.PhotonStatistics
end

/- math/PhotonStatisticsBinary.lean -/
section
/-!
# Converting two positive atoms into a physical count distribution

Undo the exponential weighting of each atom and divide by the same
normalization. All ratios of the factorial-scaled probabilities are
preserved exactly.
-/
namespace Theory.PhotonStatistics
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical
open UnsolvedTargets.DropletProbe (moment)
open Droplet.MomentFit (Law)


open SymmetricMoments
variable {x y u v w : ℝ}

def source (x y w : ℝ) : Measure ℝ :=
  ENNReal.ofReal w • Measure.dirac x + ENNReal.ofReal (1-w) • Measure.dirac y

theorem source_prob (x y : ℝ) (p : 0 ≤ w) (q : w ≤ 1) : IsProbabilityMeasure (source x y w) := by
  constructor
  simp only [source,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),
    smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_add p (sub_nonneg.mpr q),show w+(1-w) = 1 by ring,ENNReal.ofReal_one]

theorem source_support (p : 0 ≤ x) (q : 0 ≤ y) (w : ℝ) : ∀ᵐ t ∂source x y w, 0 ≤ t := by
  apply ae_add_measure_iff.mpr
  constructor <;> apply Measure.ae_smul_measure <;> rw [ae_dirac_eq]
  · exact p
  exact q

theorem source_counts (x y : ℝ) (p : 0 ≤ w) (q : w ≤ 1) (n : ℕ) :
    counts (source x y w) n = w*poisson x n + (1-w)*poisson y n := by
  unfold counts source
  rw [integral_add_measure
    ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top)]
  simp [integral_smul_measure,ENNReal.toReal_ofReal p,ENNReal.toReal_ofReal (sub_nonneg.mpr q)]

theorem adjusted (p : 0 < x) (q : 0 < y) (j : 0 < u) (k : 0 < v) :
    ∃ w Z : ℝ, 0 < w ∧ w < 1 ∧ 0 < Z ∧
      (∀ n, 0 < counts (source x y w) n) ∧
      ∀ n, data (counts (source x y w)) n = (u*x^n + v*y^n)/Z := by
  let Z := u*exp x + v*exp y
  have h : 0 < Z := by unfold Z; positivity
  let w := u*exp x/Z
  have a : 0 < w := by unfold w; positivity
  have b : w < 1 := (div_lt_one h).mpr (lt_add_of_pos_right _ (by positivity))
  have e : 1-w = v*exp y/Z := by unfold w; field_simp; unfold Z; ring
  refine ⟨w,Z,a,b,h,fun n => ?_,fun n => ?_⟩
  · rw [source_counts x y a.le b.le,e,poisson,poisson]
    positivity
  rw [data,source_counts x y a.le b.le,e,poisson,poisson,exp_neg,exp_neg]
  unfold w
  field_simp

theorem binary_counts (m : ℕ) (p : 0 < w) (q : w < 1) (t : ℝ) :
    ∃ P Z, mixed P ∧ (∀ n, 0 < P n) ∧ HasSum P 1 ∧ 0 < Z ∧
      ∀ n, data P n = powers m w t n / Z := by
  obtain ⟨d,Z,r,s,h,l,e⟩ := adjusted (exp_pos t) (exp_pos (-t))
    (mul_pos p (exp_pos (-(m*t)))) (mul_pos (sub_pos.mpr q) (exp_pos (m*t)))
  refine ⟨_,Z,⟨_,source_prob _ _ r.le s.le,source_support (exp_pos t).le (exp_pos (-t)).le _,rfl⟩,
    l,?_,h,fun n => ?_⟩
  · have a := ((poisson_sum (exp t)).mul_left d).add
      ((poisson_sum (exp (-t))).mul_left (1-d))
    rw [show d*1+(1-d)*1 = 1 by ring] at a
    exact a.congr_fun fun n => source_counts _ _ r.le s.le n
  rw [e]
  congr 1
  simp only [powers,mix,← exp_nat_mul,mul_assoc,← exp_add]
  congr 3 <;> ring

end
end Theory.PhotonStatistics
end

/- math/PhotonStatisticsCriterion.lean -/
section
/-!
# Exact compatibility of four count ratios with classical light

This is a test of the given readings. It makes no assertion about
unmeasured probabilities of a particular state. The constructive
direction gives normalized probabilities for all counts.
-/
namespace Theory.PhotonStatistics
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical
open UnsolvedTargets.DropletProbe (moment)
open Droplet.MomentFit (Law)

variable {ν : Measure ℝ} {P : ℕ → ℝ} {n m a b : ℕ}
open SymmetricMoments
variable {X Y U V : ℝ}

def reports (P : ℕ → ℝ) (m a b : ℕ) (X Y U V : ℝ) :=
  ∃ g h : ℝ, 0 < g ∧ 0 < h ∧
    g * (data P (m-a)/data P (m-b)) = X ∧
    g * (data P (m+b)/data P (m+a)) = Y ∧
    h * (data P m/data P (m-b)) = U ∧
    h * (data P (m+b)/data P m) = V

def possible (m a b : ℕ) (X Y U V : ℝ) :=
  ∃ P : ℕ → ℝ, mixed P ∧ (∀ n, 0 < P n) ∧ HasSum P 1 ∧ reports P m a b X Y U V

theorem forced_reports (p : 0 < a) (q : a < b) (u : b < m)
    (x : 0 < X) (y : 0 < Y) (r : 0 < U) (s : 0 < V)
    (k : mixed P) (l : ∀ n, 0 < P n) (d : reports P m a b X Y U V) :
    accepts a b (X/Y) (U/V) := by
  obtain ⟨μ,f,g⟩ := lift k l
  refine (classification p q u x y r s).mp ⟨μ,f,?_⟩
  unfold readings
  simp_rw [g]
  exact d

theorem criterion (p : 0 < a) (q : a < b) (u : b < m)
    (x : 0 < X) (y : 0 < Y) (r : 0 < U) (s : 0 < V) :
    possible m a b X Y U V ↔ accepts a b (X/Y) (U/V) := by
  constructor
  · rintro ⟨_,k,l,_,d⟩
    exact forced_reports p q u x y r s k l d
  intro h
  obtain ⟨w,t,j,k,e,f⟩ := two_point (by exact_mod_cast p) (by exact_mod_cast q) h
  obtain ⟨μ,l,d⟩ := realizes_powers m j k t
  obtain ⟨P,Z,c,o,v,z,g⟩ := binary_counts m j k t
  have good := (table_iff l x y r s).mpr
    ⟨realize_spread d (q.trans u).le e j k,realize_spread d u.le f j k⟩
  have pair (i n) : data P i/data P n = moment μ i/moment μ n := by
    rw [g,g,d,d,div_div_div_cancel_right₀ z.ne']
  refine ⟨P,c,o,v,?_⟩
  unfold reports
  simp_rw [pair]
  exact good

end
end Theory.PhotonStatistics
end

/- math/SymmetricMomentsBands.lean -/
section
/-!
# Independent positive intervals and their exact quotients

Each endpoint is included. A point in the quotient interval lifts
to an admissible value for each of the two original readings.
-/
namespace Theory.SymmetricMoments
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical


structure Band where
  lo : ℝ
  hi : ℝ
  pos : 0 < lo
  order : lo ≤ hi

namespace Band

def carrier (I : Band) := Icc I.lo I.hi

theorem upper (I : Band) : 0 < I.hi := I.pos.trans_le I.order

theorem positive {I : Band} {x : ℝ} (h : x ∈ I.carrier) : 0 < x := I.pos.trans_le h.1

def quotient (I J : Band) : Band where
  lo := I.lo / J.hi
  hi := I.hi / J.lo
  pos := div_pos I.pos J.upper
  order := div_le_div₀ I.upper.le I.order J.pos J.order

theorem lift_iff {I J : Band} {x : ℝ} :
    x ∈ (I.quotient J).carrier ↔ ∃ p ∈ I.carrier, ∃ q ∈ J.carrier, p/q = x := by
  constructor
  · intro h
    have u := positive h
    have d := (div_le_iff₀ J.upper).mp h.1
    have e := (le_div_iff₀ J.pos).mp h.2
    let q := max J.lo (I.lo/x)
    have l : J.lo ≤ q := le_max_left _ _
    have r : q ≤ J.hi := max_le J.order ((div_le_iff₀ u).mpr (by rwa [mul_comm]))
    have v := J.pos.trans_le l
    refine ⟨x*q,⟨?_,?_⟩,q,⟨l,r⟩,mul_div_cancel_right₀ _ v.ne'⟩
    · rw [mul_comm]
      exact (div_le_iff₀ u).mp (le_max_right _ _)
    unfold q
    rw [mul_max_of_nonneg _ _ u.le,mul_div_cancel₀ _ u.ne']
    exact max_le e I.order
  rintro ⟨p,h,q,k,rfl⟩
  exact ⟨div_le_div₀ (positive h).le h.1 (positive k) k.2,
    div_le_div₀ I.upper.le h.2 J.pos k.1⟩

end Band

end
end Theory.SymmetricMoments
end

/- math/SymmetricMomentsCurve.lean -/
section
/-!
# The upper edge of the ratio region

Writing the test as y < x ≤ ceiling a b y isolates a single function
of y. It rises continuously to one.
-/
namespace Theory.SymmetricMoments
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {a b x y z t u v : ℝ}

theorem one_lt_sqrt : 1 < √x ↔ 1 < x := by
  rw [Real.lt_sqrt zero_le_one,one_pow]

def radius (b y : ℝ) := arcosh (√(1/y)) / b
def ceiling (a b y : ℝ) := y*cosh (a*radius b y)^2

theorem radius_pos (p : 0 < b) (h : 0 < y) (k : y < 1) : 0 < radius b y := by
  have l : 1 < 1/y := (one_lt_div h).mpr k
  exact div_pos (arcosh_pos (one_lt_sqrt.mpr l)) p

theorem radius_nonneg (p : 0 < b) (h : 0 < y) (k : y ≤ 1) : 0 ≤ radius b y :=
  div_nonneg (arcosh_nonneg (one_le_sqrt.mpr ((one_le_div h).mpr k))) p.le

theorem radius_eq (p : 0 < b) (h : 0 < y) (k : y ≤ 1) :
    cosh (b*radius b y) = √(1/y) := by
  rw [radius,mul_div_cancel₀ _ p.ne',cosh_arcosh (one_le_sqrt.mpr ((one_le_div h).mpr k))]

theorem ceiling_gt (p : 0 < a) (q : 0 < b) (h : 0 < y) (k : y < 1) : y < ceiling a b y := by
  have u := one_lt_cosh.mpr (mul_pos p (radius_pos q h k)).ne'
  exact lt_mul_of_one_lt_right h (one_lt_pow₀ u (by decide))

theorem ceiling_lt (p : 0 < a) (q : a < b) (h : 0 < y) (k : y < 1) : ceiling a b y < 1 := by
  have z := radius_pos (p.trans q) h k
  have v : cosh (a*radius b y) < cosh (b*radius b y) := by
    rw [cosh_lt_cosh,abs_of_pos (mul_pos p z),abs_of_pos (mul_pos (p.trans q) z)]
    exact mul_lt_mul_of_pos_right q z
  rw [radius_eq (p.trans q) h k.le] at v
  have d := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ v (cosh_pos _).le (by decide : (2:ℕ) ≠ 0)) h
  rwa [sq_sqrt (by positivity),mul_one_div_cancel h.ne'] at d

theorem edge (p : 0 < a) (q : a < b) (h : 0 < y) (k : y ≤ 1) (w : y < x) :
    boundary a b (√(x/y)) ≤ √(1/y) ↔ x ≤ ceiling a b y := by
  have pb := p.trans q
  have l : 1 < √(x/y) := one_lt_sqrt.mpr ((one_lt_div h).mpr w)
  have t : 0 < arcosh (√(x/y))/a := div_pos (arcosh_pos l) p
  have s := radius_nonneg pb h k
  have e : cosh (a*(arcosh (√(x/y))/a)) = √(x/y) := by
    rw [mul_div_cancel₀ _ p.ne',cosh_arcosh l.le]
  have d : √(x/y) ≤ cosh (a*radius b y) ↔ x ≤ ceiling a b y := by
    rw [sqrt_le_iff,div_le_iff₀ h,mul_comm _ y,ceiling,and_iff_right (cosh_pos _).le]
  rw [← d]
  conv_rhs => lhs; rw [← e]
  conv_lhs => rhs; rw [← radius_eq pb h k]
  unfold boundary
  rw [cosh_le_cosh,abs_of_pos (mul_pos pb t),abs_of_nonneg (mul_nonneg pb.le s),
    mul_le_mul_iff_right₀ pb,cosh_le_cosh,abs_of_pos (mul_pos p t),
    abs_of_nonneg (mul_nonneg p.le s),mul_le_mul_iff_right₀ p]

theorem exact_edge (p : 0 < a) (q : a < b) (_d : 0 < x) (h : 0 < y) :
    accepts a b x y ↔ (x = 1 ∧ y = 1) ∨ (y < 1 ∧ y < x ∧ x ≤ ceiling a b y) := by
  have l : √(x/y) = 1 ↔ x = y := by rw [sqrt_eq_one,div_eq_one_iff_eq h.ne']
  have r : √(1/y) = 1 ↔ y = 1 := by rw [sqrt_eq_one,div_eq_one_iff_eq h.ne',eq_comm]
  have u : 1 < √(x/y) ↔ y < x := by rw [one_lt_sqrt,one_lt_div h]
  rw [accepts,allowed,l,r,u]
  constructor
  · rintro (⟨e,f⟩|⟨e,f⟩)
    · exact Or.inl ⟨e.trans f,f⟩
    have v := (u.mpr e).trans_le ((boundary_gt p q (u.mpr e)).le.trans f)
    have k : y < 1 := (one_lt_div h).mp (one_lt_sqrt.mp v)
    exact Or.inr ⟨k,e,(edge p q h k.le e).mp f⟩
  rintro (⟨e,f⟩|⟨k,e,f⟩)
  · exact Or.inl ⟨e.trans f.symm,f⟩
  exact Or.inr ⟨e,(edge p q h k.le e).mpr f⟩

end
end Theory.SymmetricMoments
end

/- math/SymmetricMomentsIncreasing.lean -/
section
/-!
# Continuity and monotonicity of the upper edge

As the outer pair approaches equality the largest feasible inner
ratio rises to one. The endpoint itself corresponds to one atom.
-/
namespace Theory.SymmetricMoments
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {a b x y z t u v : ℝ}

theorem ceiling_one (a b : ℝ) : ceiling a b 1 = 1 := by
  simp [ceiling,radius,arcosh_zero]

theorem relative_fall (p : 0 < a) (q : a < b) :
    AntitoneOn (fun t => cosh (a*t) / cosh (b*t)) (Ici 0) := by
  let D := fun t => (a*sinh (a*t)*cosh (b*t) - b*sinh (b*t)*cosh (a*t)) / cosh (b*t)^2
  have deriv (t : ℝ) : HasDerivAt (fun z => cosh (a*z) / cosh (b*z)) (D t) t := by
    convert! ((velocity a t).cosh.div (velocity b t).cosh (cosh_pos _).ne') using 1
    unfold D
    ring
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f':=D) (convex_Ici _)
    (fun t _ => (deriv t).continuousAt.continuousWithinAt)
    (fun t _ => (deriv t).hasDerivWithinAt) ?_
  rw [interior_Ici]
  intro t (u : 0 < t)
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  have i := mul_nonneg p.le (sinh_nonneg_iff.mpr (sub_nonneg.mpr (mul_le_mul_of_nonneg_right q.le u.le)))
  rw [sinh_sub] at i
  have j := mul_nonneg (mul_nonneg (sub_nonneg.mpr q.le)
    (sinh_nonneg_iff.mpr (mul_pos (p.trans q) u).le)) (cosh_pos (a*t)).le
  linarith only [i,j]

theorem ceiling_ratio (a : ℝ) (p : 0 < b) (h : 0 < y) (k : y ≤ 1) :
    ceiling a b y = (cosh (a*radius b y) / cosh (b*radius b y))^2 := by
  rw [radius_eq p h k,div_pow,sq_sqrt (by positivity),ceiling]
  field_simp

theorem ceiling_mono (p : 0 < a) (q : a < b) : MonotoneOn (ceiling a b) (Ioc 0 1) := by
  intro x hx y hy l
  have k := p.trans q
  have u := radius_nonneg k hx.1 hx.2
  have v := radius_nonneg k hy.1 hy.2
  have w : radius b y ≤ radius b x := by
    apply div_le_div_of_nonneg_right _ k.le
    apply strictMonoOn_arcosh.monotoneOn
    · exact sqrt_pos.mpr (one_div_pos.mpr hy.1)
    · exact sqrt_pos.mpr (one_div_pos.mpr hx.1)
    exact sqrt_le_sqrt (one_div_le_one_div_of_le hx.1 l)
  rw [ceiling_ratio a k hx.1 hx.2,ceiling_ratio a k hy.1 hy.2]
  exact pow_le_pow_left₀ (div_pos (cosh_pos _) (cosh_pos _)).le
    (relative_fall p q v u w) _

theorem ceiling_cont (a b : ℝ) : ContinuousOn (ceiling a b) (Ioc 0 1) := by
  have h : ContinuousOn (fun y : ℝ => √(1/y)) (Ioc 0 1) :=
    (continuousOn_const.div continuousOn_id (fun _ hy => hy.1.ne')).sqrt
  have r : ContinuousOn (radius b) (Ioc 0 1) :=
    (continuousOn_arcosh.comp h
      (fun _ hy => one_le_sqrt.mpr ((one_le_div hy.1).mpr hy.2))).div_const b
  exact continuousOn_id.mul ((continuous_cosh.comp_continuousOn
    ((continuousOn_const (c:=a)).mul r)).pow 2)

end
end Theory.SymmetricMoments
end

/- math/SymmetricMomentsRectangle.lean -/
section
/-!
# Exact compatibility with closed error bars

At most one evaluation of the boundary function is needed. The
exceptional point (1,1) matters for a collapsed interval.
-/
namespace Theory.SymmetricMoments
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {a b x y z t u v : ℝ}
variable {I J : Band}

def pass (a b : ℝ) (I J : Band) :=
  (1 ∈ I.carrier ∧ 1 ∈ J.carrier) ∨
  (I.lo < 1 ∧ J.lo < 1 ∧ J.lo < I.hi ∧ I.lo ≤ ceiling a b (min J.hi 1))

theorem rectangle (p : 0 < a) (q : a < b) :
    (∃ x ∈ I.carrier, ∃ y ∈ J.carrier, accepts a b x y) ↔ pass a b I J := by
  constructor
  · rintro ⟨x,h,y,k,v⟩
    rcases (exact_edge p q (Band.positive h) (Band.positive k)).mp v with ⟨rfl,rfl⟩|⟨u,l,d⟩
    · exact Or.inl ⟨h,k⟩
    have e := Band.positive k
    have r := le_min k.2 u.le
    exact Or.inr ⟨(h.1.trans d).trans_lt (ceiling_lt p q e u),k.1.trans_lt u,
      k.1.trans_lt (l.trans_le h.2),(h.1.trans d).trans (ceiling_mono p q ⟨e,u.le⟩
        ⟨e.trans_le r,min_le_right _ _⟩ r)⟩
  rintro (⟨h,k⟩|⟨d,u,l,f⟩)
  · exact ⟨1,h,1,k,(exact_edge p q one_pos one_pos).mpr (Or.inl ⟨rfl,rfl⟩)⟩
  by_cases w : I.lo ≤ ceiling a b J.lo
  · let x := min I.hi (ceiling a b J.lo)
    have h : x ∈ I.carrier := ⟨le_min I.order w,min_le_left _ _⟩
    exact ⟨x,h,J.lo,⟨le_rfl,J.order⟩,(exact_edge p q (Band.positive h) J.pos).mpr
      (Or.inr ⟨u,lt_min l (ceiling_gt p (p.trans q) J.pos u),min_le_right _ _⟩)⟩
  have r := le_min J.order u.le
  have c : ContinuousOn (ceiling a b) (Icc J.lo (min J.hi 1)) :=
    (ceiling_cont a b).mono (fun _ h => ⟨J.pos.trans_le h.1,h.2.trans (min_le_right _ _)⟩)
  obtain ⟨y,k,e⟩ := intermediate_value_Icc r c
    (show I.lo ∈ Icc (ceiling a b J.lo) (ceiling a b (min J.hi 1)) from
      ⟨(lt_of_not_ge w).le,f⟩)
  have m := J.pos.trans_le k.1
  have n : y < 1 := (k.2.trans (min_le_right _ _)).lt_of_ne (by
    intro hy
    rw [hy,ceiling_one] at e
    exact d.ne e.symm)
  exact ⟨I.lo,⟨le_rfl,I.order⟩,y,⟨k.1,k.2.trans (min_le_left _ _)⟩,
    (exact_edge p q I.pos m).mpr
      (Or.inr ⟨n,(ceiling_gt p (p.trans q) m n).trans_eq e,e.ge⟩)⟩

def compatible (P Q R S : Band) (F : ℝ → ℝ → ℝ → ℝ → Prop) :=
  ∃ p ∈ P.carrier, ∃ q ∈ Q.carrier, ∃ r ∈ R.carrier, ∃ s ∈ S.carrier, F p q r s

theorem interval_test (ha : 0 < a) (hb : a < b)
    (P Q R S : Band) (F : ℝ → ℝ → ℝ → ℝ → Prop)
    (h : ∀ {p q r s}, 0 < p → 0 < q → 0 < r → 0 < s →
      (F p q r s ↔ accepts a b (p/q) (r/s))) :
    compatible P Q R S F ↔ pass a b (P.quotient Q) (R.quotient S) := by
  rw [← rectangle ha hb]
  constructor
  · rintro ⟨p,d,q,e,r,f,s,g,k⟩
    exact ⟨_,Band.lift_iff.mpr ⟨p,d,q,e,rfl⟩,_,Band.lift_iff.mpr ⟨r,f,s,g,rfl⟩,
      (h (Band.positive d) (Band.positive e) (Band.positive f) (Band.positive g)).mp k⟩
  rintro ⟨x,hx,y,hy,k⟩
  obtain ⟨p,d,q,e,rfl⟩ := Band.lift_iff.mp hx
  obtain ⟨r,f,s,g,rfl⟩ := Band.lift_iff.mp hy
  exact ⟨p,d,q,e,r,f,s,g,(h (Band.positive d) (Band.positive e)
    (Band.positive f) (Band.positive g)).mpr k⟩

end
end Theory.SymmetricMoments
end

/- math/PhotonStatisticsIntervals.lean -/
section
/-!
# Exact classical feasibility for four independent intervals

All four instruments may specify asymmetric error bars. The minimizing
gains and the intensities need not be known in advance.
-/
namespace Theory.PhotonStatistics
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical
open UnsolvedTargets.DropletProbe (moment)
open Droplet.MomentFit (Law)

variable {ν : Measure ℝ} {P : ℕ → ℝ} {n m a b : ℕ}
open SymmetricMoments
variable {X Y U V : ℝ}

theorem intervals (p : 0 < a) (q : a < b) (u : b < m) (I J K L : Band) :
    SymmetricMoments.compatible I J K L (possible m a b) ↔
      pass a b (I.quotient J) (K.quotient L) :=
  interval_test (by exact_mod_cast p) (by exact_mod_cast q) _ _ _ _ _
    (fun x y r s => criterion p q u x y r s)

end
end Theory.PhotonStatistics
end

/- math/SymmetricMomentsDistortion.lean -/
section
/-!
# How much independent multiplicative uncertainty an obstruction can survive

The factor s is (1−δ)/(1+δ) when the four original readings
are given with independent relative errors δ.
-/
namespace Theory.SymmetricMoments
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {a b s γ A B t x y : ℝ}

def cutoff (γ s : ℝ) := ((2:ℝ)^γ/2)*(√s)^γ

theorem cosh_bounds (p : 0 < γ) (q : γ < 1) (h : 1 ≤ x) :
    (2:ℝ)^γ/2*x^γ ≤ cosh (γ*arcosh x) ∧
      cosh (γ*arcosh x) ≤ (2:ℝ)^γ/2*x^γ + 1/2 := by
  let t := arcosh x
  have u : 0 ≤ t := Real.arcosh_nonneg h
  have v : 2*x = exp t + exp (-t) := by
    have e : cosh t = x := Real.cosh_arcosh h
    rw [cosh_eq] at e
    linarith only [e]
  have e : (2:ℝ)^γ/2*x^γ = (exp t + exp (-t))^γ/2 := by
    rw [← v,mul_rpow (by norm_num) (zero_le_one.trans h)]
    ring
  rw [e,cosh_eq,mul_comm γ,← neg_mul,Real.exp_mul,Real.exp_mul]
  constructor
  · exact div_le_div_of_nonneg_right
      (Real.rpow_add_le_add_rpow (exp_pos _).le (exp_pos _).le p.le q.le) (by norm_num)
  have k := Real.rpow_le_rpow (exp_pos t).le (le_add_of_nonneg_right (exp_pos (-t)).le) p.le
  have z := Real.rpow_le_one (exp_pos (-t)).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr u)) p.le
  change (exp t^γ+exp (-t)^γ)/2 ≤ _
  linarith only [k,z]

theorem cutoff_bounds (p : 0 < γ) (q : γ < 1) (u : 0 < B) (h : 1 ≤ √s*B) :
    cutoff γ s*B^γ ≤ cosh (γ*arcosh (√s*B)) ∧
    cosh (γ*arcosh (√s*B)) ≤ cutoff γ s*B^γ + 1/2 := by
  have e := cosh_bounds p q h
  rw [mul_rpow (sqrt_nonneg s) u.le,← mul_assoc] at e
  exact e

def nearby (a b s x y : ℝ) :=
  ∃ z ∈ Icc (s*x) (x/s), ∃ w ∈ Icc (s*y) (y/s), accepts a b z w

theorem span (l : 0 < s) (h : s ≤ 1) (p : 0 < x) : s*x ≤ x/s :=
  (mul_le_of_le_one_left p.le h).trans (le_div_self p.le l h)

theorem nearby_iff (p : 0 < a) (q : a < b) (l : 0 < s) (h : s ≤ 1)
    (t : 0 < y) (u : y ≤ x) (v : x ≤ 1) (z : y < x ∨ s < 1) :
    nearby a b s x y ↔ s ≤ y ∨ s*x ≤ ceiling a b (y/s) := by
  have d := t.trans_le u
  let I : Band := ⟨s*x,x/s,mul_pos l d,span l h d⟩
  let J : Band := ⟨s*y,y/s,mul_pos l t,span l h t⟩
  change (∃ z ∈ I.carrier, ∃ w ∈ J.carrier, accepts a b z w) ↔ _
  rw [rectangle p q]
  change ((s*x ≤ 1 ∧ 1 ≤ x/s) ∧ (s*y ≤ 1 ∧ 1 ≤ y/s) ∨
    s*x < 1 ∧ s*y < 1 ∧ s*y < x/s ∧ s*x ≤ ceiling a b (min (y/s) 1)) ↔ _
  rw [one_le_div l,one_le_div l]
  rcases le_or_gt s y with j|j
  · exact iff_of_true (Or.inl ⟨⟨mul_le_one₀ h d.le v,j.trans u⟩,
      ⟨mul_le_one₀ h t.le (u.trans v),j⟩⟩) (Or.inl j)
  have k : s*y < x/s := by
    apply lt_of_lt_of_le _ (le_div_self d.le l h)
    rcases z with z|z
    · exact (mul_le_of_le_one_left t.le h).trans_lt z
    exact (mul_lt_of_lt_one_left t z).trans_le u
  rw [min_eq_left ((div_lt_one l).mpr j).le]
  constructor
  · rintro (m|m)
    · exact Or.inl m.2.2
    exact Or.inr m.2.2.2
  rintro (e|e)
  · exact (j.not_ge e).elim
  have i := e.trans_lt (ceiling_lt p q (div_pos t l) ((div_lt_one l).mpr j))
  exact Or.inr ⟨i,(mul_le_mul_of_nonneg_left u l.le).trans_lt i,k,e⟩

end
end Theory.SymmetricMoments
end

/- math/SymmetricMomentsAdjacent.lean -/
section
/-!
# A consequence of all adjacent log-convexity tests for positive data
-/
namespace Theory.SymmetricMoments
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {M : ℕ → ℝ} {m a b i j : ℕ}

def Adjacent (M : ℕ → ℝ) := ∀ n, M (n+1)^2 ≤ M n * M (n+2)

def pairedLog (M : ℕ → ℝ) (m i : ℕ) :=
  log (M (m-i)) + log (M (m+i)) - 2*log (M m)

def halfSpread (M : ℕ → ℝ) (m i : ℕ) :=
  √(M (m-i)*M (m+i))/M m

theorem increments (p : ∀ i, 0 < M i) (q : Adjacent M) :
    Monotone (fun i => log (M (i+1))-log (M i)) := by
  apply monotone_nat_of_le_succ
  intro i
  have t := Real.log_le_log (sq_pos_of_pos (p _)) (q i)
  rw [log_pow,log_mul (p _).ne' (p _).ne'] at t
  push_cast at t
  linarith only [t]

theorem pair_step (M : ℕ → ℝ) (h : i < m) :
    pairedLog M m (i+1) - pairedLog M m i =
      (log (M (m+i+1)) - log (M (m+i))) -
      (log (M (m-(i+1)+1)) - log (M (m-(i+1)))) := by
  rw [show m-(i+1)+1 = m-i by omega]
  unfold pairedLog
  rw [← add_assoc m i 1]
  ring

theorem pair_step_order (p : ∀ i, 0 < M i) (q : Adjacent M) (u : i ≤ j) (v : j < m) :
    pairedLog M m (i+1) - pairedLog M m i ≤ pairedLog M m (j+1) - pairedLog M m j := by
  rw [pair_step M (u.trans_lt v),pair_step M v]
  exact sub_le_sub (increments p q (show m+i ≤ m+j by omega))
    (increments p q (show m-(j+1) ≤ m-(i+1) by omega))

theorem pair_start (M : ℕ → ℝ) (m : ℕ) : pairedLog M m 0 = 0 := by
  simp only [pairedLog,Nat.sub_zero,add_zero]
  ring

theorem pair_nn (p : ∀ i, 0 < M i) (q : Adjacent M) (u : i ≤ m) :
    0 ≤ pairedLog M m i := by
  induction i with
  | zero => exact (pair_start M m).ge
  | succ i ih =>
    have k := increments p q (show m-(i+1) ≤ m+i by omega)
    have z := pair_step M (show i < m from u)
    exact (ih (by omega)).trans (sub_nonneg.mp ((sub_nonneg.mpr k).trans z.ge))

theorem pair_tangent (p : ∀ i, 0 < M i) (q : Adjacent M) (u : a < m) (v : b ≤ m) :
    pairedLog M m a + ((b:ℝ)-a) * (pairedLog M m (a+1)-pairedLog M m a) ≤ pairedLog M m b := by
  rcases le_total a b with h|h
  · induction b, h using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      push_cast
      linarith only [ih (by omega),pair_step_order p q hj v]
  have w (j : ℕ) (k : j ≤ a) :
      pairedLog M m a + ((j:ℝ)-a) * (pairedLog M m (a+1)-pairedLog M m a) ≤ pairedLog M m j := by
    induction k using Nat.decreasingInduction with
    | self => simp
    | of_succ j hj ih =>
      push_cast at ih
      linarith only [ih,pair_step_order p q (show j ≤ a by omega) u]
  exact w b h

theorem pair_average (p : ∀ i, 0 < M i) (q : Adjacent M) (u : a < b) (v : b ≤ m) :
    (b:ℝ)*pairedLog M m a ≤ (a:ℝ)*pairedLog M m b := by
  have i := pair_tangent p q (u.trans_le v) (Nat.zero_le _)
  rw [pair_start,Nat.cast_zero] at i
  have j := pair_tangent p q (u.trans_le v) v
  have k : (a:ℝ) ≤ b := by exact_mod_cast u.le
  linarith only [mul_le_mul_of_nonneg_left i (sub_nonneg.mpr k),
    mul_le_mul_of_nonneg_left j (Nat.cast_nonneg (α:=ℝ) a)]

end
end Theory.SymmetricMoments
end

/- math/PhotonStatisticsUncertainty.lean -/
section
/-!
# Applying independent relative errors to four reported ratios

The individual probabilities may occur in more than one ratio.
These are error intervals for the reports.
-/
namespace Theory.PhotonStatistics
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical
open UnsolvedTargets.DropletProbe (moment)
open Droplet.MomentFit (Law)

open SymmetricMoments
variable {m a b j : ℕ} {s r δ : ℝ} {P : ℕ → ℝ}

variable {X Y U V : ℝ}

def tolerance (δ : ℝ) := (1-δ)/(1+δ)

def uncertainty (m a b : ℕ) (δ X Y U V : ℝ) :=
  ∃ x ∈ Icc ((1-δ)*X) ((1+δ)*X), ∃ y ∈ Icc ((1-δ)*Y) ((1+δ)*Y),
    ∃ u ∈ Icc ((1-δ)*U) ((1+δ)*U), ∃ v ∈ Icc ((1-δ)*V) ((1+δ)*V),
      possible m a b x y u v

def bar (p : 0 ≤ δ) (q : δ < 1) (u : 0 < X) : Band where
  lo := (1-δ)*X
  hi := (1+δ)*X
  pos := mul_pos (sub_pos.mpr q) u
  order := mul_le_mul_of_nonneg_right (by linarith only [p]) u.le

theorem quotient_bar (p : 0 ≤ δ) (q : δ < 1) (u : 0 < X) (v : 0 < Y) :
    ((bar p q u).quotient (bar p q v)).carrier =
    Icc (tolerance δ*(X/Y)) (X/Y/tolerance δ) := by
  unfold Band.carrier Band.quotient bar tolerance
  congr 1 <;> field_simp

theorem error_test (i : 0 < a) (j : a < b) (k : b < m) (p : 0 ≤ δ) (q : δ < 1)
    (x : 0 < X) (y : 0 < Y) (u : 0 < U) (v : 0 < V) :
    uncertainty m a b δ X Y U V ↔ nearby a b (tolerance δ) (X/Y) (U/V) := by
  rw [show uncertainty m a b δ X Y U V = SymmetricMoments.compatible
    (bar p q x) (bar p q y) (bar p q u) (bar p q v) (possible m a b) from rfl,
    intervals i j k,← rectangle (by exact_mod_cast i) (by exact_mod_cast j)]
  simp only [quotient_bar,nearby]

def explains (P : ℕ → ℝ) (m a b : ℕ) (δ : ℝ) :=
  uncertainty m a b δ (data P (m-a)/data P (m-b)) (data P (m+b)/data P (m+a))
    (data P m/data P (m-b)) (data P (m+b)/data P m)

theorem two_ratios {M : ℕ → ℝ} (r : ∀ i, 0 < M i) (m a b : ℕ) :
    (M (m-a)/M (m-b))/(M (m+b)/M (m+a)) =
      (halfSpread M m a)^2/(halfSpread M m b)^2 ∧
    (M m/M (m-b))/(M (m+b)/M m) = 1/(halfSpread M m b)^2 := by
  have e (i j) : 0 < M i * M j := mul_pos (r i) (r j)
  have u := r (m-a)
  have v := r (m+a)
  have w := r (m-b)
  have x := r (m+b)
  have y := r m
  simp only [halfSpread,div_pow,sq_sqrt (e _ _).le]
  constructor <;> field_simp

theorem describes (i : 0 < a) (j : a < b) (k : b < m) (p : 0 ≤ δ) (q : δ < 1)
    (x : ∀ n, 0 < P n) :
    explains P m a b δ ↔ nearby a b (tolerance δ)
      ((halfSpread (data P) m a)^2/(halfSpread (data P) m b)^2)
      (1/(halfSpread (data P) m b)^2) := by
  have v (n) : 0 < data P n := mul_pos (by positivity) (x n)
  rw [explains,error_test i j k p q (div_pos (v _) (v _)) (div_pos (v _) (v _))
    (div_pos (v _) (v _)) (div_pos (v _) (v _)),(two_ratios v m a b).1,(two_ratios v m a b).2]

end
end Theory.PhotonStatistics
end

/- math/PhotonStatisticsStrict.lean -/
section
/-!
# Full count distributions with strict adjacent moment inequalities

The weights 1+C r^|j-m| grow at most exponentially. Dividing by j!
and normalizing gives a photon-number distribution with no holes.
-/
namespace Theory.PhotonStatistics
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical
open UnsolvedTargets.DropletProbe (moment)
open Droplet.MomentFit (Law)

variable {m j k q : ℕ} {r C Z : ℝ} {P : ℕ → ℝ}

def folded (m : ℕ) (r C : ℝ) (j : ℕ) := 1+C*r^(m-j+(j-m))

theorem folded_pos (m : ℕ) (u : 1 < r) (v : 0 < C) (j : ℕ) :
    0 < folded m r C j := by
  have := zero_lt_one.trans u
  unfold folded
  positivity

theorem normalize (m : ℕ) (u : 1 < r) (v : 0 < C) :
    ∃ (P : ℕ → ℝ) (Z : ℝ), HasSum P 1 ∧ (∀ n, 0 < P n) ∧ 0 < Z ∧
      ∀ n, data P n = folded m r C n / Z := by
  let f := fun j : ℕ => folded m r C j / (j.factorial:ℝ)
  have fpos (j) : 0 < f j := div_pos (folded_pos m u v j) (by positivity)
  have e : HasSum (fun n : ℕ => r^n / n.factorial) (exp r) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp r
  have t : Summable f := by
    apply Summable.of_nonneg_of_le (fun j => (fpos j).le) _
      (e.summable.mul_left (1+C*r^m))
    intro j
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h := pow_le_pow_right₀ u.le (show m-j+(j-m) ≤ m+j by omega)
    rw [pow_add r m j] at h
    unfold folded
    linarith only [one_le_pow₀ (n:=j) u.le, mul_le_mul_of_nonneg_left h v.le]
  let Z := ∑' j, f j
  have p : 0 < Z := t.tsum_pos (fun j => (fpos j).le) 0 (fpos 0)
  refine ⟨fun n => f n/Z,Z,?_,fun n => div_pos (fpos n) p,p,fun n => ?_⟩
  · have h := t.hasSum.div_const Z
    rw [show ∑' j, f j = Z from rfl,div_self p.ne'] at h
    exact h
  simp only [data,f]
  field_simp

theorem convex_at (m : ℕ) (u : 1 < r) (v : 0 < C) (j : ℕ) :
    folded m r C (j+1)^2 < folded m r C j * folded m r C (j+2) := by
  have h := zero_lt_one.trans u
  have f (k : ℕ) : (1+C*r^(k+1))^2 < (1+C*r^k)*(1+C*r^(k+2)) := by
    rw [pow_succ r k,pow_add r k 2]
    linarith only [mul_pos (mul_pos v (pow_pos h k)) (sq_pos_of_pos (sub_pos.mpr u))]
  unfold folded
  by_cases p : j+2 ≤ m
  · rw [show m-(j+1)+(j+1-m) = m-(j+2)+1 by omega,
      show m-j+(j-m) = m-(j+2)+2 by omega,show m-(j+2)+(j+2-m) = m-(j+2) by omega,
      mul_comm (1+C*r^(m-(j+2)+2))]
    exact f _
  by_cases q : m ≤ j
  · rw [show m-(j+1)+(j+1-m) = j-m+1 by omega,
      show m-j+(j-m) = j-m by omega,show m-(j+2)+(j+2-m) = j-m+2 by omega]
    exact f _
  rw [show m-(j+1)+(j+1-m) = 0 by omega,
    show m-j+(j-m) = 1 by omega,show m-(j+2)+(j+2-m) = 1 by omega,
    pow_zero,pow_one,← sq]
  exact pow_lt_pow_left₀ (by linarith only [mul_lt_mul_of_pos_left u v]) (by positivity)
    (by decide)

def strict (P : ℕ → ℝ) := ∀ j, data P (j+1)^2 < data P j * data P (j+2)

theorem strict_of (u : 1 < r) (v : 0 < C) (p : 0 < Z)
    (e : ∀ j, data P j = folded m r C j / Z) : strict P := by
  intro j
  rw [e,e,e,div_pow,div_mul_div_comm,← sq]
  exact div_lt_div_of_pos_right (convex_at m u v j) (sq_pos_of_pos p)

theorem increasing (p : ∀ i, 0 < P i) (h : strict P) (u : 0 < q) :
    StrictMono (fun j => data P (j+q)/data P j) := by
  have m (i) : 0 < data P i := mul_pos (by positivity) (p i)
  have n : StrictMono (fun i => data P (i+1)/data P i) := by
    apply strictMono_nat_of_lt_succ
    intro i
    rw [div_lt_div_iff₀ (m _) (m _),← sq,mul_comm (data P (i+1+1))]
    exact h i
  apply strictMono_nat_of_lt_succ
  intro i
  have r := n (show i < i+q by omega)
  rw [div_lt_div_iff₀ (m _) (m _),mul_comm (data P (i+1))] at r
  rw [div_lt_div_iff₀ (m _) (m _),show i+1+q = i+q+1 by omega]
  exact r

end
end Theory.PhotonStatistics
end

/- math/SymmetricMomentsThreshold.lean -/
section
/-!
# The threshold for data obeying the log-convexity bound
-/
namespace Theory.SymmetricMoments
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {a b s γ A B t x y : ℝ}

theorem direct_curve (p : 0 < s) (u : 0 < A) (v : 0 < B) (a b : ℝ) :
    s*(A^2/B^2) ≤ ceiling a b (1/B^2/s) ↔
      s*A ≤ cosh (a/b*arcosh (√s*B)) := by
  have e : √(1/(1/B^2/s)) = √s*B := by
    rw [show 1/(1/B^2/s) = s*B^2 by field_simp,Real.sqrt_mul p.le,sqrt_sq v.le]
  rw [ceiling,radius,e,← mul_div_assoc,div_mul_eq_mul_div,
    ← sq_le_sq₀ (mul_pos p u).le (cosh_pos _).le]
  field_simp

theorem scaled (p : 0 < a) (q : a < b) (l : 0 < s) (h : s ≤ 1)
    (u : 1 ≤ A) (v : A ≤ B) (z : 1 < A ∨ s < 1) :
    nearby a b s (A^2/B^2) (1/B^2) ↔
      √s*B ≤ 1 ∨ s*A ≤ cosh (a/b*arcosh (√s*B)) := by
  have i := zero_lt_one.trans_le u
  have j := i.trans_le v
  have m : 1/B^2 ≤ A^2/B^2 := div_le_div_of_nonneg_right (one_le_pow₀ u) (by positivity)
  have n : A^2/B^2 ≤ 1 := (div_le_one (by positivity)).mpr (pow_le_pow_left₀ i.le v 2)
  have d : 1/B^2 < A^2/B^2 ∨ s < 1 :=
    z.imp_left fun k => div_lt_div_of_pos_right (one_lt_pow₀ k (by decide)) (by positivity)
  rw [nearby_iff p q l h (by positivity) m n d,direct_curve l i j,le_div_iff₀ (sq_pos_of_pos j)]
  have e : √s*B ≤ 1 ↔ s*B^2 ≤ 1 := by
    rw [← sq_le_sq₀ (by positivity) zero_le_one,mul_pow,sq_sqrt l.le,one_pow]
  rw [e]

theorem compatible_above (p : 0 < a) (q : a < b) (l : 0 < s) (h : s < 1)
    (u : 1 ≤ A) (v : A ≤ B) (z : A ≤ B^(a/b)) (k : s ≤ cutoff (a/b) s) :
    nearby a b s (A^2/B^2) (1/B^2) := by
  rw [scaled p q l h.le u v (Or.inr h)]
  rcases le_total (√s*B) 1 with y|y
  · exact Or.inl y
  have i := p.trans q
  have j := (zero_lt_one.trans_le u).trans_le v
  exact Or.inr ((mul_le_mul k z (zero_le_one.trans u) (l.le.trans k)).trans
    (cutoff_bounds (div_pos p i) ((div_lt_one i).mpr q) j y).1)

theorem rejected_below (p : 0 < a) (q : a < b) (l : 0 < s) (h : s ≤ 1)
    (u : 1 < A) (v : A ≤ B) (z : cutoff (a/b) s * B^(a/b) + 1/2 < s*A)
    (t : 1 < √s*B) :
    ¬nearby a b s (A^2/B^2) (1/B^2) := by
  rw [scaled p q l h u.le v (Or.inl u)]
  have i := p.trans q
  have j := (zero_lt_one.trans u).trans_le v
  exact fun r => z.not_ge ((r.resolve_left t.not_ge).trans
    (cutoff_bounds (div_pos p i) ((div_lt_one i).mpr q) j t.le).2)

end
end Theory.SymmetricMoments
end

/- math/PhotonStatisticsExtremes.lean -/
section
/-!
# A strictly log-convex family approaching the optimal error tolerance
-/
namespace Theory.PhotonStatistics
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical
open UnsolvedTargets.DropletProbe (moment)
open Droplet.MomentFit (Law)

open SymmetricMoments
variable {m a b j : ℕ} {s r δ : ℝ} {P : ℕ → ℝ}

def foldedRatio (r : ℝ) (a : ℕ) := (1+r*r^a)/(1+r)

theorem folded_gt (p : 0 < a) (u : 1 < r) : 1 < foldedRatio r a := by
  have j := zero_lt_one.trans u
  rw [foldedRatio,one_lt_div (by positivity)]
  linarith only [mul_lt_mul_of_pos_left (one_lt_pow₀ u p.ne') j]

theorem folded_le (q : a < b) (u : 1 < r) : foldedRatio r a ≤ foldedRatio r b := by
  have j := zero_lt_one.trans u
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ u.le q.le) j.le)

theorem folded_high (a : ℕ) (u : 1 < r) : foldedRatio r a ≤ r^a := by
  have j := zero_lt_one.trans u
  rw [foldedRatio,div_le_iff₀ (by positivity)]
  linarith only [one_le_pow₀ (n:=a) u.le]

theorem folded_low (u : 1 < r) (a : ℕ) : (1-1/r)*r^a ≤ foldedRatio r a := by
  have j := zero_lt_one.trans u
  rw [foldedRatio,le_div_iff₀ (by positivity)]
  field_simp
  linarith only [j,pow_pos j a]

theorem folded_reject (p : 0 < a) (q : a < b) (y : 0 < s) (z : s ≤ 1)
    (k : cutoff (a/b) s < s) (u : 1 < r) (x : 2 < (s-cutoff (a/b) s)*r) :
    ¬nearby a b s ((foldedRatio r a)^2/(foldedRatio r b)^2) (1/(foldedRatio r b)^2) := by
  have h := zero_lt_one.trans u
  have i : (0:ℝ) < a := by exact_mod_cast p
  have j : (a:ℝ) < b := by exact_mod_cast q
  have o := i.trans j
  have m := folded_gt p u
  have n := folded_le q u
  let K := cutoff (a/b) s
  have hk : 0 < K := by unfold K cutoff; positivity
  have c : 2 < (s-K)*r^a := x.trans_le (mul_le_mul_of_nonneg_left
    (le_self_pow₀ u.le p.ne') (sub_nonneg.mpr k.le))
  have f : (s+K)/2 ≤ s*(1-1/r) := by
    change 2 < (s-K)*r at x
    field_simp
    linarith only [x,z]
  have w : (s+K)/2*r^a ≤ s*foldedRatio r a :=
    (mul_le_mul_of_nonneg_right f (pow_pos h _).le).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (folded_low u a) y.le)
  have e : (foldedRatio r b)^(a/(b:ℝ)) ≤ r^a := by
    have l := Real.rpow_le_rpow ((zero_lt_one.trans m).trans_le n).le
      (folded_high b u) (div_pos i o).le
    rwa [← Real.rpow_natCast_mul h.le,mul_div_cancel₀ _ o.ne',Real.rpow_natCast] at l
  refine rejected_below i j y z m n ?_ ?_
  · change K*(foldedRatio r b)^(a/(b:ℝ))+1/2 < _
    linarith only [c,w,mul_le_mul_of_nonneg_left e hk.le]
  have d : 1 < s*foldedRatio r a := by linarith only [c,w,mul_pos hk (pow_pos h a)]
  have g : s ≤ √s := by rw [Real.le_sqrt y.le y.le]; nlinarith only [y,z]
  exact d.trans_le (mul_le_mul g n (zero_lt_one.trans m).le (Real.sqrt_nonneg _))

end
end Theory.PhotonStatistics
end

/- math/SymmetricMomentsAdjacentBound.lean -/
section
/-!
# The entire positive log-convex cone becomes compatible at the cutoff
-/
namespace Theory.SymmetricMoments
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {M : ℕ → ℝ} {m a b i : ℕ} {s : ℝ}

theorem spread_positive (p : ∀ i, 0 < M i) (m i : ℕ) :
    0 < halfSpread M m i := div_pos (sqrt_pos.mpr (mul_pos (p _) (p _))) (p _)

theorem log_spread (p : ∀ i, 0 < M i) (m i : ℕ) :
    2*log (halfSpread M m i) = pairedLog M m i := by
  have e := mul_pos (p (m-i)) (p (m+i))
  rw [halfSpread,log_div (sqrt_pos.mpr e).ne' (p _).ne',log_sqrt e.le,
    log_mul (p _).ne' (p _).ne',pairedLog]
  ring

theorem adjacent_bound (p : ∀ i, 0 < M i) (q : Adjacent M) (u : 0 < a) (v : a < b) (w : b ≤ m) :
    1 ≤ halfSpread M m a ∧ halfSpread M m a ≤ halfSpread M m b ∧
      halfSpread M m a ≤ halfSpread M m b ^ ((a:ℝ)/b) := by
  have i : (0:ℝ) < a := by exact_mod_cast u
  have j : (a:ℝ) < b := by exact_mod_cast v
  have k := i.trans j
  have h := spread_positive p m a
  have g := spread_positive p m b
  have r : 1 ≤ halfSpread M m a := by
    rw [← Real.log_le_log_iff zero_lt_one h, Real.log_one]
    linarith only [log_spread p m a,pair_nn p q (v.le.trans w)]
  have z : 1 ≤ halfSpread M m b := by
    rw [← Real.log_le_log_iff zero_lt_one g, Real.log_one]
    linarith only [log_spread p m b,pair_nn p q w]
  have x : halfSpread M m a ≤ halfSpread M m b ^ ((a:ℝ)/b) := by
    rw [← Real.log_le_log_iff h (Real.rpow_pos_of_pos g _),Real.log_rpow g]
    have f := pair_average p q v w
    rw [← log_spread p m a,← log_spread p m b] at f
    field_simp
    linarith only [f]
  exact ⟨r,x.trans (Real.rpow_le_self_of_one_le z ((div_le_one k).mpr j.le)),x⟩

theorem adjacent_compatible (p : ∀ i, 0 < M i) (q : Adjacent M) (u : 0 < a) (v : a < b)
    (w : b ≤ m) (l : 0 < s) (h : s < 1) (k : s ≤ cutoff ((a:ℝ)/b) s) :
    nearby a b s (halfSpread M m a ^ 2 / halfSpread M m b ^ 2) (1 / halfSpread M m b ^ 2) := by
  obtain ⟨i,j,o⟩ := adjacent_bound p q u v w
  exact compatible_above (by exact_mod_cast u) (by exact_mod_cast v) l h i j o k

end
end Theory.SymmetricMoments
end

/- math/PhotonStatisticsCutoff.lean -/
section
/-!
# The exact threshold for distinguishing full count laws by four ratios

Above the threshold every positive distribution passing all the
adjacent tests is compatible on these reports. Below it some
distribution passes them all strictly and is still excluded.
-/
namespace Theory.PhotonStatistics
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical
open UnsolvedTargets.DropletProbe (moment)
open Droplet.MomentFit (Law)

open SymmetricMoments
variable {m a b j : ℕ} {s r δ : ℝ} {P : ℕ → ℝ}

theorem folded_spread {Z : ℝ} (u : 1 < r) (z : 0 < Z)
    (e : ∀ n, data P n = folded m r r n / Z) (v : j ≤ m) :
    halfSpread (data P) m j = foldedRatio r j := by
  have p := zero_lt_one.trans u
  have i : data P (m-j) = (1+r*r^j)/Z := by
    rw [e,folded,show m-(m-j)+(m-j-m) = j by omega]
  have k : data P (m+j) = (1+r*r^j)/Z := by
    rw [e,folded,show m-(m+j)+(m+j-m) = j by omega]
  have w : data P m = (1+r)/Z := by simp [e,folded]
  rw [halfSpread,i,k,w,← sq,sqrt_sq (by positivity),div_div_div_cancel_right₀ z.ne']
  rfl

theorem cutoff_lt (p : 0 < a) (q : a < b) : cutoff ((a:ℝ)/b) 1 < 1 := by
  have i : (a:ℝ) < b := by exact_mod_cast q
  have j : (0:ℝ) < a := by exact_mod_cast p
  have h := Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ) < 2 by norm_num)
    ((div_lt_one (j.trans i)).mpr i)
  rw [cutoff,sqrt_one,Real.one_rpow,mul_one,div_lt_one (by norm_num)]
  rwa [Real.rpow_one] at h

theorem covers (i : 0 < a) (j : a < b) (k : b < m) (p : 0 ≤ δ) (q : δ < 1)
    (t : tolerance δ ≤ cutoff ((a:ℝ)/b) (tolerance δ))
    (u : ∀ n, 0 < P n) (v : Adjacent (data P)) : explains P m a b δ := by
  have e : 0 < tolerance δ := div_pos (sub_pos.mpr q) (by positivity)
  have z : tolerance δ < 1 := by
    apply lt_of_le_of_ne ((div_le_one (by positivity : (0:ℝ) < 1+δ)).mpr (by linarith))
    intro w
    change tolerance δ = 1 at w
    rw [w] at t
    exact (cutoff_lt i j).not_ge t
  rw [describes i j k p q u]
  exact adjacent_compatible (fun n => mul_pos (by positivity) (u n)) v i j k.le e z t

theorem defeats (i : 0 < a) (j : a < b) (k : b < m) (p : 0 ≤ δ) (q : δ < 1)
    (t : cutoff ((a:ℝ)/b) (tolerance δ) < tolerance δ) :
    ∃ P, HasSum P 1 ∧ (∀ n, 0 < P n) ∧ strict P ∧ ¬explains P m a b δ := by
  let s := tolerance δ
  let d := s-cutoff ((a:ℝ)/b) s
  have hd : 0 < d := sub_pos.mpr t
  let r := 2+2/d
  have w : 1 < r := by unfold r; linarith only [div_pos (by norm_num : (0:ℝ) < 2) hd]
  have hr := zero_lt_one.trans w
  obtain ⟨P,Z,o,l,z,e⟩ := normalize m w hr
  refine ⟨P,o,l,strict_of w hr z e,?_⟩
  rw [describes i j k p q l,folded_spread w z e (j.trans k).le,folded_spread w z e k.le]
  have h : 0 < s := div_pos (sub_pos.mpr q) (by positivity)
  have b : s ≤ 1 := (div_le_one (by positivity : (0:ℝ) < 1+δ)).mpr (by linarith)
  apply folded_reject i j h b t w
  change 2 < d*(2+2/d)
  rw [mul_add,mul_div_cancel₀ _ hd.ne']
  linarith

theorem sharp_tolerance (i : 0 < a) (j : a < b) (k : b < m) (p : 0 ≤ δ) (q : δ < 1) :
    (∀ P, HasSum P 1 → (∀ n, 0 < P n) → Adjacent (data P) → explains P m a b δ) ↔
      tolerance δ ≤ cutoff ((a:ℝ)/b) (tolerance δ) := by
  constructor
  · intro h
    by_contra! t
    obtain ⟨P,w,x,y,z⟩ := defeats i j k p q t
    exact z (h P w x (fun n => (y n).le))
  exact fun t _ _ u v => covers i j k p q t u v

end
end Theory.PhotonStatistics
end

/- math/PhotonStatisticsOptimal.lean -/
section
/-!
# The sharp tolerable relative error in closed form
-/
namespace Theory.PhotonStatistics
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical
open UnsolvedTargets.DropletProbe (moment)
open Droplet.MomentFit (Law)

open SymmetricMoments
variable {a b s δ : ℝ}

def criticalFactor (a b : ℝ) := (2:ℝ)^(-2*(b-a)/(2*b-a))
def critical (a b : ℝ) := (1-criticalFactor a b)/(1+criticalFactor a b)

theorem critical_pos (a b : ℝ) : 0 < criticalFactor a b := Real.rpow_pos_of_pos (by norm_num) _

theorem critical_iff (p : 0 < a) (q : a < b) (z : 0 < s) :
    s ≤ cutoff (a/b) s ↔ s ≤ criticalFactor a b := by
  have h := p.trans q
  have r : 0 < 2*b-a := by linarith only [p,q]
  have t : 0 < (2:ℝ)^(a/b) := by positivity
  have u : 0 < (√s)^(a/b) := by positivity
  rw [← Real.log_le_log_iff z (by unfold cutoff; positivity),
    ← Real.log_le_log_iff z (critical_pos a b),
    criticalFactor,cutoff,log_mul (by positivity) u.ne',log_div t.ne' (by norm_num),
    log_rpow (by norm_num : (0:ℝ) < 2),log_rpow (sqrt_pos.mpr z),
    log_rpow (by norm_num : (0:ℝ) < 2),log_sqrt z.le]
  field_simp
  rw [← neg_div,le_div_iff₀ (by linarith only [r] : (0:ℝ) < b*2-a)]
  constructor <;> intro k <;> linarith only [k]

theorem threshold_iff (p : 0 < a) (q : a < b) (d : 0 ≤ δ) (e : δ < 1) :
    tolerance δ ≤ cutoff (a/b) (tolerance δ) ↔ critical a b ≤ δ := by
  have h : 0 < tolerance δ := div_pos (sub_pos.mpr e) (by positivity)
  have t := critical_pos a b
  rw [critical_iff p q h,critical,tolerance,div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> intro k <;> linarith only [k]

theorem optimal {m a b : ℕ} (i : 0 < a) (j : a < b) (k : b < m)
    (p : 0 ≤ δ) (q : δ < 1) :
    (∀ P, HasSum P 1 → (∀ n, 0 < P n) → Adjacent (data P) → explains P m a b δ) ↔
      critical a b ≤ δ := by
  rw [sharp_tolerance i j k p q,threshold_iff (by exact_mod_cast i) (by exact_mod_cast j) p q]

theorem strict_example {m a b : ℕ} (i : 0 < a) (j : a < b) (k : b < m)
    (p : 0 ≤ δ) (q : δ < 1) (d : δ < critical a b) :
    ∃ P, HasSum P 1 ∧ (∀ n, 0 < P n) ∧ strict P ∧ ¬explains P m a b δ :=
  defeats i j k p q (lt_of_not_ge fun w =>
    d.not_ge ((threshold_iff (by exact_mod_cast i) (by exact_mod_cast j) p q).mp w))

end
end Theory.PhotonStatistics
end

/- math/DropletMomentOrder.lean -/
section
/-!
# The order test for two moments of one empirical probe

For a positive radial law, the ratio of moments q steps apart increases
with the starting exponent. Conversely every ordered pair of positive
ratios can be realized after a single common calibration. A two-atom law
is enough, for any separation of the starting exponents.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false
open MeasureTheory UnsolvedTargets.DropletProbe Set

variable {μ : Measure ℝ} {m n q : ℕ}

theorem Law.step (h : Law μ) (m q : ℕ) :
    moment μ (m+q) / moment μ m ≤ moment μ (m+1+q) / moment μ (m+1) := by
  let a := moment μ (m+1) / moment μ m
  have ha : 0 ≤ a := (div_pos (h.pos _) (h.pos _)).le
  have k : 0 ≤ ∫ x : ℝ, (x^(m+q+1) - a*x^(m+q)) -
      a^q*(x^(m+1)-a*x^m) ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [h.support] with x hx
    have w : 0 ≤ (x-a)*(x^q-a^q) := by
      rcases le_total x a with l|l
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr l)
          (sub_nonpos.mpr (pow_le_pow_left₀ hx l _))
      exact mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr (pow_le_pow_left₀ ha l _))
    have e : (x^(m+q+1)-a*x^(m+q))-a^q*(x^(m+1)-a*x^m) =
        x^m*((x-a)*(x^q-a^q)) := by rw [pow_succ,pow_succ,pow_add]; ring
    rw [e]
    exact mul_nonneg (pow_nonneg hx m) w
  have t (i : ℕ) : Integrable (fun x => x^(i+1)-a*x^i) μ := (h.finite (i+1)).sub ((h.finite i).const_mul a)
  rw [integral_sub (t _) ((t _).const_mul _),integral_const_mul,
    integral_sub (h.finite _) ((h.finite _).const_mul _),
    integral_sub (h.finite _) ((h.finite _).const_mul _),
    integral_const_mul,integral_const_mul] at k
  change 0 ≤ (moment μ (m+q+1) - a*moment μ (m+q)) -
    a^q * (moment μ (m+1) - a*moment μ m) at k
  have e : a * moment μ m = moment μ (m+1) := div_mul_cancel₀ _ (h.pos m).ne'
  rw [e,sub_self,mul_zero,sub_zero,sub_nonneg,show m+q+1 = m+1+q by omega] at k
  rw [div_le_div_iff₀ (h.pos _) (h.pos _),← e,mul_comm _ (a*_),
    mul_assoc, mul_comm (moment μ m),← mul_assoc]
  exact mul_le_mul_of_nonneg_right k (h.pos _).le

theorem Law.ordered (h : Law μ) (q : ℕ) : Monotone fun i => moment μ (i+q) / moment μ i :=
  monotone_nat_of_le_succ (fun i => h.step i q)

theorem necessary {N k l : ℕ} (h : fits N {(k,q),(l,q)}) (d : l ≤ k) :
    target N k q ≤ target N l q := by
  obtain ⟨μ,g,s,m,p,r⟩ := h
  have w : Law μ := ⟨s,fun i => (m i).1,fun i => (m i).2⟩
  have a := r (k,q) (by simp)
  have b := r (l,q) (by simp)
  unfold target
  dsimp at a b
  rw [← a,← b]
  exact mul_le_mul_of_nonneg_left (w.ordered q (Nat.sub_le_sub_left d N)) (p q).le

/-- Unnormalized moments of two atoms at 1 and t. -/
def line (m : ℕ) (t : ℝ) (j : ℕ) := t^(m+1) + t^j

variable {A B t : ℝ}

theorem line_pos (m j : ℕ) (ht : 1 ≤ t) : 0 < line m t j := by
  have : 0 < t := by linarith
  unfold line
  positivity

theorem line_real (m : ℕ) (ht : 1 ≤ t) : Represents (line m t) := by
  have p : 0 < t := by linarith
  unfold line
  simpa using
    (atom (a := t^(m+1)) (x := 1) (by positivity) zero_lt_one).add (atom zero_lt_one p)

def compare (m n q : ℕ) (A B t : ℝ) :=
  A * line m t (n+q) * line m t m - B * line m t (m+q) * line m t n

theorem line_large (hm : m < n) (hq : 0 < q) (ha : 0 < A) (hab : A ≤ B)
    (ht : 1 ≤ t) (hs : A*t = 4*B) : 0 ≤ compare m n q A B t := by
  have hb := ha.trans_le hab
  have p : 0 < t := by linarith
  have l : line m t n ≤ 2*t^n := by
    unfold line
    linarith [pow_le_pow_right₀ ht (show m+1 ≤ n from hm)]
  have r : line m t (m+q) ≤ 2*t^(m+q) := by
    unfold line
    linarith [pow_le_pow_right₀ ht (show m+1 ≤ m+q by omega)]
  rw [compare,sub_nonneg]
  have d : t^(m+1) ≤ line m t m := le_add_of_nonneg_right (by positivity)
  have e : t^(n+q) ≤ line m t (n+q) := le_add_of_nonneg_left (by positivity)
  have b := line_pos m (m+q) ht
  have c := line_pos m n ht
  have y := line_pos m (n+q) ht
  calc
    _ ≤ B*(2*t^(m+q))*(2*t^n) := by gcongr
    _ = A*t^(n+q)*t^(m+1) := by
      rw [pow_add,pow_add,pow_succ]
      linear_combination -(t^n*t^m*t^q)*hs
    _ ≤ _ := by gcongr

theorem two_ratios (hm : m < n) (hq : 0 < q) (ha : 0 < A) (hab : A ≤ B) :
    ∃ (f : ℕ → ℝ) (g : ℝ), Represents f ∧ 0 < g ∧
      g*(f (m+q)/f m) = A ∧ g*(f (n+q)/f n) = B := by
  have ht : 1 ≤ 4*B/A := (one_le_div ha).mpr (by linarith)
  have z : compare m n q A B 1 ≤ 0 := by
    simp only [compare,line,one_pow]
    linarith
  have w := line_large hm hq ha hab ht (show A*(4*B/A) = 4*B by field_simp)
  have c : Continuous (compare m n q A B) := by unfold compare line; fun_prop
  obtain ⟨t,l,e⟩ := intermediate_value_Icc ht c.continuousOn (show (0:ℝ) ∈ Icc _ _ from ⟨z,w⟩)
  have f := line_pos m m l.1
  have p := line_pos m (m+q) l.1
  have r := line_pos m n l.1
  refine ⟨line m t,A*line m t m / line m t (m+q),line_real m l.1,
    by positivity,by field_simp,?_⟩
  unfold compare at e
  field_simp
  linear_combination e

theorem pair_iff {N k l : ℕ} (a : allowed N {(k,q),(l,q)}) (d : l ≤ k) :
    fits N {(k,q),(l,q)} ↔ target N k q ≤ target N l q := by
  refine ⟨fun h => necessary h d,?_⟩
  intro h
  rcases d.eq_or_lt with e|e
  · subst l
    exact singleton a (by simp)
  have u := a (k,q) (by simp)
  have v := a (l,q) (by simp)
  dsimp at u v
  obtain ⟨f,g,hf,hg,b,c⟩ := two_ratios (m := N-k) (n := N-l) (q := q)
    (by omega) (by omega) (target_pos u.1 u.2.1 u.2.2.1 u.2.2.2) h
  refine realize hf (g := fun _ => g) (fun _ => hg) ?_
  intro z hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact b
  exact c

theorem no_common_order {N k l p : ℕ} (a : allowed N {(k,q),(l,p)}) (h : q ≠ p) :
    fits N {(k,q),(l,p)} := by
  apply gain_only a
  intro i hi j hj e
  simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp_all

theorem at_most_two {N : ℕ} {s : Finset (ℕ × ℕ)} (a : allowed N s)
    (l : s.card ≤ 2)
    (h : ∀ k i q, allowed N {(k,q),(i,q)} → i ≤ k → target N k q ≤ target N i q) :
    fits N s := by
  rcases l.eq_or_lt with e|e
  · obtain ⟨⟨k,q⟩,⟨i,p⟩,_,rfl⟩ := Finset.card_eq_two.mp e
    by_cases b : q = p
    · subst p
      rcases le_total i k with d|d
      · exact (pair_iff a d).mpr (h _ _ _ a d)
      rw [Finset.pair_comm] at a ⊢
      exact (pair_iff a d).mpr (h _ _ _ a d)
    exact no_common_order a b
  exact singleton a (by omega)

end
end Theory.Droplet.MomentFit
end

/- math/DropletThreeWeights.lean -/
section
/-!
# Two weights matching the ratio of the two successive increases

The proposed support is at z and 1 with 0 < z < 1. Write x,y for
the powers of z corresponding to the gaps between the three indices.
The weight formulas are clipped for the intermediate value argument.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false

open MeasureTheory UnsolvedTargets.DropletProbe


open Set Filter Topology

def firstWeight (k x y : ℝ) := max (1-y-k*y*(1-x)) 0
def lastWeight (k x y : ℝ) := max (k*(1-x)-x*(1-y)) 0

def balance (X Y x v a b : ℝ) :=
  X*(v*b+a)*(b+x*a) - Y*(v*b+x*a)*(b+a)

variable {X Y k x y v a b : ℝ}

theorem weights_pos (p : 0 < k) (u : x < 1) (w : y < 1) :
    0 < firstWeight k x y + lastWeight k x y := by
  unfold firstWeight lastWeight
  have h := mul_pos (mul_pos (sub_pos.mpr u) (sub_pos.mpr w)) (add_pos zero_lt_one p)
  linarith only [h,le_max_left (1-y-k*y*(1-x)) 0,le_max_left (k*(1-x)-x*(1-y)) 0]

theorem full_weights (p : 0 < x) (q : 0 < v) (t : X < Y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (w : 0 < a+b) (e : balance X Y x v a b = 0) :
    0 < a ∧ 0 < b := by
  unfold balance at e
  constructor
  · rcases ha.eq_or_lt with rfl|l
    · rw [zero_add] at w
      linarith only [e,mul_pos (sub_pos.mpr t) (mul_pos q (sq_pos_of_pos w))]
    exact l
  rcases hb.eq_or_lt with rfl|l
  · rw [add_zero] at w
    linarith only [e,mul_pos (sub_pos.mpr t) (mul_pos p (sq_pos_of_pos w))]
  exact l

theorem balance_neg (p : 0 < X) (u : 0 < x) (pv : 0 < v) (j : v ≤ 1) (t : X < Y*v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (w : 0 < a+b) : balance X Y x v a b < 0 := by
  have h : 0 < b+a := by rwa [add_comm]
  have r : 0 < b+x*a := by
    rcases ha.eq_or_lt with rfl|l
    · simpa using h
    positivity
  have ht : 0 < Y := pos_of_mul_pos_left (p.trans t) pv.le
  unfold balance
  have e := mul_nonneg (sub_nonneg.mpr j) hb
  have f := mul_nonneg (sub_nonneg.mpr j) (mul_nonneg u.le ha)
  apply sub_neg.mpr
  calc
    _ ≤ X*(b+a)*(b+x*a) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [e]) p.le) r.le
    _ < Y*v*(b+a)*(b+x*a) := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right t h) r
    _ ≤ _ := by linarith only [mul_nonneg (mul_pos ht h).le f]

end
end Theory.Droplet.MomentFit
end

/- math/DropletThreeRoot.lean -/
section
/-!
# A positive solution of the three-point interpolation equation

A continuous expression changes sign before z reaches one. A root
cannot be supported at only one endpoint.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false

open MeasureTheory UnsolvedTargets.DropletProbe


open Set Filter Topology
variable {X Y k : ℝ} {p r q : ℕ}

theorem two_weights (u : 0 < X) (h : X < Y) (l : 0 < k)
    (d : 0 < p) (e : 0 < r) (f : 0 < q) :
    ∃ z a b : ℝ, 0 < z ∧ z < 1 ∧ 0 < a ∧ 0 < b ∧ balance X Y (z^p) (z^q) a b = 0 ∧
      (1-z^r)*(b+z^p*a) = k*(1-z^p)*(z^r*b+a) := by
  let A (z : ℝ) := firstWeight k (z^p) (z^r)
  let B (z : ℝ) := lastWeight k (z^p) (z^r)
  let F (z : ℝ) := balance X Y (z^p) (z^q) (A z) (B z)
  have c : Continuous F := by unfold F A B balance firstWeight lastWeight; fun_prop
  have w : 0 < F 0 := by
    simp only [F,balance,A,B,firstWeight,lastWeight,zero_pow d.ne',zero_pow e.ne',
      zero_pow f.ne',sub_zero,mul_one,mul_zero,zero_mul,add_zero,zero_add,
      max_eq_left l.le,max_eq_left zero_le_one]
    positivity
  have m : Tendsto (fun z : ℝ => Y*z^q) (𝓝[<] 1) (𝓝 Y) := by
    have h₁ : Tendsto (fun z : ℝ => z) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    simpa only [one_pow,mul_one] using (h₁.pow q).const_mul Y
  obtain ⟨t,i,j,v⟩ := ((m.eventually (Ioi_mem_nhds h)).and
    (((show Tendsto (fun z : ℝ => z) (𝓝[<] 1) (𝓝 1) from nhdsWithin_le_nhds).eventually
      (Ioi_mem_nhds zero_lt_one)).and self_mem_nhdsWithin)).exists
  have endpt : F t < 0 := balance_neg u (pow_pos j _) (pow_pos j _)
    (pow_le_one₀ j.le (le_of_lt v)) i (le_max_right _ _) (le_max_right _ _)
    (weights_pos l (pow_lt_one₀ j.le v d.ne') (pow_lt_one₀ j.le v e.ne'))
  obtain ⟨z,a,b⟩ := intermediate_value_Icc' j.le c.continuousOn
    (show (0:ℝ) ∈ Icc (F t) (F 0) from ⟨endpt.le,w.le⟩)
  have y := a.2.trans_lt (show t < 1 from v)
  have x : 0 < z := a.1.lt_of_ne fun z0 => by subst z; exact w.ne b.symm
  have k' := full_weights (pow_pos x p) (pow_pos x q) h (le_max_right _ _) (le_max_right _ _)
    (weights_pos l (pow_lt_one₀ x.le y d.ne') (pow_lt_one₀ x.le y e.ne')) b
  refine ⟨z,A z,B z,x,y,k'.1,k'.2,b,?_⟩
  obtain ⟨g,g'⟩ := k'
  simp only [lt_max_iff,lt_self_iff_false,or_false] at g g'
  unfold A B firstWeight lastWeight
  rw [max_eq_left g.le,max_eq_left g'.le]
  ring

end
end Theory.Droplet.MomentFit
end

/- math/DropletThreeLevels.lean -/
section
/-!
# Interpolation of arbitrary strictly increasing triples by two atoms

The spacings need not be equal. The gain is common at all three
starting exponents and is chosen along with the positive measure.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false

open MeasureTheory UnsolvedTargets.DropletProbe


variable {X Y Z x y v a b g : ℝ} {p q r m : ℕ}

theorem endpoint (d : 0 < x) (e : 0 < y) (u : x < 1) (j : 0 < a) (l : 0 < b)
    (h : X < Y) (t : g*((v*b+x*a)/(b+x*a)) = X) (f : g*((v*b+a)/(b+a)) = Y)
    (k : (1-y)*(b+x*a) = ((Z-Y)/(Y-X))*(1-x)*(y*b+a)) :
    g*((v*y*b+a)/(y*b+a)) = Z := by
  have i : g*((v*y*b+a)/(y*b+a))-Y = g*(1-v)*a*b*(1-y)/((b+a)*(y*b+a)) := by
    rw [← f]
    field_simp
    ring
  have o : Y-X = g*(1-v)*a*b*(1-x)/((b+a)*(b+x*a)) := by
    rw [← t,← f]
    field_simp
    ring
  have w : (1-y)*(b+x*a)*(Y-X) = (Z-Y)*(1-x)*(y*b+a) := by
    rw [k]
    have n := sub_pos.mpr h
    field_simp
  have s : (g*((v*y*b+a)/(y*b+a))-Y)*(1-x)*(y*b+a) = (Z-Y)*(1-x)*(y*b+a) := by
    rw [← w,i,o]
    field_simp
  have n := mul_right_cancel₀ (by positivity : y*b+a ≠ 0) s
  exact sub_left_inj.mp (mul_right_cancel₀ (sub_pos.mpr u).ne' n)

theorem interpolate (u : 0 < X) (h : X < Y) (t : Y < Z)
    (d : 0 < p) (e : 0 < r) (f : 0 < q) (m : ℕ) :
    ∃ (A : ℕ → ℝ) (g : ℝ), Represents A ∧ 0 < g ∧
      g * (A (m+q) / A m) = X ∧
      g * (A (m+p+q) / A (m+p)) = Y ∧
      g * (A (m+p+r+q) / A (m+p+r)) = Z := by
  obtain ⟨z,a,b,j,k,l,w,c,o⟩ := two_weights u h (div_pos (sub_pos.mpr t) (sub_pos.mpr h)) d e f
  let g := Y*((b+a)/(z^q*b+a))
  have vg := u.trans h
  have pg : 0 < g := by unfold g; positivity
  have m₁ : g*((z^q*b+z^p*a)/(b+z^p*a)) = X := by
    unfold g
    unfold balance at c
    field_simp
    linarith only [c]
  have m₂ : g*((z^q*b+a)/(b+a)) = Y := by
    unfold g
    field_simp
  have m₃ := endpoint (pow_pos j p) (pow_pos j r) (pow_lt_one₀ j.le k d.ne') l w h m₁ m₂ o
  let A := fun n : ℕ => b*z^n + (z^(m+p)*a)*1^n
  have rep : Represents A :=
    (atom w j).add (atom (show 0 < z^(m+p)*a by positivity) one_pos)
  refine ⟨A,g,rep,pg,?_,?_,?_⟩
  · rw [← m₁]
    simp only [A,one_pow,mul_one,pow_add]
    field_simp
  · rw [← m₂]
    simp only [A,one_pow,mul_one,pow_add]
    field_simp
  rw [← m₃]
  simp only [A,one_pow,mul_one,pow_add]
  field_simp

end
end Theory.Droplet.MomentFit
end

/- math/PhotonStatisticsThree.lean -/
section
/-!
# Matching any three strictly ordered ratios by a Poisson mixture

The three indices can be unevenly spaced. Only their common
transition order has to be fixed.
-/
namespace Theory.PhotonStatistics
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical
open UnsolvedTargets.DropletProbe (moment)
open Droplet.MomentFit (Law)

open Droplet.MomentFit
variable {X Y Z : ℝ} {m p r q : ℕ}

def firstThree (m p r q : ℕ) (X Y Z : ℝ) :=
  ∃ (P : ℕ → ℝ) (g : ℝ), mixed P ∧ (∀ n, 0 < P n) ∧ HasSum P 1 ∧ 0 < g ∧
    g * (data P (m+q) / data P m) = X ∧
    g * (data P (m+p+q) / data P (m+p)) = Y ∧
    g * (data P (m+p+r+q) / data P (m+p+r)) = Z

theorem three (u : 0 < X) (h : X < Y) (t : Y < Z)
    (d : 0 < p) (e : 0 < r) (f : 0 < q) (m : ℕ) : firstThree m p r q X Y Z := by
  obtain ⟨z,a,b,j,k,l,w,c,o⟩ := two_weights u h (div_pos (sub_pos.mpr t) (sub_pos.mpr h)) d e f
  let g := Y*((b+a)/(z^q*b+a))
  have vg := u.trans h
  have pg : 0 < g := by unfold g; positivity
  have m₁ : g*((z^q*b+z^p*a)/(b+z^p*a)) = X := by
    unfold g
    unfold balance at c
    field_simp
    linarith only [c]
  have m₂ : g*((z^q*b+a)/(b+a)) = Y := by
    unfold g
    field_simp
  have m₃ := endpoint (pow_pos j p) (pow_pos j r) (pow_lt_one₀ j.le k d.ne') l w h m₁ m₂ o
  obtain ⟨α,K,ha,hb,hk,v,o⟩ := adjusted j zero_lt_one w (show 0 < z^(m+p)*a by positivity)
  refine ⟨_,g,⟨_,source_prob _ _ ha.le hb.le,source_support j.le zero_le_one _,rfl⟩,
    v,?_,pg,?_,?_,?_⟩
  · have hh := ((poisson_sum z).mul_left α).add ((poisson_sum 1).mul_left (1-α))
    rw [show α*1+(1-α)*1 = 1 by ring] at hh
    exact hh.congr_fun fun n => source_counts _ _ ha.le hb.le n
  · rw [o,o,div_div_div_cancel_right₀ hk.ne',← m₁]
    simp only [one_pow,mul_one,pow_add]
    field_simp
  · rw [o,o,div_div_div_cancel_right₀ hk.ne',← m₂]
    simp only [one_pow,mul_one,pow_add]
    field_simp
  rw [o,o,div_div_div_cancel_right₀ hk.ne',← m₃]
  simp only [one_pow,mul_one,pow_add]
  field_simp

theorem any_three {P : ℕ → ℝ} (j : ∀ n, 0 < P n) (i : strict P)
    (d : 0 < p) (e : 0 < r) (f : 0 < q) (m : ℕ) :
    firstThree m p r q (data P (m+q)/data P m) (data P (m+p+q)/data P (m+p))
      (data P (m+p+r+q)/data P (m+p+r)) := by
  have h := increasing j i f
  have o (n) : 0 < data P n := mul_pos (by positivity) (j n)
  exact three (div_pos (o _) (o _)) (h (show m < m+p by omega))
    (h (show m+p < m+p+r by omega)) d e f m

end
end Theory.PhotonStatistics
end

/- math/DropletMomentCubic.lean -/
section
/-!
# A sharp cubic inequality for five moments of a positive measure

Integrate a polynomial nonnegative on the whole half-line. The
exponents are m plus 0, 2, 3, 4 and 6 times an arbitrary step.
No probability normalization or negative moment is required.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false

open MeasureTheory UnsolvedTargets.DropletProbe


def cubicTest (a b c d e u s : ℝ) :=
  u^6*a + 3*u^2*(u^2-s^2)*b + 2*s^3*c + 3*(u^2-s^2)*d + e

theorem cubic_identity (x u s : ℝ) :
    cubicTest 1 (x^2) (x^3) (x^4) (x^6) u s =
      (x^2-s*x+u^2)^2 * (x^2+2*s*x+u^2) := by
  unfold cubicTest
  ring

variable {μ : Measure ℝ} {u s : ℝ}

theorem Law.cubic (l : Law μ) (m h : ℕ) (hs : 0 ≤ s) (u : ℝ) :
    0 ≤ cubicTest (moment μ m) (moment μ (m+h*2)) (moment μ (m+h*3))
      (moment μ (m+h*4)) (moment μ (m+h*6)) u s := by
  let f := fun i : ℕ => fun x : ℝ => x^(m+h*i)
  have w : 0 ≤ ∫ x, cubicTest (x^m) (f 2 x) (f 3 x) (f 4 x) (f 6 x) u s ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [l.support] with x p
    have k : cubicTest (x^m) (f 2 x) (f 3 x) (f 4 x) (f 6 x) u s =
        x^m * cubicTest 1 ((x^h)^2) ((x^h)^3) ((x^h)^4) ((x^h)^6) u s := by
      simp only [cubicTest,f,pow_add,pow_mul]
      ring
    rw [k,cubic_identity]
    positivity
  have i (n : ℕ) : Integrable (f n) μ := l.finite _
  have a := (l.finite m).const_mul (u^6)
  have b := (i 2).const_mul (3*u^2*(u^2-s^2))
  have c := (i 3).const_mul (2*s^3)
  have d := (i 4).const_mul (3*(u^2-s^2))
  have ab : Integrable (fun x => u^6*x^m+3*u^2*(u^2-s^2)*f 2 x) μ := a.add b
  have abc : Integrable (fun x => u^6*x^m+3*u^2*(u^2-s^2)*f 2 x+2*s^3*f 3 x) μ :=
    ab.add c
  have abcd : Integrable (fun x => u^6*x^m+3*u^2*(u^2-s^2)*f 2 x+
      2*s^3*f 3 x+3*(u^2-s^2)*f 4 x) μ := abc.add d
  unfold cubicTest at w
  rw [integral_add abcd (i 6),integral_add abc d,
    integral_add ab c,integral_add a b,integral_const_mul,integral_const_mul,
    integral_const_mul,integral_const_mul] at w
  exact w

theorem Law.center (l : Law μ) (m h : ℕ) :
    moment μ (m+h*3)^2 ≤ moment μ (m+h*2) * moment μ (m+h*4) := by
  have p := l.ordered h (show m+h*2 ≤ m+h*3 by omega)
  dsimp only at p
  rw [show m+h*2+h = m+h*3 by omega,show m+h*3+h = m+h*4 by omega,
    div_le_div_iff₀ (l.pos _) (l.pos _),← sq,mul_comm (moment μ (m+h*4))] at p
  exact p

theorem sum_bound {b d v u : ℝ} (e : v^2 = b*d) (hb : 0 < b) :
    2*u*v ≤ u^2*b+d := by
  apply le_of_mul_le_mul_left _ hb
  linarith only [sq_nonneg (u*b-v),e]

theorem cubic_bound {a b c d e u v l : ℝ}
    (hu : 0 < u) (hc : 0 < c) (hb : 0 < b)
    (t : u^6*a+e = 2*u^3*l) (q : v^2 = b*d) (k : c^2 ≤ b*d)
    (p : 0 ≤ cubicTest a b c d e u (2*u*v/c)) :
    v * (4*v^2 - 3*c^2) ≤ l*c^2 := by
  have w := mul_le_mul_of_nonneg_left (sum_bound (u:=u) q hb)
    (show 0 ≤ 3*u^2*(4*v^2-c^2) by
      have : 0 ≤ 4*v^2-c^2 := by linarith only [k,q,sq_nonneg v]
      positivity)
  have z := mul_nonneg (sq_nonneg c) p
  unfold cubicTest at z
  field_simp at z
  apply le_of_mul_le_mul_left _ (show 0 < 2*u^3 by positivity)
  linarith only [z,w,congrArg (· * c^2) t]


theorem cubic_square {a b c d e : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (k : c^2 ≤ b*d) (p : ∀ s : ℝ, 0 ≤ s → ∀ u : ℝ, 0 ≤ cubicTest a b c d e u s) :
    b*d * (4*(b*d)-3*c^2)^2 ≤ (c^2)^2*(a*e) := by
  let u : ℝ := (e/a)^((↑(6:ℕ) : ℝ)⁻¹)
  have hu : 0 < u := by unfold u; positivity
  have eq : u^6*a = e := by
    unfold u
    rw [Real.rpow_inv_natCast_pow (by positivity) (by decide),div_mul_cancel₀ _ ha.ne']
  let v := Real.sqrt (b*d)
  have q : v^2 = b*d := Real.sq_sqrt (by positivity)
  have hv : 0 < v := by unfold v; positivity
  have t : u^6*a+e = 2*u^3*(u^3*a) := by linarith only [eq]
  have y := cubic_bound hu hc hb t q k (p _ (by positivity) u)
  have w : 0 ≤ 4*v^2-3*c^2 := by linarith only [k,q,sq_nonneg v]
  have g := pow_le_pow_left₀ (mul_nonneg hv.le w) y 2
  rw [mul_pow,q,mul_pow,mul_pow,← pow_mul] at g
  rw [show a*e = u^(3*2)*a^2 by rw [← eq]; ring,mul_comm ((c^2)^2)]
  exact g

theorem Law.cubic_square (l : Law μ) (m h : ℕ) :
    let a := moment μ m
    let b := moment μ (m+h*2)
    let c := moment μ (m+h*3)
    let d := moment μ (m+h*4)
    let e := moment μ (m+h*6)
    b*d * (4*(b*d)-3*c^2)^2 ≤ (c^2)^2*(a*e) :=
  MomentFit.cubic_square (l.pos _) (l.pos _) (l.pos _) (l.pos _) (l.pos _) (l.center m h)
    fun _ z => l.cubic m h z

end
end Theory.Droplet.MomentFit
end

/- math/DropletSevenWitness.lean -/
section
/-!
# A positive polynomial with no sixth-order term

The coefficient at six vanishes, so the witness never uses a moment
of the missing charge-one state. It is nonnegative on the whole
nonnegative axis. At rank seven it will have a strictly negative value
on the normalized experimental moments.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false
open MeasureTheory UnsolvedTargets.DropletProbe

def coeff : Fin 8 → ℝ := ![21600,-102119,155918,-83207,16846,-974,0,1]

def test (m : ℕ → ℝ) :=
  21600*m 0 - 102119*m 1 + 155918*m 2 - 83207*m 3 + 16846*m 4 - 974*m 5 + m 7

theorem expansion (m : ℕ → ℝ) : (∑ i : Fin 8, coeff i*m i.val) = test m := by
  norm_num [Fin.sum_univ_succ,coeff,test]
  ring

theorem sos (x : ℝ) :
    test (fun j => x^j) = 24*(-30+71*x-24*x^2+x^3)^2 + x*(11+17*x-12*x^2+x^3)^2 := by
  unfold test
  ring

theorem Law.test_nonneg {μ : Measure ℝ} (h : Law μ) {b : ℝ} (hb : 0 < b) :
    0 ≤ test (fun i => b^i * moment μ i) := by
  let f := fun (i : Fin 8) (x : ℝ) => (coeff i*b^i.val)*x^i.val
  have k : 0 ≤ ∫ x, ∑ i, f i x ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [h.support] with x hx
    have e : (∑ i, f i x) = test (fun j => (b*x)^j) := by
      rw [← expansion]
      simp only [f,mul_pow,mul_assoc]
    rw [e,sos]
    positivity
  rw [integral_finsetSum _ (fun i _ => (h.finite i.val).const_mul (coeff i*b^i.val))] at k
  rw [← expansion]
  simpa only [f,integral_const_mul,mul_assoc,moment] using k

theorem negative : test (fun j => column 7 (7-j)) = -6735738896/823543 := by
  norm_num [test,column,Finset.sum_range_succ,Nat.factorial]

theorem scale_test (a : ℝ) (m : ℕ → ℝ) : test (fun i => a*m i) = a*test m := by
  unfold test
  ring

/-- Two common gains on the seven selected transitions leave only
a mass normalization and one dilation of the radial coordinate. -/
theorem calibrate {u v : ℝ} (hu : 0 < u) (hv : 0 < v) {r : ℕ → ℝ} (h : 0 < r 4)
    (e0 : u*r 2 = r 0) (e1 : u*r 3 = r 1) (e2 : u*r 4 = r 2)
    (e3 : u*r 5 = r 3) (e5 : u*r 7 = r 5) (g0 : v*r 3 = r 0) (g1 : v*r 4 = r 1) :
    ∃ b : ℝ, 0 < b ∧ ∀ j ≤ 7, j ≠ 6 → b^j*r j = r 0 := by
  have s : v^2 = u^3 := by
    apply mul_right_cancel₀ h.ne'
    linear_combination v*g1 - v*e1 + u*g0 - u*e0 - u^2*e2
  let b := v/u
  have sqb : b^2 = u := by
    unfold b
    rw [div_pow,s]
    field_simp
  have cub : b*u = v := div_mul_cancel₀ _ hu.ne'
  have first : b*r 1 = r 0 := by rw [← e1,← mul_assoc,cub,g0]
  have next (j : ℕ) (a : b^j*r j = r 0) (e : u*r (j+2) = r j) :
      b^(j+2)*r (j+2) = r 0 := by rw [pow_add,sqb,mul_assoc,e,a]
  have zero : b^0*r 0 = r 0 := by simp
  have two := next 0 zero e0
  have three := next 1 (by simpa using first) e1
  have five := next 3 three e3
  refine ⟨b,by unfold b; positivity,?_⟩
  intro j hj h6
  interval_cases j
  · exact zero
  · simpa using first
  · exact two
  · exact three
  · exact next 2 two e2
  · exact five
  · exact (h6 rfl).elim
  exact next 5 five e5

end
end Theory.Droplet.MomentFit
end

/- math/DropletSeven.lean -/
section
/-!
# Seven readings rule out every nonnegative radial law at rank seven

There is a common independent gain for each of orders two and three.
The two order-three readings link the two parity chains and fix their
relative scales. No order-one reading or charge-one moment is used.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.DropletProbe MeasureTheory

def seven : Finset (ℕ × ℕ) := {(2,2),(4,2),(5,2),(6,2),(7,2),(7,3),(6,3)}

theorem legal : allowed 7 seven ∧ seven.card = 7 := by
  constructor
  · intro z hz
    simp only [seven,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with h|h|h|h|h|h|h <;> subst z <;> decide
  decide

theorem normalize {N i q : ℕ} {g : ℕ → ℝ} {μ : Measure ℝ} (p : ∀ j, 0 < moment μ j)
    {s : Finset (ℕ × ℕ)} (a : allowed N s)
    (f : ∀ z ∈ s, g z.2 * (moment μ (N-z.1+z.2) / moment μ (N-z.1)) =
      column N (z.1-z.2) / column N z.1)
    (hi : i ≤ N) (hz : (N-i,q) ∈ s) :
    g q * (moment μ (i+q) / column N (N-(i+q))) = moment μ i / column N (N-i) := by
  have b := a _ hz
  have e := f _ hz
  dsimp at b e
  rw [Nat.sub_sub_self hi,Nat.sub_sub] at e
  have u := positive (N := N) (k := N-i) (by omega) (by omega)
  have v := positive (N := N) (k := N-(i+q)) (by omega) (by omega)
  rw [← mul_div_assoc,div_eq_div_iff (p i).ne' u.ne'] at e
  rw [← mul_div_assoc,div_eq_div_iff v.ne' u.ne',e,mul_comm _ (moment μ i)]

theorem no_seven : ¬fits 7 seven := by
  rintro ⟨μ,g,hμ,h,hg,f⟩
  have a : Law μ := ⟨hμ,fun i => (h i).1,fun i => (h i).2⟩
  let m := fun i => column 7 (7-i)
  let r := fun i => moment μ i / m i
  have p (i : ℕ) (hi : i ≤ 7) (ne : i ≠ 6) : 0 < m i :=
    positive (by omega) (by omega)
  have eq (i q : ℕ) (hi : i ≤ 7) (hz : (7-i,q) ∈ seven) : g q*r (i+q) = r i :=
    normalize a.pos legal.1 f hi hz
  obtain ⟨b,hb,hb'⟩ := calibrate (hg 2) (hg 3) (r := r)
    (div_pos (a.pos _) (p 4 (by decide) (by decide)))
    (eq 0 2 (by decide) (by decide)) (eq 1 2 (by decide) (by decide))
    (eq 2 2 (by decide) (by decide)) (eq 3 2 (by decide) (by decide))
    (eq 5 2 (by decide) (by decide)) (eq 0 3 (by decide) (by decide))
    (eq 1 3 (by decide) (by decide))
  have e (i : ℕ) (hi : i ≤ 7) (ne : i ≠ 6) : b^i*moment μ i = r 0*m i := by
    rw [← hb' i hi ne,mul_assoc]
    exact congrArg (b^i * ·) (div_mul_cancel₀ _ (p i hi ne).ne').symm
  have k : test (fun i => b^i * moment μ i) = r 0*test m := by
    rw [← scale_test]
    simp only [test,e 0 (by decide) (by decide),e 1 (by decide) (by decide),e 2 (by decide) (by decide),
      e 3 (by decide) (by decide),e 4 (by decide) (by decide),e 5 (by decide) (by decide),
      e 7 (by decide) (by decide)]
  have d : test m < 0 := negative.trans_lt (by norm_num)
  have g0 : 0 < r 0 := div_pos (a.pos _) (p 0 (by decide) (by decide))
  exact (mul_neg_of_pos_of_neg g0 d).not_ge (k ▸ a.test_nonneg hb)

end
end Theory.Droplet.MomentFit
end

/- math/DropletRankPolynomials.lean -/
section
/-!
# The obstruction polynomials at arbitrary rank

Write N = m+7. Multiplying column k by N^k/m! leaves a polynomial of
degree at most seven in m. The same nonnegative polynomial in the
radial variable, with the dilation 7/N, excludes a positive moment fit
at every N ≥ 7. For the two-reading test a second polynomial has
positive coefficients after shifting the origin to N = 26.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.DropletProbe

def rising (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => rising x k * (x+k+1)

theorem factorial_split (m j : ℕ) :
    ((m+j).factorial:ℝ) = m.factorial*rising m j := by
  induction j with
  | zero => simp [rising]
  | succ j ih =>
    rw [show m+(j+1) = m+j+1 by omega,Nat.factorial_succ,rising]
    push_cast
    rw [ih]
    ring

def poly (x : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k+1),
    (-1:ℝ)^j * rising x (7-k+j) * (x+7)^(k-j) / j.factorial

theorem polynomial (m k : ℕ) (hk : k ≤ 7) :
    (m+7:ℝ)^k * column (m+7) k = m.factorial * poly m k := by
  rw [column,poly,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have h := Finset.mem_range.mp hj
  have hkj : j ≤ k := by omega
  rw [show m+7-k+j = m+(7-k+j) by omega,factorial_split]
  push_cast
  rw [show (m+7:ℝ)^k = (m+7:ℝ)^(k-j)*(m+7:ℝ)^j by
    rw [← pow_add,Nat.sub_add_cancel hkj]]
  field_simp

/- Negating the witness gives a polynomial with strictly positive
coefficients in N−7. -/
set_option maxHeartbeats 2400000 in
theorem cert_sign (x : ℝ) (hx : 0 ≤ x) :
    test (fun j => 7^j * poly x (7-j)) < 0 := by
  rw [← neg_pos]
  norm_num [test,poly,Finset.sum_range_succ,Nat.factorial,rising]
  ring_nf
  linarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4, pow_nonneg hx 5,
    pow_nonneg hx 6, pow_nonneg hx 7]

set_option maxHeartbeats 2400000 in
theorem pair_sign (x : ℝ) (hx : 0 ≤ x) :
    poly (x+19) 3 * poly (x+19) 6 < poly (x+19) 4 * poly (x+19) 5 := by
  rw [← sub_pos]
  norm_num [poly,Finset.sum_range_succ,Nat.factorial,rising]
  ring_nf
  linarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4, pow_nonneg hx 5,
    pow_nonneg hx 6, pow_nonneg hx 7, pow_nonneg hx 8, pow_nonneg hx 9,
    pow_nonneg hx 10, pow_nonneg hx 11, pow_nonneg hx 12, pow_nonneg hx 13,
    pow_nonneg hx 14]

theorem rank_test (m : ℕ) :
    test (fun j => (7/(m+7:ℝ))^j * column (m+7) (7-j)) < 0 := by
  let r := (m.factorial:ℝ)/(m+7:ℝ)^7
  have a (j : ℕ) (h : j ≤ 7) :
      (7/(m+7:ℝ))^j * column (m+7) (7-j) = r*(7^j*poly m (7-j)) := by
    unfold r
    rw [div_pow,show (m+7:ℝ)^7 = (m+7:ℝ)^j*(m+7:ℝ)^(7-j) by
      rw [← pow_add,Nat.add_sub_of_le h]]
    have k := polynomial m (7-j) (by omega)
    field_simp
    linear_combination k
  have e : test (fun j => (7/(m+7:ℝ))^j * column (m+7) (7-j)) =
      r*test (fun j => 7^j*poly m (7-j)) := by
    rw [← scale_test]
    simp only [test,a 0 (by decide),a 1 (by decide),a 2 (by decide),a 3 (by decide),
      a 4 (by decide),a 5 (by decide),a 7 (by decide)]
  rw [e]
  exact mul_neg_of_pos_of_neg (by unfold r; positivity) (cert_sign m (by positivity))

theorem pair_fails {N : ℕ} (hn : 26 ≤ N) : ¬fits N {(6,2),(5,2)} := by
  obtain ⟨m,rfl⟩ : ∃ m, N = m+7 := ⟨N-7,by omega⟩
  intro h
  have b := necessary h (by decide)
  rw [target,target,div_le_div_iff₀ (positive (by omega) (by decide))
    (positive (by omega) (by decide))] at b
  change column (m+7) 4 * column (m+7) 5 ≤ column (m+7) 3 * column (m+7) 6 at b
  have e (i j : ℕ) (hi : i ≤ 7) (hj : j ≤ 7) (s : i+j = 9) :
      (m+7:ℝ)^9 * (column (m+7) i * column (m+7) j) =
      (m.factorial:ℝ)^2 * (poly m i * poly m j) := by
    rw [← s,pow_add,sq]
    rw [show ∀ a b c d : ℝ, a*b*(c*d) = (a*c)*(b*d) by intros; ring,
      polynomial m i hi,polynomial m j hj]
    ring
  have k := mul_le_mul_of_nonneg_left b (show 0 ≤ (m+7:ℝ)^9 by positivity)
  rw [e 4 5 (by decide) (by decide) (by decide),e 3 6 (by decide) (by decide) (by decide),
    mul_le_mul_iff_right₀ (by positivity : 0 < (m.factorial:ℝ)^2)] at k
  have p := pair_sign ((m:ℝ)-19) (by
    have r : 19 ≤ m := by omega
    exact sub_nonneg.mpr (by exact_mod_cast r))
  rw [sub_add_cancel] at p
  exact p.not_ge k

end
end Theory.Droplet.MomentFit
end

/- math/DropletInteger.lean -/
section
/-!
# Integer certificates for the first two-reading reversal

The jth truncated sum is stored with the common denominator N^j j!.
A final rescaling gives all columns the same denominator N^N N!.
Thus a ratio comparison is checked by integer multiplication. Within
each order we only need adjacent legal charges, skipping charge q+1.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.DropletProbe

def numerator (N k : ℕ) : ℕ → ℤ
  | 0 => (N-k).factorial
  | j+1 => numerator N k j * (N:ℤ) * (j+1:ℤ) +
    (-1:ℤ)^(j+1) * (N-k+(j+1)).factorial

def scaled (N k : ℕ) : ℤ :=
  numerator N k k * (N:ℤ)^(N-k) * (k+1).ascFactorial (N-k)

variable {N k l q : ℕ}

theorem numerator_eq (hn : 0 < N) (k j : ℕ) :
    (numerator N k j:ℝ) = (N:ℝ)^j*j.factorial*
      ∑ i ∈ Finset.range (j+1),
        (-1:ℝ)^i * (Nat.factorial (N-k+i):ℝ) / ((N:ℝ)^i * Nat.factorial i) := by
  induction j with
  | zero => simp [numerator]
  | succ j ih =>
    rw [numerator,Finset.sum_range_succ]
    push_cast
    rw [ih,mul_add ((N:ℝ)^(j+1)*(j+1).factorial),
      mul_div_cancel₀ _ (show (N:ℝ)^(j+1)*(j+1).factorial ≠ 0 by positivity)]
    rw [Nat.factorial_succ,pow_succ]
    push_cast
    ring

theorem scaled_eq (hn : 0 < N) (hk : k ≤ N) :
    (scaled N k:ℝ) = ((N:ℝ)^N*N.factorial)*column N k := by
  rw [scaled,column]
  push_cast
  rw [numerator_eq hn]
  have e : ((k.factorial:ℝ)*(k+1).ascFactorial (N-k)) = (N.factorial:ℝ) := by
    exact_mod_cast (Nat.factorial_mul_ascFactorial k (N-k)).trans
      (congrArg Nat.factorial (Nat.add_sub_of_le hk))
  have p : (N:ℝ)^k * N^(N-k) = (N:ℝ)^N := by rw [← pow_add,Nat.add_sub_of_le hk]
  rw [← e,← p]
  ring

theorem scaled_le (hn : 0 < N) (hk : k ≤ N) (hl : l ≤ N) (ka : k ≠ 1) (la : l ≠ 1) :
    scaled N (k-q)*scaled N l ≤ scaled N (l-q)*scaled N k ↔
    target N k q ≤ target N l q := by
  rw [target,target,div_le_div_iff₀ (positive hk ka) (positive hl la)]
  have h : 0 < ((N:ℝ)^N*N.factorial)^2 := by positivity
  rw [← mul_le_mul_iff_right₀ h]
  rw [← Int.cast_le (R := ℝ),Int.cast_mul,Int.cast_mul,scaled_eq hn (show k-q ≤ N by omega),
    scaled_eq hn hl,scaled_eq hn (show l-q ≤ N by omega),scaled_eq hn hk]
  ring_nf

def prev (k q : ℕ) := if k = q+2 then q else k-1

def testOrder (N : ℕ) : Bool :=
  (List.range (N+1)).all fun k => (List.range (k+1)).all fun q =>
    decide (2 ≤ q ∧ q+2 ≤ k →
      scaled N (k-q) * scaled N (prev k q) ≤ scaled N (prev k q-q) * scaled N k)

theorem step_le (hn : 0 < N) (ok : testOrder N = true) (hk : k ≤ N)
    (hq : 2 ≤ q) (h : q+2 ≤ k) : target N k q ≤ target N (prev k q) q := by
  have a := List.all_eq_true.mp ok k (List.mem_range.mpr (by omega))
  have b := of_decide_eq_true (List.all_eq_true.mp a q (List.mem_range.mpr (by omega)))
  have hp : q ≤ prev k q ∧ prev k q < k := by unfold prev; split <;> omega
  exact (scaled_le hn hk (by omega) (by omega) (by omega)).mp (b ⟨hq,h⟩)

theorem order_le (hn : 0 < N) (ok : testOrder N = true) (hk : k ≤ N)
    (hq : 2 ≤ q) (hl : q ≤ l) (hlk : l ≤ k) (el : l-q ≠ 1) (ek : k-q ≠ 1) :
    target N k q ≤ target N l q := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases hlk.eq_or_lt with e|e
    · rw [e]
    have hp : l ≤ prev k q ∧ prev k q < k ∧ prev k q-q ≠ 1 := by
      unfold prev
      split <;> omega
    exact (step_le hn ok hk hq (by omega)).trans
      (ih _ hp.2.1 (by omega) hp.1 hp.2.2)

set_option maxHeartbeats 5000000 in
theorem below26 : (List.range 26).all testOrder = true := by decide +kernel

theorem reversal : ¬fits 26 {(6,2),(5,2)} := by
  intro h
  have bad := (scaled_le (N := 26) (k := 6) (l := 5) (q := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)).mpr (necessary h (by decide))
  exact (by decide +kernel : ¬scaled 26 (6-2)*scaled 26 5 ≤ scaled 26 (5-2)*scaled 26 6) bad

end
end Theory.Droplet.MomentFit
end

/- math/DropletSmallLaws.lean -/
section
/-!
# Exact atomic laws through rank six

The required exponents are 0 to N−2 and N. The missing exponent
corresponds to the zero charge-one vector. Each list of positive
masses works simultaneously for every permitted reading at that
rank, with every gain equal to one.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.DropletProbe

variable {s : Finset (ℕ × ℕ)}

set_option maxHeartbeats 1600000 in
theorem all2 (h : allowed 2 s) : fits 2 s := by
  have a0 := atom (a := 1/3) (x := 1) (by norm_num) (by norm_num)
  have a1 := atom (a := 5/12) (x := 2) (by norm_num) (by norm_num)
  refine all_readings ((a0.add a1)) ?_ h
  intro k hk ne
  interval_cases k <;> first | exact (ne rfl).elim | norm_num [column, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 1600000 in
theorem all3 (h : allowed 3 s) : fits 3 s := by
  have a0 := atom (a := 3/5) (x := 1/3) (by norm_num) (by norm_num)
  have a1 := atom (a := 16/135) (x := 3) (by norm_num) (by norm_num)
  have a2 := atom (a := 1/45) (x := 5) (by norm_num) (by norm_num)
  refine all_readings (((a0.add a1).add a2)) ?_ h
  intro k hk ne
  interval_cases k <;> first | exact (ne rfl).elim | norm_num [column, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 1600000 in
theorem all4 (h : allowed 4 s) : fits 4 s := by
  have a0 := atom (a := 386/525) (x := 1/2) (by norm_num) (by norm_num)
  have a1 := atom (a := 3/200) (x := 3) (by norm_num) (by norm_num)
  have a2 := atom (a := 43/896) (x := 4) (by norm_num) (by norm_num)
  have a3 := atom (a := 49/19200) (x := 8) (by norm_num) (by norm_num)
  refine all_readings ((((a0.add a1).add a2).add a3)) ?_ h
  intro k hk ne
  interval_cases k <;> first | exact (ne rfl).elim | norm_num [column, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 1600000 in
theorem all5 (h : allowed 5 s) : fits 5 s := by
  have a0 := atom (a := 704/1125) (x := 1/2) (by norm_num) (by norm_num)
  have a1 := atom (a := 37/450) (x := 1) (by norm_num) (by norm_num)
  have a2 := atom (a := 329/3000) (x := 2) (by norm_num) (by norm_num)
  have a3 := atom (a := 839/56250) (x := 5) (by norm_num) (by norm_num)
  have a4 := atom (a := 157/225000) (x := 10) (by norm_num) (by norm_num)
  refine all_readings (((((a0.add a1).add a2).add a3).add a4)) ?_ h
  intro k hk ne
  interval_cases k <;> first | exact (ne rfl).elim | norm_num [column, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 1600000 in
theorem all6 (h : allowed 6 s) : fits 6 s := by
  have a0 := atom (a := 46550962890625/117751117118229) (x := 1/50) (by norm_num) (by norm_num)
  have a1 := atom (a := 13301/9840768) (x := 1) (by norm_num) (by norm_num)
  have a2 := atom (a := 16532543/54860085) (x := 3/2) (by norm_num) (by norm_num)
  have a3 := atom (a := 4261342625/27296985024) (x := 8/5) (by norm_num) (by norm_num)
  have a4 := atom (a := 36377125/12714623712) (x := 39/5) (by norm_num) (by norm_num)
  have a5 := atom (a := 531206933/4053752749440) (x := 9) (by norm_num) (by norm_num)
  refine all_readings ((((((a0.add a1).add a2).add a3).add a4).add a5)) ?_ h
  intro k hk ne
  interval_cases k <;> first | exact (ne rfl).elim | norm_num [column, Finset.sum_range_succ, Nat.factorial]

theorem small {N : ℕ} (lo : 2 ≤ N) (hi : N ≤ 6) (h : allowed N s) : fits N s := by
  interval_cases N
  · exact all2 h
  · exact all3 h
  · exact all4 h
  · exact all5 h
  exact all6 h

end
end Theory.Droplet.MomentFit
end

/- math/DropletThreshold.lean -/
section
/-!
# Sharp rank thresholds for the positive moment model

All allowed readings are compatible through rank six. At rank seven
a seven-reading obstruction survives independent order gains. Among
tests with at most two readings, rank 26 is the first failure.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.DropletProbe

theorem pairs {N : ℕ} {s : Finset (ℕ × ℕ)} (hn : 2 ≤ N) (a : allowed N s)
    (h : N < 26) (l : s.card ≤ 2) : fits N s := by
  have ok := List.all_eq_true.mp below26 N (List.mem_range.mpr h)
  apply at_most_two a l
  intro k i q b d
  have g := b (k,q) (by simp)
  have f := b (i,q) (by simp)
  exact order_le (by omega) ok g.2.2.1 g.1 f.2.1 d f.2.2.2 g.2.2.2

theorem solution : UnsolvedTargets.dropletMomentThreshold := by
  refine ⟨?_,⟨seven,legal.1,legal.2.le,no_seven⟩,reversal⟩
  intro N hn s a b
  rcases b with h|h|⟨h,l⟩
  · exact small hn h a
  · exact singleton a h
  exact pairs hn a h l

end
end Theory.Droplet.MomentFit
end

/- math/DropletDichotomy.lean -/
section
/-!
# The complete rank classification for moment fits

The seven charges are kept fixed as N varies. This shifts every
moment exponent by N−7. The polynomial certificate remains valid
after multiplication by x^(N−7) and a positive change of scale.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false
open MeasureTheory UnsolvedTargets.DropletProbe

theorem Law.shifted {μ : Measure ℝ} (h : Law μ) (m : ℕ) {b : ℝ} (hb : 0 < b) :
    0 ≤ test (fun i => b^i * moment μ (m+i)) := by
  let f := fun (i : Fin 8) (x : ℝ) => (coeff i*b^i.val)*x^(m+i.val)
  have k : 0 ≤ ∫ x, ∑ i, f i x ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [h.support] with x hx
    have e : (∑ i, f i x) = x^m * test (fun j => (b*x)^j) := by
      rw [← expansion,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold f
      rw [mul_pow,pow_add]
      ring
    rw [e,sos]
    positivity
  rw [integral_finsetSum _ (fun i _ => (h.finite (m+i.val)).const_mul (coeff i*b^i.val))] at k
  rw [← expansion]
  simpa only [f,integral_const_mul,mul_assoc,moment] using k

theorem seven_legal {N : ℕ} (h : 7 ≤ N) : allowed N seven := by
  intro z hz
  obtain ⟨a,b,c,d⟩ := legal.1 z hz
  exact ⟨a,b,c.trans h,d⟩

theorem seven_fails {N : ℕ} (hn : 7 ≤ N) : ¬fits N seven := by
  obtain ⟨m,rfl⟩ : ∃ m, N = m+7 := ⟨N-7,by omega⟩
  rintro ⟨μ,g,hμ,h,hg,f⟩
  have a : Law μ := ⟨hμ,fun i => (h i).1,fun i => (h i).2⟩
  let w := fun j => column (m+7) (7-j)
  let r := fun j => moment μ (m+j) / w j
  have p (j : ℕ) (hj : j ≤ 7) (ne : j ≠ 6) : 0 < w j :=
    positive (by omega) (by omega)
  have eq (i q : ℕ) (hi : i+q ≤ 7) (hz : (7-i,q) ∈ seven) : g q*r (i+q) = r i := by
    have e := normalize (i := m+i) (q := q) a.pos (seven_legal hn) f (by omega)
      (by rwa [show m+7-(m+i) = 7-i by omega])
    rw [show m+7-(m+i) = 7-i by omega,show m+7-(m+i+q) = 7-(i+q) by omega,
      add_assoc m i q] at e
    exact e
  obtain ⟨b,hb,hb'⟩ := calibrate (hg 2) (hg 3) (r := r)
    (div_pos (a.pos _) (p 4 (by decide) (by decide)))
    (eq 0 2 (by decide) (by decide)) (eq 1 2 (by decide) (by decide))
    (eq 2 2 (by decide) (by decide)) (eq 3 2 (by decide) (by decide))
    (eq 5 2 (by decide) (by decide)) (eq 0 3 (by decide) (by decide))
    (eq 1 3 (by decide) (by decide))
  let c := 7/(m+7:ℝ)
  have e (i : ℕ) (hi : i ≤ 7) (ne : i ≠ 6) :
      (c*b)^i * moment μ (m+i) = r 0*(c^i*w i) := by
    have k := hb' i hi ne
    change b^i*(moment μ (m+i)/w i) = r 0 at k
    rw [← mul_div_assoc,div_eq_iff (p i hi ne).ne'] at k
    rw [mul_pow,mul_assoc,k]
    ring
  have z : test (fun i => (c*b)^i * moment μ (m+i)) =
      r 0 * test (fun i => c^i*w i) := by
    rw [← scale_test]
    simp only [test,e 0 (by decide) (by decide),e 1 (by decide) (by decide),
      e 2 (by decide) (by decide),e 3 (by decide) (by decide),e 4 (by decide) (by decide),
      e 5 (by decide) (by decide),e 7 (by decide) (by decide)]
  have t := a.shifted m (show 0 < c*b by unfold c; positivity)
  rw [z] at t
  have g0 : 0 < r 0 := div_pos (a.pos _) (p 0 (by decide) (by decide))
  exact (mul_neg_of_pos_of_neg g0 (rank_test m)).not_ge t

theorem complete {N : ℕ} (hn : 2 ≤ N) :
    ((∀ s, allowed N s → fits N s) ↔ N ≤ 6) ∧
    ((∀ s, allowed N s → s.card ≤ 2 → fits N s) ↔ N ≤ 25) := by
  constructor
  · refine ⟨fun h => ?_,fun b _ a => small hn b a⟩
    by_contra! n
    exact seven_fails n (h seven (seven_legal n))
  refine ⟨fun h => ?_,fun b _ a l => pairs hn a (by omega) l⟩
  by_contra! n
  apply pair_fails n
  apply h _ _ Finset.card_le_two
  intro z hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl <;> dsimp <;> omega

end
end Theory.Droplet.MomentFit
end

/- math/DropletTolerance.lean -/
section
/-!
# Relative errors with an unknown gain for each order

The law must reproduce a two-sided relative interval for each
target. At zero tolerance this is the original moment problem.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false

open MeasureTheory UnsolvedTargets.DropletProbe

/-- The first argument is the value predicted by a positive measure. -/
def within (δ x y : ℝ) : Prop := (1-δ)*y ≤ x ∧ x ≤ (1+δ)*y

def estimated (μ : Measure ℝ) (g : ℕ → ℝ) (N k q : ℕ) :=
  g q * (moment μ (N-k+q) / moment μ (N-k))

def compatible (N : ℕ) (s : Finset (ℕ × ℕ)) (δ : ℝ) :=
  ∃ (μ : Measure ℝ) (g : ℕ → ℝ), Law μ ∧ (∀ q, 0 < g q) ∧
    ∀ z ∈ s, within δ (estimated μ g N z.1 z.2) (target N z.1 z.2)

variable {δ ε x y a b : ℝ} {N : ℕ} {s : Finset (ℕ × ℕ)}

theorem within.mono (h : within δ x y) (p : 0 ≤ y) (e : δ ≤ ε) : within ε x y :=
  ⟨(mul_le_mul_of_nonneg_right (by linarith only [e] : 1-ε ≤ 1-δ) p).trans h.1,
   h.2.trans (mul_le_mul_of_nonneg_right (by linarith only [e] : 1+δ ≤ 1+ε) p)⟩

theorem within.scale (h : within δ x y) (p : 0 ≤ b) : within δ (b*x) (b*y) := by
  constructor <;> rw [mul_left_comm]
  · exact mul_le_mul_of_nonneg_left h.1 p
  exact mul_le_mul_of_nonneg_left h.2 p

theorem compatible.mono (h : compatible N s δ) (a : allowed N s) (e : δ ≤ ε) :
    compatible N s ε := by
  obtain ⟨μ,g,l,p,r⟩ := h
  refine ⟨μ,g,l,p,fun z hz => ?_⟩
  obtain ⟨u,v,w,k⟩ := a z hz
  exact (r z hz).mono (target_pos u v w k).le e

theorem compatible_zero : compatible N s 0 ↔ fits N s := by
  constructor
  · rintro ⟨μ,g,l,p,r⟩
    refine ⟨μ,g,l.support,fun i => ⟨l.finite i,l.pos i⟩,p,fun z h => ?_⟩
    have a := r z h
    simp only [within,sub_zero,one_mul,add_zero] at a
    exact le_antisymm a.2 a.1
  rintro ⟨μ,g,l,f,p,r⟩
  refine ⟨μ,g,⟨l,fun i => (f i).1,fun i => (f i).2⟩,p,fun z h => ?_⟩
  simp [within,estimated,target,r z h]

theorem within.normalize {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hy : 0 < y)
    (h : within δ (a * (x/u)) (y/v)) : within δ (a * (x/y)) (u/v) := by
  have p := h.scale (div_pos hu hy).le
  rwa [show u/y*(a*(x/u)) = a*(x/y) by field_simp,
    show u/y*(y/v) = u/v by field_simp] at p

end
end Theory.Droplet.MomentFit
end

/- math/DropletFourRatios.lean -/
section
/-!
# The four transition powers and their two gain-independent ratios

The gains may be chosen independently for the two different orders.
Only a comparison within a single order cancels a gain.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false

open MeasureTheory UnsolvedTargets.DropletProbe


def four : Finset (ℕ × ℕ) := {(6,2),(2,2),(6,3),(3,3)}

theorem four_legal {N : ℕ} (hn : 6 ≤ N) : allowed N four ∧ four.card = 4 := by
  refine ⟨?_,by decide⟩
  intro z h
  simp only [four,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl <;> dsimp <;> omega

def feasibleRatios (x y : ℝ) : Prop := x * (4*x-3*y)^2 ≤ y^2

variable {μ : Measure ℝ} {g : ℕ → ℝ} {N : ℕ}

theorem Law.ratios (l : Law μ) (hg : ∀ i, 0 < g i) (hn : 6 ≤ N) :
    feasibleRatios (estimated μ g N 6 2 / estimated μ g N 2 2)
      (estimated μ g N 6 3 / estimated μ g N 3 3) := by
  let m := N-6
  have u (i) : 0 < moment μ (m+i) := l.pos _
  have v := l.cubic_square m 1
  dsimp only [one_mul] at v
  let a := moment μ m
  let b := moment μ (m+2)
  let c := moment μ (m+3)
  let d := moment μ (m+4)
  let e := moment μ (m+6)
  have ha : 0 < a := l.pos _
  have he : 0 < e := l.pos _
  have hx : estimated μ g N 6 2 / estimated μ g N 2 2 = b*d/(a*e) := by
    unfold estimated
    rw [show N-2 = m+4 by omega,show m+4+2 = m+6 by omega]
    change g 2 * (b/a) / (g 2 * (e/d)) = _
    have := hg 2
    have hd : 0 < d := u _
    field_simp
  have hy : estimated μ g N 6 3 / estimated μ g N 3 3 = c^2/(a*e) := by
    unfold estimated
    rw [show N-3 = m+3 by omega,show m+3+3 = m+6 by omega]
    change g 3 * (c/a) / (g 3 * (e/c)) = _
    have := hg 3
    have hc : 0 < c := u _
    field_simp
  rw [hx,hy,feasibleRatios]
  change b*d * (4*(b*d)-3*c^2)^2 ≤ (c^2)^2*(a*e) at v
  field_simp
  linarith only [v]

def outer (N : ℕ) := (column N 4 * column N 2)/(column N 6 * column N 0)

def innerRatio (N : ℕ) := column N 3 ^ 2/(column N 6 * column N 0)

theorem outer_eq (hn : 6 ≤ N) : target N 6 2 / target N 2 2 = outer N := by
  have h := positive hn (by decide)
  have a := positive (N:=N) (k:=2) (by omega) (by decide)
  have b := positive (N:=N) (k:=0) (by omega) (by decide)
  change column N 4 / column N 6 / (column N 0 / column N 2) = _
  unfold outer
  field_simp

theorem inner_eq (hn : 6 ≤ N) : target N 6 3 / target N 3 3 = innerRatio N := by
  have h := positive hn (by decide)
  have a := positive (N:=N) (k:=3) (by omega) (by decide)
  have b := positive (N:=N) (k:=0) (by omega) (by decide)
  change column N 3 / column N 6 / (column N 0 / column N 3) = _
  unfold innerRatio
  field_simp

theorem outer_pos (hn : 6 ≤ N) : 0 < outer N := by
  rw [← outer_eq hn]
  exact div_pos (target_pos (by decide) (by decide) hn (by decide))
    (target_pos (by decide) (by decide) (by omega) (by decide))

theorem inner_pos (hn : 6 ≤ N) : 0 < innerRatio N := by
  rw [← inner_eq hn]
  exact div_pos (target_pos (by decide) (by decide) hn (by decide))
    (target_pos (by decide) (by decide) (by omega) (by decide))

end
end Theory.Droplet.MomentFit
end

/- math/DropletFourBounds.lean -/
section
/-!
# A test that allows a specified relative error on every power

The same data constrain two independent ratios. Use the worst
possible distortion in opposite directions for the two ratios.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false

open MeasureTheory UnsolvedTargets.DropletProbe


variable {δ s x y a b c d : ℝ} {N : ℕ}

theorem ratio_lower (p : 0 < a) (_q : 0 < b) (t : 0 < d)
    (_h : 0 ≤ δ) (k : δ < 1) (u : within δ c a) (v : within δ d b) :
    (1-δ)/(1+δ) * (a/b) ≤ c/d := by
  rw [div_mul_div_comm]
  exact div_le_div₀ ((mul_pos (sub_pos.mpr k) p).le.trans u.1) u.1 t v.2

theorem ratio_upper (p : 0 < a) (q : 0 < b) (h : 0 ≤ δ) (k : δ < 1)
    (u : within δ c a) (v : within δ d b) :
    c/d ≤ (a/b) / ((1-δ)/(1+δ)) := by
  rw [show (a/b) / ((1-δ)/(1+δ)) = (1+δ)*a/((1-δ)*b) by
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring]
  exact div_le_div₀ (by positivity) u.2 (mul_pos (sub_pos.mpr k) q) v.1

theorem infeasible (p : 0 < a) (q : 0 < y) (u : a ≤ x) (v : y ≤ b)
    (t : 0 < 4*a-3*b) (k : b^2 < a*(4*a-3*b)^2) : ¬feasibleRatios x y := by
  apply not_le.mpr
  apply lt_of_le_of_lt (pow_le_pow_left₀ q.le v 2)
  apply k.trans_le
  exact mul_le_mul u (pow_le_pow_left₀ t.le (by linarith only [u,v]) _)
    (sq_nonneg _) (p.le.trans u)

theorem fails_at (hn : 6 ≤ N) (h : 0 ≤ δ) (k : δ < 1)
    (z : s = (1-δ)/(1+δ)) (t : 0 < 4*s^2*outer N-3*innerRatio N)
    (r : innerRatio N ^ 2 < s*outer N*(4*s^2*outer N-3*innerRatio N)^2) :
    ¬compatible N four δ := by
  rintro ⟨μ,g,l,w,e⟩
  have ps : 0 < s := z.symm ▸ div_pos (sub_pos.mpr k) (by positivity)
  have pe (i j) : 0 < estimated μ g N i j := mul_pos (w _) (div_pos (l.pos _) (l.pos _))
  have t62 : 0 < target N 6 2 := target_pos (by decide) (by decide) hn (by decide)
  have t63 : 0 < target N 6 3 := target_pos (by decide) (by decide) hn (by decide)
  have t22 : 0 < target N 2 2 := target_pos (by decide) (by decide) (by omega) (by decide)
  have t33 : 0 < target N 3 3 := target_pos (by decide) (by decide) (by omega) (by decide)
  have u := ratio_lower t62 t22 (pe 2 2) h k (e (6,2) (by decide)) (e (2,2) (by decide))
  have v := ratio_upper t63 t33 h k (e (6,3) (by decide)) (e (3,3) (by decide))
  rw [outer_eq hn,← z] at u
  rw [inner_eq hn,← z] at v
  apply infeasible (mul_pos ps (outer_pos hn)) (div_pos (pe _ _) (pe _ _)) u v _ _ (l.ratios w hn)
  · field_simp
    linarith only [t]
  field_simp
  linarith only [r]

end
end Theory.Droplet.MomentFit
end

/- math/PhotonStatisticsWitness.lean -/
section
/-!
# Passing all adjacent tests and failing four ratios with a quarter relative error
-/
namespace Theory.PhotonStatistics
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Filter Topology
open scoped Classical
open UnsolvedTargets.DropletProbe (moment)
open Droplet.MomentFit (Law)

open Droplet.MomentFit
variable {P : ℕ → ℝ} {X Y U V : ℝ}

theorem forced_cubic (y : 0 < Y) (v : 0 < V) (k : possible 4 1 3 X Y U V) :
    feasibleRatios (X/Y) (U/V) := by
  obtain ⟨P,d,z,_,h⟩ := k
  obtain ⟨μ,l,e⟩ := lift d z
  have g : SymmetricMoments.readings μ 4 1 3 X Y U V := by
    unfold SymmetricMoments.readings
    simp_rw [e]
    exact h
  obtain ⟨u,r⟩ := (SymmetricMoments.remove_gains l y v).mp g
  have a := l.pos 1
  have b := l.pos 7
  have c := l.cubic_square 1 1
  rw [u,r,feasibleRatios]
  change (moment μ 3*moment μ 5/(moment μ 1*moment μ 7)) *
    (4*(moment μ 3*moment μ 5/(moment μ 1*moment μ 7))-
      3*(moment μ 4^2/(moment μ 1*moment μ 7)))^2 ≤ (moment μ 4^2/(moment μ 1*moment μ 7))^2
  norm_num at c
  field_simp
  linarith only [c]

theorem quarter_error (a : within (1/4) X (57/3641)) (b : within (1/4) Y (3641/57))
    (c : within (1/4) U (65/32769)) (d : within (1/4) V (32769/65)) :
    ¬possible 4 1 3 X Y U V := by
  have f : 0 < Y := lt_of_lt_of_le (by norm_num) b.1
  have g : 0 < U := lt_of_lt_of_le (by norm_num) c.1
  have h : 0 < V := lt_of_lt_of_le (by norm_num) d.1
  have u := ratio_lower (by norm_num) (by norm_num) f (by norm_num) (by norm_num) a b
  have v := ratio_upper (by norm_num) (by norm_num) (by norm_num) (by norm_num) c d
  exact fun k => infeasible (by norm_num) (div_pos g h) u v (by norm_num) (by norm_num)
    (forced_cubic f h k)

theorem beyond_adjacent :
    ∃ P, HasSum P 1 ∧ (∀ j, 0 < P j) ∧ strict P ∧
      (∀ m p r q, 0 < p → 0 < r → 0 < q →
        firstThree m p r q (data P (m+q)/data P m) (data P (m+p+q)/data P (m+p))
          (data P (m+p+r+q)/data P (m+p+r))) ∧
      reports P 4 1 3 (57/3641) (3641/57) (65/32769) (32769/65) ∧
      ∀ X Y U V, within (1/4) X (data P 3/data P 1) → within (1/4) Y (data P 7/data P 5) →
        within (1/4) U (data P 4/data P 1) → within (1/4) V (data P 7/data P 4) →
        ¬possible 4 1 3 X Y U V := by
  obtain ⟨P,Z,s,p,z,e⟩ := normalize 4 (show (1:ℝ) < 8 by norm_num)
    (show (0:ℝ) < 64 by norm_num)
  have h := strict_of (by norm_num) (by norm_num) z e
  have u (j k) : data P j/data P k = folded 4 8 64 j/folded 4 8 64 k := by
    rw [e,e,div_div_div_cancel_right₀ z.ne']
  refine ⟨P,s,p,h,fun m _ _ _ a b c => any_three p h a b c m,
    ⟨1,1,zero_lt_one,zero_lt_one,?_,?_,?_,?_⟩,?_⟩
  · norm_num [u,folded]
  · norm_num [u,folded]
  · norm_num [u,folded]
  · norm_num [u,folded]
  intro X Y U V
  rw [u,u,u,u]
  norm_num [folded]
  exact quarter_error

end
end Theory.PhotonStatistics
end

/- Result checks -/

#print axioms Theory.PhotonStatistics.criterion
#print axioms Theory.PhotonStatistics.optimal
#print axioms Theory.PhotonStatistics.strict_example
#print axioms Theory.PhotonStatistics.any_three
#print axioms Theory.PhotonStatistics.beyond_adjacent
