import Mathlib

/-!
# Sharp constants for finite moment approximation and a two-variable obstruction

Source tree ff4ef50e1115a7b92672706acbc627af6b49e962.
The original modules follow in dependency order with their imports collected above.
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

/- math/MomentSharpSpread.lean -/
section
/-!
# The spread inequality for moments of finitely many atoms

Take nonnegative weights `cₖ` at positive points `xₖ` (finitely many) and write
`L(t) = ∑ₖ cₖ xₖ^t` for real orders `t` (`power c x t`). For `0 < a < b` and `L(0) > 0` put

  `A = √(L(-a) L(a)) / L(0)`,   `B = √(L(-b) L(b)) / L(0)`.

`spreads` proves `1 ≤ A`, `1 ≤ B` and

  `A ≤ C(B)`,   `C(z) = curve (a/b) z = cosh ((a/b) arcosh z)`.

This is the lower envelope `B ≥ cosh ((b/a) arcosh A)` of `SymmetricMoments.envelope`, applied to
the counting measure on the atoms with weight `c` and variable `log x`, and inverted. The
inequality is sharp: two atoms `e^{±τ}` of equal weight give `A = cosh (a τ)` and
`B = cosh (b τ)`, hence `A = C(B)` (this computation is not formalized here; the repository's
`SymmetricMoments.two_point` attains every admissible pair of spreads by a two-point law). The
naive symmetrization `A² = E cosh (a (U - U'))` would only give the weaker `A² ≤ C(B²)`.

For `0 ≤ γ ≤ 1` the curve `C = curve γ` is increasing on `[1, ∞)` (`curve_mono`) and `C(z)/z`
is decreasing there (`curve_ratio`, from the elementary `cosh_ratio`). `curve_upper` gives
`C(z) ≤ ((2z)^γ + 1)/2`. Two consequences are used for the optimal constants:

* `fit_bound`: if `α ≤ √(L(-a) L(a))`, `√(L(-b) L(b)) ≤ β` and `L(0) ≤ Φ ≤ β`, then
  `α ≤ Φ · C(β/Φ)`;
* `ratio_bound`: if `σ A ≤ A'` and `σ A B' ≤ A' B` for the spreads `A', B'` of `L`, with
  `B ≥ 1`, then `σ A ≤ C(B)`.

`gain_cross` is the elementary step that removes a gain shared by two ratio readings.

Nothing here concerns infinitely many atoms; the module only treats finite sums.
-/
namespace Theory.MomentSharp
noncomputable section
set_option autoImplicit false

open Real MeasureTheory Finset

/-- Moments of finitely many atoms: weights `c k` at the points `x k`, at the real order `t`. -/
def power {κ : Type*} [Fintype κ] (c x : κ → ℝ) (t : ℝ) : ℝ := ∑ k, c k * x k ^ t

/-- The comparison curve `C(z) = cosh (γ arcosh z)`. -/
def curve (γ z : ℝ) : ℝ := cosh (γ * arcosh z)

/-- `cosh (γ z) / cosh z` decreases in `z ≥ 0` when `0 ≤ γ ≤ 1`, in product form. -/
theorem cosh_ratio {γ y z : ℝ} (g0 : 0 ≤ γ) (g1 : γ ≤ 1) (y0 : 0 ≤ y) (yz : y ≤ z) :
    cosh (γ * z) * cosh y ≤ cosh (γ * y) * cosh z := by
  have e1 : cosh (γ * z) * cosh y = (cosh (γ * z + y) + cosh (γ * z - y)) / 2 := by
    rw [cosh_add, cosh_sub]
    ring
  have e2 : cosh (γ * y) * cosh z = (cosh (z + γ * y) + cosh (z - γ * y)) / 2 := by
    rw [cosh_add, cosh_sub]
    ring
  have a1 := mul_nonneg (sub_nonneg.mpr g1) (sub_nonneg.mpr yz)
  have a2 := mul_nonneg g0 (sub_nonneg.mpr yz)
  have a3 := mul_nonneg (sub_nonneg.mpr g1) (add_nonneg y0 (y0.trans yz))
  have a4 := mul_nonneg g0 y0
  have h1 : cosh (γ * z + y) ≤ cosh (z + γ * y) := by
    rw [cosh_le_cosh, abs_of_nonneg (show (0:ℝ) ≤ γ * z + y by nlinarith),
      abs_of_nonneg (show (0:ℝ) ≤ z + γ * y by nlinarith)]
    nlinarith
  have h2 : cosh (γ * z - y) ≤ cosh (z - γ * y) := by
    rw [cosh_le_cosh, abs_of_nonneg (show (0:ℝ) ≤ z - γ * y by nlinarith), abs_le]
    constructor <;> nlinarith
  rw [e1, e2]
  linarith

theorem curve_mono {γ z w : ℝ} (g0 : 0 ≤ γ) (z1 : 1 ≤ z) (zw : z ≤ w) :
    curve γ z ≤ curve γ w := by
  have a := arcosh_nonneg z1
  have b : arcosh z ≤ arcosh w := (arcosh_le_arcosh (by linarith) (by linarith)).mpr zw
  unfold curve
  rw [cosh_le_cosh, abs_of_nonneg (mul_nonneg g0 a), abs_of_nonneg (mul_nonneg g0 (a.trans b))]
  exact mul_le_mul_of_nonneg_left b g0

/-- `C(z)/z` is decreasing on `[1, ∞)`, in product form. -/
theorem curve_ratio {γ z w : ℝ} (g0 : 0 ≤ γ) (g1 : γ ≤ 1) (z1 : 1 ≤ z) (zw : z ≤ w) :
    z * curve γ w ≤ w * curve γ z := by
  have h := cosh_ratio g0 g1 (arcosh_nonneg z1)
    ((arcosh_le_arcosh (by linarith) (by linarith)).mpr zw)
  rw [cosh_arcosh z1, cosh_arcosh (z1.trans zw)] at h
  unfold curve
  linarith

theorem curve_upper {γ z : ℝ} (g0 : 0 ≤ γ) (z1 : 1 ≤ z) :
    curve γ z ≤ (exp (γ * log (2 * z)) + 1) / 2 := by
  have a := arcosh_nonneg z1
  have b : arcosh z ≤ log (2 * z) := by
    rw [le_log_iff_exp_le (show (0:ℝ) < 2 * z by linarith), exp_arcosh z1]
    have : √(z ^ 2 - 1) ≤ z := (sqrt_le_left (by linarith)).mpr (by linarith)
    linarith
  have c : exp (-(γ * arcosh z)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg g0 a))
  have d : exp (γ * arcosh z) ≤ exp (γ * log (2 * z)) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left b g0)
  unfold curve
  rw [cosh_eq]
  linarith

variable {κ : Type*} [Fintype κ] {c x : κ → ℝ}

theorem power_zero (c x : κ → ℝ) : power c x 0 = ∑ k, c k := by
  simp [power]

theorem power_nonneg (hc : ∀ k, 0 ≤ c k) (hx : ∀ k, 0 < x k) (t : ℝ) : 0 ≤ power c x t :=
  sum_nonneg fun k _ => mul_nonneg (hc k) (rpow_pos_of_pos (hx k) t).le

theorem power_pos (hc : ∀ k, 0 ≤ c k) (hx : ∀ k, 0 < x k) (h : 0 < power c x 0) (t : ℝ) :
    0 < power c x t := by
  rw [power_zero] at h
  obtain ⟨k, -, hk⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => (0:ℝ)) (g := c)
    (by simpa using h)
  unfold power
  exact lt_of_lt_of_le (mul_pos hk (rpow_pos_of_pos (hx k) t))
    (single_le_sum (f := fun j => c j * x j ^ t)
      (fun j _ => mul_nonneg (hc j) (rpow_pos_of_pos (hx j) t).le) (mem_univ k))

/-- **The spread inequality.** For moments of finitely many atoms, the normalized geometric
means `A` (at distance `a`) and `B` (at distance `b > a`) satisfy `1 ≤ A`, `1 ≤ B` and
`A ≤ cosh ((a/b) arcosh B)`. -/
theorem spreads {a b : ℝ} (hc : ∀ k, 0 ≤ c k) (hx : ∀ k, 0 < x k) (h0 : 0 < power c x 0)
    (p : 0 < a) (q : a < b) :
    1 ≤ √(power c x (-a) * power c x a) / power c x 0 ∧
    1 ≤ √(power c x (-b) * power c x b) / power c x 0 ∧
    √(power c x (-a) * power c x a) / power c x 0 ≤
      curve (a / b) (√(power c x (-b) * power c x b) / power c x 0) := by
  let _ : MeasurableSpace κ := ⊤
  have _ : MeasurableSingletonClass κ := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have S (t : ℝ) : SymmetricMoments.Sample (Measure.count : Measure κ) c (fun k => log (x k)) t
      (power c x (-t)) (power c x t) := by
    refine ⟨Integrable.of_finite, Integrable.of_finite, ?_, ?_⟩
    · rw [integral_count, power]
      refine sum_congr rfl fun k _ => ?_
      show c k * exp (-(t * log (x k))) = c k * x k ^ (-t)
      rw [rpow_def_of_pos (hx k)]
      congr 2
      ring
    · rw [integral_count, power]
      refine sum_congr rfl fun k _ => ?_
      show c k * exp (t * log (x k)) = c k * x k ^ t
      rw [rpow_def_of_pos (hx k)]
      congr 2
      ring
  have i : Integrable c (Measure.count : Measure κ) := Integrable.of_finite
  have n : 0 ≤ᵐ[(Measure.count : Measure κ)] c := Filter.Eventually.of_forall hc
  have e : (∫ k, c k ∂(Measure.count : Measure κ)) = power c x 0 := by
    rw [integral_count, power_zero]
  have pa := power_pos hc hx h0 a
  have pa' := power_pos hc hx h0 (-a)
  have pb := power_pos hc hx h0 b
  have pb' := power_pos hc hx h0 (-b)
  have m1 := (S a).minimum_one p pa' pa i n
  have m2 := (S b).minimum_one (p.trans q) pb' pb i n
  rw [e] at m1 m2
  have E := SymmetricMoments.envelope (S a) (S b) p q pa' pa pb' pb i n h0 e
  unfold SymmetricMoments.boundary at E
  have hA : 1 ≤ √(power c x (-a) * power c x a) / power c x 0 := (one_le_div h0).mpr m1
  have hB : 1 ≤ √(power c x (-b) * power c x b) / power c x 0 := (one_le_div h0).mpr m2
  refine ⟨hA, hB, ?_⟩
  generalize √(power c x (-a) * power c x a) / power c x 0 = A at hA E ⊢
  generalize √(power c x (-b) * power c x b) / power c x 0 = B at hB E ⊢
  have hθ : 0 ≤ b * (arcosh A / a) :=
    mul_nonneg (p.trans q).le (div_nonneg (arcosh_nonneg hA) p.le)
  have k : b * (arcosh A / a) ≤ arcosh B := by
    have := (arcosh_le_arcosh (cosh_pos _) (show (0:ℝ) < B by linarith)).mpr E
    rwa [arcosh_cosh hθ] at this
  have k2 : arcosh A ≤ a / b * arcosh B := by
    have e2 : a / b * (b * (arcosh A / a)) = arcosh A * (a / a) * (b / b) := by ring
    rw [div_self p.ne', div_self (p.trans q).ne', mul_one, mul_one] at e2
    rw [← e2]
    exact mul_le_mul_of_nonneg_left k (div_nonneg p.le (p.trans q).le)
  unfold curve
  calc A = cosh (arcosh A) := (cosh_arcosh hA).symm
    _ ≤ cosh (a / b * arcosh B) := by
      rw [cosh_le_cosh, abs_of_nonneg (arcosh_nonneg hA),
        abs_of_nonneg (mul_nonneg (div_nonneg p.le (p.trans q).le) (arcosh_nonneg hB))]
      exact k2

/-- A table fitted within a factor: lower bound `α` on the inner geometric mean, upper bound `β`
on the outer one, and `L(0) ≤ Φ ≤ β`, force `α ≤ Φ · C(β/Φ)`. -/
theorem fit_bound {a b α β Φ : ℝ} (hc : ∀ k, 0 ≤ c k) (hx : ∀ k, 0 < x k)
    (p : 0 < a) (q : a < b) (h0 : 0 < power c x 0) (hΦ : power c x 0 ≤ Φ) (hβ : Φ ≤ β)
    (lo : α ≤ √(power c x (-a) * power c x a)) (hi : √(power c x (-b) * power c x b) ≤ β) :
    α ≤ Φ * curve (a / b) (β / Φ) := by
  obtain ⟨-, hB, h⟩ := spreads hc hx h0 p q
  generalize power c x 0 = m at h0 hΦ hB h
  generalize √(power c x (-a) * power c x a) = SA at lo h
  generalize √(power c x (-b) * power c x b) = SB at hi hB h
  have g0 : 0 ≤ a / b := div_nonneg p.le (p.trans q).le
  have g1 : a / b ≤ 1 := (div_le_one (p.trans q)).mpr q.le
  have Φ0 : 0 < Φ := h0.trans_le hΦ
  have β0 : 0 < β := Φ0.trans_le hβ
  have r1 : SB / m ≤ β / m := div_le_div_of_nonneg_right hi h0.le
  have r2 : 1 ≤ β / Φ := (one_le_div Φ0).mpr hβ
  have r3 : β / Φ ≤ β / m := div_le_div_of_nonneg_left β0.le h0 hΦ
  have r4 := curve_ratio g0 g1 r2 r3
  have r5 : m * curve (a / b) (β / m) ≤ Φ * curve (a / b) (β / Φ) := by
    have e1 : m * Φ / β * (β / Φ * curve (a / b) (β / m)) =
        m * curve (a / b) (β / m) * (Φ / Φ) * (β / β) := by ring
    have e2 : m * Φ / β * (β / m * curve (a / b) (β / Φ)) =
        Φ * curve (a / b) (β / Φ) * (m / m) * (β / β) := by ring
    rw [div_self Φ0.ne', div_self β0.ne', mul_one, mul_one] at e1
    rw [div_self h0.ne', div_self β0.ne', mul_one, mul_one] at e2
    rw [← e1, ← e2]
    exact mul_le_mul_of_nonneg_left r4 (div_nonneg (mul_nonneg h0.le Φ0.le) β0.le)
  calc α ≤ SA := lo
    _ = m * (SA / m) := (mul_div_cancel₀ SA h0.ne').symm
    _ ≤ m * curve (a / b) (SB / m) := mul_le_mul_of_nonneg_left h h0.le
    _ ≤ m * curve (a / b) (β / m) := mul_le_mul_of_nonneg_left (curve_mono g0 hB r1) h0.le
    _ ≤ Φ * curve (a / b) (β / Φ) := r5

/-- Spreads constrained by ratio readings: if the moment spreads `A' = SA/L(0)` and
`B' = SB/L(0)` satisfy `σ A ≤ A'` and `σ A B' ≤ A' B` (in cleared form below), with `B ≥ 1`,
then `σ A ≤ C(B)`. -/
theorem ratio_bound {a b σ A B : ℝ} (hc : ∀ k, 0 ≤ c k) (hx : ∀ k, 0 < x k)
    (p : 0 < a) (q : a < b) (h0 : 0 < power c x 0) (hB : 1 ≤ B)
    (u : σ * A * power c x 0 ≤ √(power c x (-a) * power c x a))
    (v : σ * A * √(power c x (-b) * power c x b) ≤ √(power c x (-a) * power c x a) * B) :
    σ * A ≤ curve (a / b) B := by
  obtain ⟨-, hB', h⟩ := spreads hc hx h0 p q
  generalize power c x 0 = m at h0 hB' h u
  generalize √(power c x (-a) * power c x a) = SA at u v h
  generalize √(power c x (-b) * power c x b) = SB at v hB' h
  have g0 : 0 ≤ a / b := div_nonneg p.le (p.trans q).le
  have g1 : a / b ≤ 1 := (div_le_one (p.trans q)).mpr q.le
  have u' : σ * A ≤ SA / m := (le_div_iff₀ h0).mpr u
  have v' : σ * A * (SB / m) ≤ SA / m * B := by
    have e1 : σ * A * (SB / m) = σ * A * SB / m := by ring
    have e2 : SA / m * B = SA * B / m := by ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right v h0.le
  rcases le_total (SB / m) B with w | w
  · exact u'.trans (h.trans (curve_mono g0 hB' w))
  · have r := curve_ratio g0 g1 hB w
    have pos : 0 < SB / m := lt_of_lt_of_le one_pos hB'
    have t : σ * A * (SB / m) ≤ curve (a / b) B * (SB / m) :=
      calc σ * A * (SB / m) ≤ SA / m * B := v'
        _ ≤ curve (a / b) (SB / m) * B := mul_le_mul_of_nonneg_right h (by linarith)
        _ = B * curve (a / b) (SB / m) := mul_comm _ _
        _ ≤ SB / m * curve (a / b) B := r
        _ = curve (a / b) B * (SB / m) := mul_comm _ _
    exact le_of_mul_le_mul_right t pos

/-- Eliminating a shared gain: `(1-δ) P ≤ g X` and `g Y ≤ (1+δ) Q` with `X, Y ≥ 0` give
`(1-δ) P Y ≤ (1+δ) Q X`. -/
theorem gain_cross {δ P Q X Y g : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (lo : (1 - δ) * P ≤ g * X)
    (hi : g * Y ≤ (1 + δ) * Q) : (1 - δ) * P * Y ≤ (1 + δ) * Q * X :=
  calc (1 - δ) * P * Y ≤ g * X * Y := mul_le_mul_of_nonneg_right lo hY
    _ = g * Y * X := by ring
    _ ≤ (1 + δ) * Q * X := mul_le_mul_of_nonneg_right hi hX

end
end Theory.MomentSharp
end

/- math/MomentCombinations.lean -/
section
/-!
# Separating nonnegative linear combinations from the open box
-/
namespace Theory.MomentApproximation
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

def combinations (K : ι → ι → ℝ) : Set (ι → ℝ) :=
  {v | ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ j, v j = ∑ i, w i * K i j}

theorem closed_under_mixtures (K : ι → ι → ℝ) : Convex ℝ (combinations K) := by
  rintro f ⟨u,p,r⟩ g ⟨v,q,s⟩ a b ha hb _
  refine ⟨fun i => a*u i+b*v i,fun i => add_nonneg (mul_nonneg ha (p i))
    (mul_nonneg hb (q i)),fun j => ?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,r j,s j,mul_sum,add_mul,
    sum_add_distrib,mul_assoc]

theorem row (K : ι → ι → ℝ) (i : ι) {t : ℝ} (p : 0 ≤ t) : t • K i ∈ combinations K := by
  refine ⟨fun k => if i = k then t else 0,fun k => by dsimp only; split <;> positivity,fun j => ?_⟩
  simp [ite_mul]

theorem coeffs (f : StrongDual ℝ (ι → ℝ)) (v : ι → ℝ) :
    f v = ∑ i, f (Pi.single i 1) * v i := by
  have e : (∑ i, v i • (Pi.single i 1 : ι → ℝ)) = v := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    f v = f (∑ i, v i • (Pi.single i 1 : ι → ℝ)) := congrArg f e.symm
    _ = _ := by simp [mul_comm]

def box (ι : Type*) : Set (ι → ℝ) := Set.univ.pi (fun _ => Set.Ioo (1:ℝ) 2)

theorem separate_box [Nonempty ι] (K : ι → ι → ℝ) (d : Disjoint (box ι) (combinations K)) :
    ∃ y : ι → ℝ, 0 < ∑ j, y j ∧ (∀ i, ∑ j, y j*K i j ≤ 0) ∧
      ∀ z : ι → ℝ, (∀ j, 1 ≤ z j ∧ z j ≤ 2) → 0 ≤ ∑ j, y j*z j := by
  have m : Convex ℝ (box ι) := convex_pi fun _ _ => convex_Ioo _ _
  have h : IsOpen (box ι) := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  obtain ⟨f,c,u,v⟩ := geometric_hahn_banach_open m h (closed_under_mixtures K) d
  have a : c ≤ 0 := by
    have e := v 0 ⟨fun _ => 0, fun _ => le_rfl,fun _ => by simp⟩
    rwa [map_zero] at e
  have r (i : ι) : 0 ≤ f (K i) := by
    by_contra! o
    have k : 0 ≤ (c-1)/f (K i) :=
      div_nonneg_of_nonpos (by linarith only [a]) o.le
    have e := v _ (row K i k)
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ o.ne] at e
    linarith only [e]
  let y := fun i => (-f) (Pi.single i 1)
  refine ⟨y,?_,fun i => ?_,fun z e => ?_⟩
  · have b : (fun _ : ι => (3:ℝ)/2) ∈ box ι := fun _ _ => by norm_num
    have g : 0 < (-f) (fun _ : ι => (3:ℝ)/2) := neg_pos.mpr ((u _ b).trans_le a)
    rw [coeffs,← sum_mul] at g
    exact pos_of_mul_pos_left g (by norm_num)
  · unfold y
    rw [← coeffs]
    exact neg_nonpos.mpr (r i)
  unfold y
  rw [← coeffs]
  have t : z ∈ closure (box ι) := by
    rw [box,closure_pi_set]
    intro j _
    rw [closure_Ioo (by norm_num : (1:ℝ) ≠ 2)]
    exact e j
  exact closure_minimal (t:= {z | 0 ≤ (-f) z}) (fun w hw =>
    (neg_nonneg.mpr ((u w hw).le.trans a)))
    (isClosed_le continuous_const (-f).continuous) t

end
end Theory.MomentApproximation
end

/- math/MomentCover.lean -/
section
/-!
# A finite family of intervals covering the line admits a subcover of multiplicity at most two
-/
namespace Theory.MomentApproximation
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

def Covers (A : ι → Finset ι) (S : Finset ι) := ∀ j, ∃ i ∈ S, j ∈ A i

def exclusive (A : ι → Finset ι) (S : Finset ι) (i j : ι) :=
  j ∈ A i ∧ ∀ k ∈ S, j ∈ A k → k = i

def Intervals (A : ι → Finset ι) :=
  ∀ i, ∀ {j k l}, j ≤ k → k ≤ l → j ∈ A i → l ∈ A i → k ∈ A i

variable {A : ι → Finset ι} {S : Finset ι}

theorem prune (h : ∀ i, i ∈ A i) :
    ∃ S, Covers A S ∧ ∀ i ∈ S, ∃ j, exclusive A S i j := by
  let T := univ.filter (Covers A)
  have b : T.Nonempty := ⟨univ,mem_filter.mpr
    ⟨mem_univ _,fun i => ⟨i,mem_univ _,h i⟩⟩⟩
  obtain ⟨S,t,f⟩ := exists_min_image T card b
  have c := (mem_filter.mp t).2
  refine ⟨S,c,fun i hi => ?_⟩
  have n : ¬ Covers A (S.erase i) :=
    fun u => (card_erase_lt_of_mem hi).not_ge (f _ (mem_filter.mpr ⟨mem_univ _,u⟩))
  unfold Covers at n
  push Not at n
  obtain ⟨j,m⟩ := n
  have k (l : ι) (p : l ∈ S) (q : j ∈ A l) : l = i :=
    eq_of_mem_of_notMem_erase p fun e => m l e q
  obtain ⟨l,p,q⟩ := c j
  exact ⟨j,(k l p q) ▸ q,k⟩

omit [Fintype ι] in
theorem no_middle (h : Intervals A) {a b c x y z j : ι}
    (u : a ∈ S) (w : c ∈ S) (d : a ≠ b) (e : c ≠ b)
    (p : exclusive A S a x) (q : exclusive A S b y) (r : exclusive A S c z)
    (s : j ∈ A a) (t : j ∈ A c) (g : x ≤ y) (k : y ≤ z) : False := by
  rcases le_total j y with l|l
  · exact e (q.2 c w (h c l k t r.1))
  exact d (q.2 a u (h a g l p.1 s))

omit [Fintype ι] in
theorem overlap_le_two (h : Intervals A) (p : ∀ i ∈ S, ∃ j, exclusive A S i j) (j : ι) :
    (S.filter fun i => j ∈ A i).card ≤ 2 := by
  by_contra! n
  obtain ⟨a,u,b,v,c,w,d,e,f⟩ := two_lt_card.mp n
  obtain ⟨ha,ma⟩ := mem_filter.mp u
  obtain ⟨hb,mb⟩ := mem_filter.mp v
  obtain ⟨hc,mc⟩ := mem_filter.mp w
  obtain ⟨x,X⟩ := p a ha
  obtain ⟨y,Y⟩ := p b hb
  obtain ⟨z,Z⟩ := p c hc
  rcases le_total x y with i|i
  · rcases le_total y z with l|l
    · exact no_middle h ha hc d f.symm X Y Z ma mc i l
    rcases le_total x z with o|o
    · exact no_middle h ha hb e f X Z Y ma mb o l
    exact no_middle h hc hb e.symm d.symm Z X Y mc mb o i
  rcases le_total x z with l|l
  · exact no_middle h hb hc d.symm e.symm Y X Z mb mc i l
  rcases le_total y z with o|o
  · exact no_middle h hb ha f e Y Z X mb ma o l
  exact no_middle h hc ha f.symm d Z Y X mc ma o i

theorem cover (h : Intervals A) (u : ∀ i, i ∈ A i) :
    ∃ S : Finset ι, ∀ j, 1 ≤ (S.filter fun i => j ∈ A i).card ∧
      (S.filter fun i => j ∈ A i).card ≤ 2 := by
  obtain ⟨S,c,p⟩ := prune u
  refine ⟨S,fun j => ⟨?_,overlap_le_two h p j⟩⟩
  obtain ⟨i,d,f⟩ := c j
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨d,f⟩⟩

end
end Theory.MomentApproximation
end

/- math/MomentLayers.lean -/
section
/-!
# A strictly positive column with nonpositive weighted sum has a negative upper level set
-/
namespace Theory.MomentApproximation
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

def above (f : ι → ℝ) (t : ℝ) := univ.filter (fun j => t ≤ f j)

variable {f y : ι → ℝ}

omit [Fintype ι] in
theorem layer_aux (S : Finset ι) (p : ∀ i ∈ S, 0 ≤ f i)
    (h : ∀ i ∈ S, 0 ≤ ∑ j ∈ S.filter (fun j => f i ≤ f j), y j) :
    0 ≤ ∑ j ∈ S, y j * f j := by
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|w
    · simp
    obtain ⟨k,m,u⟩ := exists_min_image S f w
    let R := S.filter (fun j => f k < f j)
    let g := fun j => f j - f k
    have r : R ⊂ S := ssubset_iff_of_subset (filter_subset _ _)
      |>.mpr ⟨k,m,fun hh => (lt_irrefl _ (mem_filter.mp hh).2)⟩
    have e : 0 ≤ ∑ j ∈ R, y j * g j := by
      apply ih R r (fun j hj => sub_nonneg.mpr (mem_filter.mp hj).2.le)
      intro i l
      have z : R.filter (fun j => g i ≤ g j) = S.filter (fun j => f i ≤ f j) := by
        ext j
        simp only [R,g,mem_filter,sub_le_sub_iff_right]
        exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,(mem_filter.mp l).2.trans_le a.2⟩,a.2⟩⟩
      rw [z]
      exact h i (mem_filter.mp l).1
    have a : 0 ≤ ∑ j ∈ S, y j := by
      simpa only [filter_true_of_mem u] using h k m
    have b : (∑ j ∈ R, y j*g j) = ∑ j ∈ S, y j*g j := by
      refine sum_subset r.1 fun j l o => ?_
      have t : f j = f k := le_antisymm
        (not_lt.mp fun k => o (mem_filter.mpr ⟨l,k⟩)) (u _ l)
      simp [g,t]
    rw [b] at e
    simp only [g,mul_sub,sum_sub_distrib,← sum_mul] at e
    exact (mul_nonneg a (p k m)).trans (sub_nonneg.mp e)

theorem negative_level [Nonempty ι] (p : ∀ i, 0 < f i)
    (q : 0 < ∑ j, y j) (k : ∑ j, y j*f j ≤ 0) :
    ∃ i, (∑ j ∈ above f (f i), y j) < 0 := by
  by_contra! h
  obtain ⟨a,_,u⟩ := exists_min_image univ f univ_nonempty
  have r : 0 ≤ ∑ j, y j*(f j-f a) := by
    apply layer_aux univ (f:=fun j => f j-f a) (fun j m => sub_nonneg.mpr (u j m))
    intro i _
    simp only [sub_le_sub_iff_right]
    exact h i
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at r
  exact k.not_gt ((mul_pos q (p a)).trans_le (sub_nonneg.mp r))

end
end Theory.MomentApproximation
end

/- math/MomentDual.lean -/
section
/-!
# A signed functional on a family of positive unimodal functions

Each row gives a negative interval. Count a minimal cover to
produce a vector in the closed box with negative pairing.
-/
namespace Theory.MomentApproximation
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

structure Peaks (K : ι → ι → ℝ) : Prop where
  positive : ∀ i j, 0 < K i j
  peak : ∀ i j, K i j ≤ K i i
  between : ∀ i, ∀ {j k l t}, j ≤ k → k ≤ l → t ≤ K i j → t ≤ K i l → t ≤ K i k

theorem count_sum (A : ι → Finset ι) (S : Finset ι) (y : ι → ℝ) :
    (∑ i ∈ S, ∑ j ∈ A i, y j) =
      ∑ j, y j * ((S.filter fun i => j ∈ A i).card:ℝ) := by
  have e (i : ι) : (∑ j ∈ A i, y j) = ∑ j, if j ∈ A i then y j else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

theorem dual_box [Nonempty ι] {K : ι → ι → ℝ} (p : Peaks K) (y : ι → ℝ)
    (m : 0 < ∑ j, y j) (k : ∀ i, ∑ j, y j*K i j ≤ 0) :
    ∃ z : ι → ℝ, (∀ i, 1 ≤ z i ∧ z i ≤ 2) ∧ ∑ j, y j*z j < 0 := by
  choose a r using fun i => negative_level (p.positive i) m (k i)
  let A := fun i => above (K i) (K i (a i))
  have h : Intervals A := by
    intro i j k l x z e f
    exact mem_filter.mpr ⟨mem_univ _,p.between i x z (mem_filter.mp e).2 (mem_filter.mp f).2⟩
  have c (i) : i ∈ A i := mem_filter.mpr ⟨mem_univ _,p.peak i _⟩
  obtain ⟨S,f⟩ := cover h c
  refine ⟨fun j => ((S.filter fun i => j ∈ A i).card:ℝ),fun j => ?_,?_⟩
  · dsimp only
    exact_mod_cast f j
  have b : S.Nonempty := by
    obtain ⟨j⟩ := ‹Nonempty ι›
    exact (card_pos.mp (f j).1).mono (filter_subset _ _)
  rw [← count_sum]
  exact sum_neg (fun i _ => r i) b

end
end Theory.MomentApproximation
end

/- math/MomentSlopes.lean -/
section
/-!
# Supporting slopes give a strictly positive unimodal family
-/
namespace Theory.MomentApproximation
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

def OrderedSlopes (s u : ι → ℝ) :=
  ∀ i j k, i < j → j < k →
    (u j-u i)/(s j-s i) ≤ (u k-u j)/(s k-s j)

variable {s u : ι → ℝ}

theorem supporting (p : StrictMono s) (h : OrderedSlopes s u) (i : ι) :
    ∃ v : ℝ, ∀ j, u i + v*(s j-s i) ≤ u j := by
  let L := univ.filter (fun j => j < i)
  let R := univ.filter (fun j => i < j)
  have l : ∃ v : ℝ, (∀ j < i, (u i-u j)/(s i-s j) ≤ v) ∧
      (∀ j > i, v ≤ (u j-u i)/(s j-s i)) := by
    by_cases a : L.Nonempty
    · obtain ⟨k,t,w⟩ := exists_max_image L (fun j => (u i-u j)/(s i-s j)) a
      exact ⟨_,fun j hj => w j (mem_filter.mpr ⟨mem_univ _,hj⟩),
        fun j hj => h k i j (mem_filter.mp t).2 hj⟩
    have b (j) (hj : j < i) : False := a ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    by_cases c : R.Nonempty
    · obtain ⟨k,_,w⟩ := exists_min_image R (fun j => (u j-u i)/(s j-s i)) c
      exact ⟨_,fun j hj => (b j hj).elim,fun j hj => w j (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩
    exact ⟨0,fun j hj => (b j hj).elim,fun j hj => (c ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩).elim⟩
  obtain ⟨v,a,b⟩ := l
  refine ⟨v,fun j => ?_⟩
  rcases lt_trichotomy j i with t|rfl|t
  · linarith only [(div_le_iff₀ (sub_pos.mpr (p t))).mp (a j t)]
  · simp
  linarith only [(le_div_iff₀ (sub_pos.mpr (p t))).mp (b j t)]

omit [Fintype ι] in
theorem chords (p : StrictMono s) (h : OrderedSlopes s u) {i j k : ι}
    (a : i ≤ j) (b : j ≤ k) (v w : ℝ) (l : u i ≤ v*s i+w) (r : u k ≤ v*s k+w) :
    u j ≤ v*s j+w := by
  rcases a.eq_or_lt with rfl|x
  · exact l
  rcases b.eq_or_lt with rfl|y
  · exact r
  have d := (div_le_div_iff₀ (sub_pos.mpr (p x)) (sub_pos.mpr (p y))).mp (h i j k x y)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (p (x.trans y)))
  linarith only [d,mul_le_mul_of_nonneg_left l (sub_nonneg.mpr (p y).le),
    mul_le_mul_of_nonneg_left r (sub_nonneg.mpr (p x).le)]

def profile (s u v : ι → ℝ) (i j : ι) :=
  exp (u i + v i*(s j-s i) - u j)

theorem build_profile (p : StrictMono s) (h : OrderedSlopes s u) :
    ∃ v, Peaks (profile s u v) := by
  choose v m using supporting p h
  refine ⟨v,fun _ _ => exp_pos _,fun i j => ?_,?_⟩
  · rw [profile,profile,exp_le_exp]
    simpa only [sub_self,mul_zero,add_zero,sub_nonpos] using m i j
  intro i j k l t x z a b
  by_cases nt : 0 < t
  · rw [profile,← log_le_iff_le_exp nt] at a b ⊢
    have e := chords p h x z (v i) (u i-v i*s i-log t)
      (by linarith only [a]) (by linarith only [b])
    linarith only [e]
  exact (le_of_not_gt nt).trans (exp_pos _).le

end
end Theory.MomentApproximation
end

/- math/MomentApproximation.lean -/
section
/-!
# Every finite positive log-convex table is within a factor strictly below two of moments

The number of atoms needed is at most the size of the table.
The orders can be arbitrary distinct real numbers.
-/
namespace Theory.MomentApproximation
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

theorem combine [Nonempty ι] {K : ι → ι → ℝ} (h : Peaks K) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧
    ∀ j, 1 < ∑ i, w i*K i j ∧ ∑ i, w i*K i j < 2 := by
  have n : ¬Disjoint (box ι) (combinations K) := by
    intro d
    obtain ⟨y,m,q,u⟩ := separate_box K d
    obtain ⟨z,p,w⟩ := dual_box h y m q
    exact w.not_ge (u z p)
  obtain ⟨v,A,w,p,e⟩ := Set.not_disjoint_iff.mp n
  exact ⟨w,p,fun j => by rw [← e]; exact A j (Set.mem_univ _)⟩

theorem exponential_factor (a b u w : ℝ) (p : 0 < b) :
    w*exp (a + u - log b)*b = w*exp a*exp u := by
  rw [exp_sub,exp_add,exp_log p]
  field_simp

theorem two [Nonempty ι] {s M : ι → ℝ} (p : StrictMono s)
    (u : ∀ i, 0 < M i) (h : OrderedSlopes s (fun i => log (M i))) :
    ∃ a x : ι → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 < x i) ∧
      ∀ j, M j < ∑ i, a i * (x i)^(s j) ∧ ∑ i, a i * (x i)^(s j) < 2*M j := by
  obtain ⟨v,e⟩ := build_profile p h
  obtain ⟨w,q,o⟩ := combine e
  let a := fun i => w i * exp (log (M i)-v i*s i)
  let x := fun i => exp (v i)
  refine ⟨a,x,fun i => mul_nonneg (q i) (exp_pos _).le,fun _ => exp_pos _,fun j => ?_⟩
  have f : (∑ i, w i * profile s (fun k => log (M k)) v i j) * M j =
      ∑ i, a i * (x i)^(s j) := by
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    unfold profile a x
    rw [← Real.exp_mul,show log (M i)+v i*(s j-s i) = log (M i)-v i*s i+v i*s j by ring,
      exponential_factor _ _ _ _ (u j)]
  rw [← f]
  exact ⟨lt_mul_of_one_lt_left (u j) (o j).1,mul_lt_mul_of_pos_right (o j).2 (u j)⟩

end
end Theory.MomentApproximation
end

/- math/MomentSharpTwo.lean -/
section
/-!
# The factor two in `MomentApproximation.two` is optimal

`MomentApproximation.two` fits every finite table of strictly increasing real orders `sⱼ` and
positive values `Mⱼ` with `OrderedSlopes s (log M)` (discrete log-convexity) by moments of at most
as many atoms as readings, with `Mⱼ < ∑ᵢ aᵢ xᵢ^(sⱼ) < 2 Mⱼ` for all `j`.

`two_optimal` shows the factor `2` cannot be lowered: for every `F < 2` there is a five-entry
table satisfying the same hypotheses, even strictly log-convex (`StrictSlopes`), such that no
nonnegative combination of finitely many powers (any number of atoms `aₖ ≥ 0` at points
`xₖ > 0`) satisfies `Mⱼ ≤ ∑ₖ aₖ xₖ^(sⱼ) ≤ F Mⱼ` for all `j`.

The table has orders `-1, -γ, 0, γ, 1` and values `exp (c |t| + ε t²)` (`table γ c ε`); for
`ε = 0` these are `r^|t|` with `r = e^c`, for `ε > 0` they are strictly log-convex. The proof:

* `fit_forces`: a fit within factor `F` forces `e^{cγ + εγ²} ≤ F · C(e^{c+ε})`, where
  `C(z) = cosh (γ arcosh z)`. This is `fit_bound` of `MomentSharpSpread`, which rests on the
  spread inequality `A ≤ C(B)` for moments and on `C(z)/z` decreasing. For `ε = 0` it reads
  `r^a ≤ F C(r^b)` with `a = γ`, `b = 1`.
* `C(z) ≤ ((2z)^γ + 1)/2`, so a fit gives `e^{cγ} (1 - F 2^γ e^{γε}/2) ≤ F/2`. Since
  `F < 2`, first `γ` small and then `c` large contradict this (`parameters`).

`factor_iff` packages both directions for five-entry tables: a factor `F` always admits a fit
`M < L < F M` exactly when `F ≥ 2`. `limit_bound` records the obstruction at a fixed ratio
`γ`: if every table `r^|t|` (`ε = 0`, all `r = e^c ≥ 1`) at the orders `-1, -γ, 0, γ, 1` admits
a fit within factor `F`, then `F ≥ 2^{1-γ}`. Whether `2^{1-γ}` is attained at fixed `γ` is not
addressed.

This was sketched in `ads_cft_handoff.md` (sketch 1); the Lean proof uses the repository's sharp
envelope `SymmetricMoments.envelope`. Only finitely many atoms are excluded; the statement says
nothing about fits by measures with infinitely many atoms, and nothing about tables of fewer
than five readings.
-/
namespace Theory.MomentSharp
noncomputable section
set_option autoImplicit false

open Real Finset
open MomentApproximation (OrderedSlopes)

universe u

/-- Strict discrete log-convexity: every chord slope is strictly below the next one. -/
def StrictSlopes {ι : Type*} [LinearOrder ι] (s v : ι → ℝ) : Prop :=
  ∀ i j k, i < j → j < k → (v j - v i) / (s j - s i) < (v k - v j) / (s k - s j)

/-- The five orders `-1, -γ, 0, γ, 1`. -/
def orders (γ : ℝ) : Fin 5 → ℝ := ![-1, -γ, 0, γ, 1]

/-- The convex profile `c |t| + ε t²` of the table. -/
def profile (c ε t : ℝ) : ℝ := c * |t| + ε * t ^ 2

/-- The table `exp (c |t| + ε t²)` at the five orders; `r^|t|` with `r = e^c` when `ε = 0`. -/
def table (γ c ε : ℝ) (i : Fin 5) : ℝ := exp (profile c ε (orders γ i))

theorem orders_zero (γ : ℝ) : orders γ 0 = -1 := rfl
theorem orders_one (γ : ℝ) : orders γ 1 = -γ := rfl
theorem orders_two (γ : ℝ) : orders γ 2 = 0 := rfl
theorem orders_three (γ : ℝ) : orders γ 3 = γ := rfl
theorem orders_four (γ : ℝ) : orders γ 4 = 1 := rfl

theorem orders_strictMono {γ : ℝ} (g0 : 0 < γ) (g1 : γ < 1) : StrictMono (orders γ) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
  fin_cases i
  · show (-1 : ℝ) < -γ
    linarith
  · show -γ < (0 : ℝ)
    linarith
  · show (0 : ℝ) < γ
    exact g0
  · show γ < (1 : ℝ)
    exact g1

theorem profile_convex {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 ≤ ε) :
    ConvexOn ℝ Set.univ (profile c ε) := by
  refine ⟨convex_univ, fun t _ r _ a b ha hb hab => ?_⟩
  simp only [profile, smul_eq_mul]
  have h1 := abs_add_le (a * t) (b * r)
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h1
  obtain rfl : b = 1 - a := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hc,
    mul_nonneg (mul_nonneg (mul_nonneg hε ha) hb) (sq_nonneg (t - r))]

theorem profile_strictConvex {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) :
    StrictConvexOn ℝ Set.univ (profile c ε) := by
  refine ⟨convex_univ, fun t _ r _ htr a b ha hb hab => ?_⟩
  simp only [profile, smul_eq_mul]
  have h1 := abs_add_le (a * t) (b * r)
  rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb] at h1
  obtain rfl : b = 1 - a := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hc,
    mul_pos (mul_pos (mul_pos hε ha) hb) (sq_pos_iff.mpr (sub_ne_zero.mpr htr))]

theorem table_log (γ c ε : ℝ) :
    (fun i => log (table γ c ε i)) = fun i => profile c ε (orders γ i) :=
  funext fun _ => log_exp _

/-- The table satisfies the exact hypothesis of `MomentApproximation.two`. -/
theorem table_ordered {γ c ε : ℝ} (g0 : 0 < γ) (g1 : γ < 1) (hc : 0 ≤ c) (hε : 0 ≤ ε) :
    OrderedSlopes (orders γ) (fun i => log (table γ c ε i)) := by
  rw [table_log]
  intro i j k p q
  exact (profile_convex hc hε).slope_mono_adjacent (Set.mem_univ _) (Set.mem_univ _)
    (orders_strictMono g0 g1 p) (orders_strictMono g0 g1 q)

/-- For `ε > 0` the table is strictly log-convex. -/
theorem table_strict {γ c ε : ℝ} (g0 : 0 < γ) (g1 : γ < 1) (hc : 0 ≤ c) (hε : 0 < ε) :
    StrictSlopes (orders γ) (fun i => log (table γ c ε i)) := by
  rw [table_log]
  intro i j k p q
  exact (profile_strictConvex hc hε).slope_strict_mono_adjacent (Set.mem_univ _)
    (Set.mem_univ _) (orders_strictMono g0 g1 p) (orders_strictMono g0 g1 q)

theorem table_zero (γ c ε : ℝ) : table γ c ε 0 = exp (c + ε) := by
  rw [table, orders_zero, profile, abs_neg, abs_one, neg_one_sq, mul_one, mul_one]

theorem table_one {γ : ℝ} (g0 : 0 < γ) (c ε : ℝ) :
    table γ c ε 1 = exp (c * γ + ε * γ ^ 2) := by
  rw [table, orders_one, profile, abs_neg, abs_of_pos g0, neg_sq]

theorem table_two (γ c ε : ℝ) : table γ c ε 2 = 1 := by
  rw [table, orders_two]
  simp [profile]

theorem table_three {γ : ℝ} (g0 : 0 < γ) (c ε : ℝ) :
    table γ c ε 3 = exp (c * γ + ε * γ ^ 2) := by
  rw [table, orders_three, profile, abs_of_pos g0]

theorem table_four (γ c ε : ℝ) : table γ c ε 4 = exp (c + ε) := by
  rw [table, orders_four, profile, abs_one, one_pow, mul_one, mul_one]

/-- **The obstruction for the five-entry table.** A fit within factor `F` by finitely many atoms
forces `1 ≤ F` and `e^{cγ + εγ²} ≤ F · cosh (γ arcosh e^{c+ε})`. -/
theorem fit_forces {γ c ε F : ℝ} (g0 : 0 < γ) (g1 : γ < 1) (hc : 0 ≤ c) (hε : 0 ≤ ε)
    {κ : Type*} [Fintype κ] {a x : κ → ℝ} (ha : ∀ k, 0 ≤ a k) (hx : ∀ k, 0 < x k)
    (h : ∀ j, table γ c ε j ≤ ∑ k, a k * x k ^ orders γ j ∧
      ∑ k, a k * x k ^ orders γ j ≤ F * table γ c ε j) :
    1 ≤ F ∧ exp (c * γ + ε * γ ^ 2) ≤ F * curve γ (exp (c + ε)) := by
  have h' : ∀ j, table γ c ε j ≤ power a x (orders γ j) ∧
      power a x (orders γ j) ≤ F * table γ c ε j := h
  obtain ⟨l0, u0⟩ := h' 0
  obtain ⟨l1, u1⟩ := h' 1
  obtain ⟨l2, u2⟩ := h' 2
  obtain ⟨l3, u3⟩ := h' 3
  obtain ⟨l4, u4⟩ := h' 4
  rw [orders_zero, table_zero] at l0 u0
  rw [orders_one, table_one g0] at l1 u1
  rw [orders_two, table_two] at l2 u2
  rw [orders_three, table_three g0] at l3 u3
  rw [orders_four, table_four] at l4 u4
  have h0 : 0 < power a x 0 := lt_of_lt_of_le one_pos l2
  have F1 : 1 ≤ F := by linarith
  refine ⟨F1, ?_⟩
  have e1 : 1 ≤ exp (c + ε) := one_le_exp (by linarith)
  have β0 : 0 ≤ F * exp (c + ε) := mul_nonneg (by linarith) (exp_pos _).le
  have lo : exp (c * γ + ε * γ ^ 2) ≤ √(power a x (-γ) * power a x γ) := by
    rw [← sqrt_mul_self (exp_pos (c * γ + ε * γ ^ 2)).le]
    exact sqrt_le_sqrt (mul_le_mul l1 l3 (exp_pos _).le (power_nonneg ha hx _))
  have hi : √(power a x (-1) * power a x 1) ≤ F * exp (c + ε) := by
    rw [← sqrt_mul_self β0]
    exact sqrt_le_sqrt (mul_le_mul u0 u4 (power_nonneg ha hx _) β0)
  have b := fit_bound ha hx g0 g1 h0 (show power a x 0 ≤ F by linarith)
    (le_mul_of_one_le_right (by linarith) e1) lo hi
  rwa [div_one, mul_div_cancel_left₀ _ (show F ≠ 0 by linarith)] at b

/-- Explicit parameters: for `F < 2` and `ε ≤ 1` there are `0 < γ < 1` and `c ≥ 0` with
`F ((2 e^{c+ε})^γ + 1)/2 < e^{cγ}`. -/
theorem parameters {F ε : ℝ} (hF : F < 2) (hε1 : ε ≤ 1) :
    ∃ γ c : ℝ, 0 < γ ∧ γ < 1 ∧ 0 ≤ c ∧
      F * ((exp (γ * log (2 * exp (c + ε))) + 1) / 2) < exp (c * γ) := by
  obtain ⟨G, G1, G2, FG⟩ : ∃ G : ℝ, 1 ≤ G ∧ G < 2 ∧ F ≤ G :=
    ⟨max F 1, le_max_right _ _, max_lt hF one_lt_two, le_max_left _ _⟩
  have G0 : 0 < G := by linarith
  have l2 : 0 < log 2 := log_pos one_lt_two
  have q0 : 0 < 2 / G := div_pos two_pos G0
  have ℓ0 : 0 < log (2 / G) := log_pos ((one_lt_div G0).mpr G2)
  have ℓ2 : log (2 / G) ≤ log 2 := log_le_log q0 (div_le_self zero_le_two G1)
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = log (2 / G) / 2 / (log 2 + 1) := ⟨_, rfl⟩
  have K0 : 0 < log 2 + 1 := by linarith
  have γ0 : 0 < γ := by
    rw [hγ]
    exact div_pos (by linarith) K0
  have γ1 : γ < 1 := by
    rw [hγ, div_lt_one K0]
    linarith
  have hγK : γ * (log 2 + 1) = log (2 / G) / 2 := by
    rw [hγ]
    exact div_mul_cancel₀ _ K0.ne'
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = G / 2 * exp (γ * (log 2 + ε)) := ⟨_, rfl⟩
  have θ1 : θ < 1 := by
    have a : exp (γ * (log 2 + ε)) ≤ exp (log (2 / G) / 2) := by
      rw [← hγK]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) γ0.le)
    have b : exp (log (2 / G) / 2) < 2 / G :=
      calc exp (log (2 / G) / 2) < exp (log (2 / G)) := exp_lt_exp.mpr (by linarith)
        _ = 2 / G := exp_log q0
    have c' : G / 2 * (2 / G) = 1 := by
      rw [div_mul_div_comm, mul_comm G 2, div_self (mul_pos two_pos G0).ne']
    rw [hθ]
    calc G / 2 * exp (γ * (log 2 + ε)) ≤ G / 2 * exp (log (2 / G) / 2) :=
          mul_le_mul_of_nonneg_left a (by linarith)
      _ < G / 2 * (2 / G) := mul_lt_mul_of_pos_left b (by linarith)
      _ = 1 := c'
  have θ0 : 0 ≤ θ := by
    rw [hθ]
    exact mul_nonneg (by linarith) (exp_pos _).le
  have h1θ : 0 < 1 - θ := by linarith
  refine ⟨γ, G / 2 / (1 - θ) / γ, γ0, γ1,
    div_nonneg (div_nonneg (by linarith) h1θ.le) γ0.le, ?_⟩
  have hcγ : G / 2 / (1 - θ) / γ * γ = G / 2 / (1 - θ) := div_mul_cancel₀ _ γ0.ne'
  have e1 : exp (γ * log (2 * exp (G / 2 / (1 - θ) / γ + ε))) =
      exp (γ * (log 2 + ε)) * exp (G / 2 / (1 - θ) / γ * γ) := by
    rw [log_mul two_ne_zero (exp_pos _).ne', log_exp, ← exp_add]
    congr 1
    ring
  rw [e1, hcγ]
  have hX := add_one_le_exp (G / 2 / (1 - θ))
  have k : G / 2 + (1 - θ) ≤ (1 - θ) * exp (G / 2 / (1 - θ)) := by
    have m := mul_le_mul_of_nonneg_left hX h1θ.le
    rw [mul_add, mul_div_cancel₀ _ h1θ.ne', mul_one] at m
    exact m
  have hb : 0 ≤ (exp (γ * (log 2 + ε)) * exp (G / 2 / (1 - θ)) + 1) / 2 := by positivity
  calc F * ((exp (γ * (log 2 + ε)) * exp (G / 2 / (1 - θ)) + 1) / 2)
      ≤ G * ((exp (γ * (log 2 + ε)) * exp (G / 2 / (1 - θ)) + 1) / 2) :=
        mul_le_mul_of_nonneg_right FG hb
    _ = θ * exp (G / 2 / (1 - θ)) + G / 2 := by
        rw [hθ]
        ring
    _ < exp (G / 2 / (1 - θ)) := by linarith

/-- For every `F < 2` and `0 ≤ ε ≤ 1` some table `exp (c |t| + ε t²)` at the orders
`-1, -γ, 0, γ, 1` admits no fit within factor `F` by finitely many atoms. -/
theorem table_no_fit {F ε : ℝ} (hF : F < 2) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∃ γ c : ℝ, 0 < γ ∧ γ < 1 ∧ 0 ≤ c ∧
      ∀ (κ : Type u) [Fintype κ] (a x : κ → ℝ), (∀ k, 0 ≤ a k) → (∀ k, 0 < x k) →
        ¬ ∀ j, table γ c ε j ≤ ∑ k, a k * x k ^ orders γ j ∧
          ∑ k, a k * x k ^ orders γ j ≤ F * table γ c ε j := by
  obtain ⟨γ, c, g0, g1, hc, key⟩ := parameters hF hε1
  refine ⟨γ, c, g0, g1, hc, ?_⟩
  intro κ _ a x ha hx h
  obtain ⟨F1, b⟩ := fit_forces g0 g1 hc hε0 ha hx h
  have up := curve_upper g0.le (one_le_exp (by linarith : (0:ℝ) ≤ c + ε))
  have v : exp (c * γ) ≤ exp (c * γ + ε * γ ^ 2) :=
    exp_le_exp.mpr (le_add_of_nonneg_right (mul_nonneg hε0 (sq_nonneg γ)))
  have w := mul_le_mul_of_nonneg_left up (by linarith : (0:ℝ) ≤ F)
  linarith

/-- **The factor two of `MomentApproximation.two` is optimal.** For every `F < 2` there is a
five-entry table with strictly increasing orders and positive, (strictly) log-convex values that
no nonnegative combination of finitely many powers matches within the factor `F`. -/
theorem two_optimal {F : ℝ} (hF : F < 2) :
    ∃ s M : Fin 5 → ℝ, StrictMono s ∧ (∀ i, 0 < M i) ∧
      OrderedSlopes s (fun i => log (M i)) ∧ StrictSlopes s (fun i => log (M i)) ∧
      ∀ (κ : Type u) [Fintype κ] (a x : κ → ℝ), (∀ k, 0 ≤ a k) → (∀ k, 0 < x k) →
        ¬ ∀ j, M j ≤ ∑ k, a k * x k ^ s j ∧ ∑ k, a k * x k ^ s j ≤ F * M j := by
  obtain ⟨γ, c, g0, g1, hc, h⟩ := table_no_fit hF zero_le_one le_rfl
  exact ⟨orders γ, table γ c 1, orders_strictMono g0 g1, fun _ => exp_pos _,
    table_ordered g0 g1 hc zero_le_one, table_strict g0 g1 hc one_pos, h⟩

/-- **The obstruction at a fixed ratio `γ`.** If for every `c ≥ 0` the table `e^{c |t|}` (that
is `r^|t|` with `r = e^c`) at the orders `-1, -γ, 0, γ, 1` admits a fit within factor `F` by
finitely many atoms, then `F ≥ 2^{1-γ}`. -/
theorem limit_bound {γ F : ℝ} (g0 : 0 < γ) (g1 : γ < 1)
    (H : ∀ c : ℝ, 0 ≤ c → ∃ (n : ℕ) (a x : Fin n → ℝ), (∀ k, 0 ≤ a k) ∧ (∀ k, 0 < x k) ∧
      ∀ j, table γ c 0 j ≤ ∑ k, a k * x k ^ orders γ j ∧
        ∑ k, a k * x k ^ orders γ j ≤ F * table γ c 0 j) :
    (2 : ℝ) ^ (1 - γ) ≤ F := by
  have step : ∀ c : ℝ, 0 ≤ c →
      1 ≤ F ∧ exp (c * γ) ≤ F * ((2 ^ γ * exp (c * γ) + 1) / 2) := by
    intro c hc
    obtain ⟨n, a, x, ha, hx, h⟩ := H c hc
    obtain ⟨F1, b⟩ := fit_forces g0 g1 hc le_rfl ha hx h
    simp only [zero_mul, add_zero] at b
    have up := curve_upper g0.le (one_le_exp hc)
    have e : exp (γ * log (2 * exp c)) = 2 ^ γ * exp (c * γ) := by
      rw [log_mul two_ne_zero (exp_pos c).ne', log_exp, rpow_def_of_pos two_pos, ← exp_add]
      congr 1
      ring
    rw [e] at up
    exact ⟨F1, b.trans (mul_le_mul_of_nonneg_left up (by linarith))⟩
  obtain ⟨F1, -⟩ := step 0 le_rfl
  refine not_lt.mp fun hF => ?_
  have p2 : 0 < (2 : ℝ) ^ γ := rpow_pos_of_pos two_pos γ
  have hu : F * 2 ^ γ < 2 :=
    calc F * 2 ^ γ < 2 ^ (1 - γ) * 2 ^ γ := mul_lt_mul_of_pos_right hF p2
      _ = 2 := by rw [← rpow_add two_pos, sub_add_cancel, rpow_one]
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = F / (2 - F * 2 ^ γ) := ⟨_, rfl⟩
  have hK2 : K * (2 - F * 2 ^ γ) = F := by
    rw [hK]
    exact div_mul_cancel₀ F (sub_pos.mpr hu).ne'
  have K0 : 0 ≤ K := by
    rw [hK]
    exact div_nonneg (by linarith) (sub_pos.mpr hu).le
  obtain ⟨-, b⟩ := step (K / γ) (div_nonneg K0 g0.le)
  rw [div_mul_cancel₀ K g0.ne'] at b
  have hKe := add_one_le_exp K
  nlinarith [mul_nonneg (sub_nonneg.mpr hKe) (sub_pos.mpr hu).le]

/-- **The best factor for five-entry tables.** Every table of five strictly increasing orders and
positive values with `OrderedSlopes` admits a fit `Mⱼ < ∑ᵢ aᵢ xᵢ^(sⱼ) < F Mⱼ` by at most five
atoms exactly when `F ≥ 2`. The direction `←` is `MomentApproximation.two`; the direction `→` is
`two_optimal`, which excludes even non-strict fits by any finite number of atoms. -/
theorem factor_iff (F : ℝ) :
    (∀ s M : Fin 5 → ℝ, StrictMono s → (∀ i, 0 < M i) →
      OrderedSlopes s (fun i => log (M i)) →
        ∃ a x : Fin 5 → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 < x i) ∧
          ∀ j, M j < ∑ i, a i * x i ^ s j ∧ ∑ i, a i * x i ^ s j < F * M j) ↔ 2 ≤ F := by
  constructor
  · intro H
    refine not_lt.mp fun hF => ?_
    obtain ⟨s, M, p, u, h, -, no⟩ := two_optimal.{0} hF
    obtain ⟨a, x, ha, hx, fit⟩ := H s M p u h
    exact no (Fin 5) a x ha hx fun j => ⟨(fit j).1.le, (fit j).2.le⟩
  · intro hF s M p u h
    obtain ⟨a, x, ha, hx, fit⟩ := MomentApproximation.two p u h
    exact ⟨a, x, ha, hx, fun j =>
      ⟨(fit j).1, (fit j).2.trans_le (mul_le_mul_of_nonneg_right hF (u j).le)⟩⟩

end
end Theory.MomentSharp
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

/- math/MomentPrefix.lean -/
section
/-!
# Moment approximation of a finite prefix and the universal relative ratio bound
-/
namespace Theory.MomentApproximation
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

open SymmetricMoments
variable {M : ℕ → ℝ} {m i j k : ℕ}

theorem below_tangent {u : ℕ → ℝ} (h : Monotone (fun i => u (i+1)-u i)) (i j : ℕ) :
    u j + ((i:ℝ)-j)*(u (j+1)-u j) ≤ u i := by
  rcases le_total j i with t|t
  · induction i, t using Nat.le_induction with
    | base => simp
    | succ i t ih =>
      push_cast
      linarith only [ih,h t]
  induction t using Nat.decreasingInduction with
  | self => simp
  | of_succ i hi ih =>
    push_cast at ih
    linarith only [ih,h hi.le]

theorem nat_slopes (p : ∀ i, 0 < M i) (q : Adjacent M) (m : ℕ) :
    OrderedSlopes (fun j : Fin (m+1) => (j.val:ℝ)) (fun j => log (M j)) := by
  intro i j k u v
  dsimp only
  have a := increments p q
  apply le_trans (b:=log (M (j.val+1))-log (M j))
  · rw [div_le_iff₀ (sub_pos.mpr (by exact_mod_cast (show i.val < j.val from u)))]
    linarith only [below_tangent (u:=fun i => log (M i)) a i j]
  rw [le_div_iff₀ (sub_pos.mpr (by exact_mod_cast (show j.val < k.val from v)))]
  linarith only [below_tangent (u:=fun i => log (M i)) a k j]

theorem finite_prefix (p : ∀ i, 0 < M i) (q : Adjacent M) (m : ℕ) :
    ∃ a x : Fin (m+1) → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 < x i) ∧
      ∀ j ≤ m, M j < ∑ i, a i * (x i)^j ∧ ∑ i, a i * (x i)^j < 2*M j := by
  obtain ⟨a,x,u,v,h⟩ := two (show StrictMono (fun j : Fin (m+1) => (j.val:ℝ)) from
    fun _ _ e => Nat.cast_lt.mpr (Fin.lt_def.mp e))
    (fun i : Fin (m+1) => p i) (nat_slopes p q m)
  refine ⟨a,x,u,v,fun j k => ?_⟩
  simpa only [Real.rpow_natCast] using h ⟨j,Nat.lt_succ_of_le k⟩

theorem three_fifths {A B C D g : ℝ} (p : 0 < A) (q : 0 < B) (r : 0 < g)
    (a : A < C) (b : C < 2*A) (c : B < D) (d : D < 2*B) :
    (1-3/5)*(g*(A/B)) < (4/5*g)*(C/D) ∧
      (4/5*g)*(C/D) < (1+3/5)*(g*(A/B)) := by
  have t := q.trans c
  constructor
  · field_simp
    linarith only [mul_lt_mul_of_pos_right a q,mul_lt_mul_of_pos_left d p]
  field_simp
  linarith only [mul_lt_mul_of_pos_right b q,mul_lt_mul_of_pos_left c p]

end
end Theory.MomentApproximation
end

/- math/MomentSharpRatio.lean -/
section
/-!
# The ratio tolerance `3/5` is optimal

**What `two` and `three_fifths` give** (`ratio_readings`). Take a finite table admitted by
`MomentApproximation.two`: strictly increasing real orders `sᵢ`, positive values `Mᵢ` and
`OrderedSlopes s (log M)`. Read it through any family of ratios `g_q · M(num r)/M(den r)`, where
the positive gain `g_q` is shared by all readings `r` of a group `q`. Then one nonnegative
combination of finitely many powers `L(t) = ∑ₖ aₖ xₖ^t` reproduces every reading with the gains
`4/5 · g_q`, within relative error strictly below `3/5`: `two` gives `M < L < 2M` at every order
and `three_fifths` turns this into the ratio bounds.

**Optimality.** Sketch 2 of `ads_cft_handoff.md` uses four readings at five orders
`s₀ < … < s₄` (in the symmetric case `m-b, m-a, m, m+a, m+b`): `g M₁/M₀` and `g M₄/M₃` share the
gain `g`, and `h M₂/M₁` and `h M₃/M₂` share the gain `h` (`Reproduces`). Call `δ` universal
(`Universal δ`) if for every five-entry table admitted by `two` and all positive gains `g, h`, some
nonnegative combination of finitely many powers, with real gains `g', h'` of its own, reproduces
the four readings within relative error `δ`. Then (`universal_iff`)

  `Universal δ ↔ 3/5 ≤ δ`.

The fitted gains are free here, so the lower bound is stronger than one for the fixed gains
`4/5 · g` of `three_fifths`. In the format of `ratio_readings`, `ratio_readings_sharp` says that for
`δ < 3/5` one table and the four readings above (all gains `1`) defeat every finite combination of
powers and every choice of gains shared within the two groups.

For `δ < 3/5` the counterexample (`ratio_counterexample`) is the table `exp (c |t| + t²)` at the
symmetric orders `-1, -γ, 0, γ, 1`, with gains `g = h = 1`; it is even strictly log-convex.
Removing the gains (`eliminate`) forces `√s A ≤ A'` and `√s A B' ≤ A' B` for the spreads
`A, B` of the table and `A', B'` of the moments, `s = (1-δ)/(1+δ)`. Then `ratio_bound` gives
`√s A ≤ cosh (γ arcosh B)`, and `parameters` contradicts it because `1/√s < 2`. The proof does
not use the assumption `b > 2a` of sketch 2.

Not covered: reading schemes other than these four readings, tables that are not admitted by
`two`, and fits by measures with infinitely many atoms.
-/
namespace Theory.MomentSharp
noncomputable section
set_option autoImplicit false

open Real Finset
open MomentApproximation (OrderedSlopes two three_fifths)

/-- `R'` reproduces `R` within relative error `δ`. -/
def Near (δ R R' : ℝ) : Prop := (1 - δ) * R ≤ R' ∧ R' ≤ (1 + δ) * R

/-- The four readings of sketch 2 at five orders: `g M₁/M₀`, `g M₄/M₃` (gain `g`) and
`h M₂/M₁`, `h M₃/M₂` (gain `h`). `Reproduces δ M L g h g' h'` says that the readings of `L` with
gains `g', h'` reproduce those of `M` with gains `g, h` within relative error `δ`. -/
def Reproduces (δ : ℝ) (M L : Fin 5 → ℝ) (g h g' h' : ℝ) : Prop :=
  Near δ (g * (M 1 / M 0)) (g' * (L 1 / L 0)) ∧ Near δ (g * (M 4 / M 3)) (g' * (L 4 / L 3)) ∧
    Near δ (h * (M 2 / M 1)) (h' * (L 2 / L 1)) ∧ Near δ (h * (M 3 / M 2)) (h' * (L 3 / L 2))

/-- `δ` is a universal tolerance for the four readings: for every table admitted by
`MomentApproximation.two` and all positive gains `g, h`, some nonnegative combination of finitely
many powers reproduces the readings within relative error `δ`, with gains of its own. -/
def Universal (δ : ℝ) : Prop :=
  ∀ (s M : Fin 5 → ℝ) (g h : ℝ), StrictMono s → (∀ i, 0 < M i) →
    OrderedSlopes s (fun i => log (M i)) → 0 < g → 0 < h →
    ∃ (n : ℕ) (a x : Fin n → ℝ) (g' h' : ℝ), (∀ k, 0 ≤ a k) ∧ (∀ k, 0 < x k) ∧
      Reproduces δ M (fun j => ∑ k, a k * x k ^ s j) g h g' h'

/-- **What `two` and `three_fifths` give for ratio readings.** For a table admitted by
`MomentApproximation.two` and ratio readings `g (grp r) · M (num r) / M (den r)` with positive
gains shared within groups, one nonnegative combination of finitely many powers reproduces every
reading with the gains `4/5 · g`, within relative error strictly below `3/5`. -/
theorem ratio_readings {ι : Type*} [LinearOrder ι] [Fintype ι] [Nonempty ι] {ρ Γ : Type*}
    {s M : ι → ℝ} (p : StrictMono s) (u : ∀ i, 0 < M i)
    (h : OrderedSlopes s (fun i => log (M i))) (num den : ρ → ι) (grp : ρ → Γ) (g : Γ → ℝ)
    (hg : ∀ q, 0 < g q) :
    ∃ a x : ι → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 < x i) ∧ ∀ r,
      (1 - 3 / 5) * (g (grp r) * (M (num r) / M (den r))) <
          4 / 5 * g (grp r) * ((∑ i, a i * x i ^ s (num r)) / ∑ i, a i * x i ^ s (den r)) ∧
        4 / 5 * g (grp r) * ((∑ i, a i * x i ^ s (num r)) / ∑ i, a i * x i ^ s (den r)) <
          (1 + 3 / 5) * (g (grp r) * (M (num r) / M (den r))) := by
  obtain ⟨a, x, ha, hx, hfit⟩ := two p u h
  exact ⟨a, x, ha, hx, fun r => three_fifths (u (num r)) (u (den r)) (hg (grp r))
    (hfit (num r)).1 (hfit (num r)).2 (hfit (den r)).1 (hfit (den r)).2⟩

/-- Every tolerance `δ ≥ 3/5` is universal. -/
theorem universal_of {δ : ℝ} (hδ : 3 / 5 ≤ δ) : Universal δ := by
  intro s M g h p u hM hg hh
  obtain ⟨a, x, ha, hx, hfit⟩ := two p u hM
  have near : ∀ {G : ℝ} (i j : Fin 5), 0 < G →
      Near δ (G * (M i / M j)) (4 / 5 * G * ((∑ k, a k * x k ^ s i) / ∑ k, a k * x k ^ s j)) := by
    intro G i j hG
    obtain ⟨l, r⟩ := three_fifths (u i) (u j) hG (hfit i).1 (hfit i).2 (hfit j).1 (hfit j).2
    have hR : 0 < G * (M i / M j) := mul_pos hG (div_pos (u i) (u j))
    generalize G * (M i / M j) = R at l r hR ⊢
    generalize 4 / 5 * G * ((∑ k, a k * x k ^ s i) / ∑ k, a k * x k ^ s j) = F at l r ⊢
    unfold Near
    constructor <;> nlinarith
  refine ⟨5, a, x, 4 / 5 * g, 4 / 5 * h, ha, hx, ?_⟩
  unfold Reproduces
  exact ⟨near 1 0 hg, near 4 3 hg, near 2 1 hh, near 3 2 hh⟩

/-- A reproduction of a positive table forces `δ ≥ 0`. -/
theorem reproduces_nonneg {δ : ℝ} {M L : Fin 5 → ℝ} {g h g' h' : ℝ} (hM : ∀ i, 0 < M i)
    (hg : 0 < g) (r : Reproduces δ M L g h g' h') : 0 ≤ δ := by
  obtain ⟨⟨l1, u1⟩, -⟩ := r
  have hR : 0 < g * (M 1 / M 0) := mul_pos hg (div_pos (hM 1) (hM 0))
  nlinarith

/-- A reproduction within `δ < 1` makes the fitted reading `L 2 / L 1` nonzero. -/
theorem fitted_ne {δ : ℝ} {M L : Fin 5 → ℝ} {g h g' h' : ℝ} (hδ : δ < 1) (hM : ∀ i, 0 < M i)
    (hh : 0 < h) (r : Reproduces δ M L g h g' h') : L 2 / L 1 ≠ 0 := by
  obtain ⟨-, -, ⟨l3, -⟩, -⟩ := r
  intro e
  rw [e, mul_zero] at l3
  have : 0 < (1 - δ) * (h * (M 2 / M 1)) :=
    mul_pos (by linarith) (mul_pos hh (div_pos (hM 2) (hM 1)))
  linarith

/-- **Removing the gains.** A reproduction of the four readings of `M` by positive `L` gives
`(1-δ) M₁M₃ L₂² ≤ (1+δ) M₂² L₁L₃` and `(1-δ) M₁M₃ L₀L₄ ≤ (1+δ) M₀M₄ L₁L₃`. -/
theorem eliminate {δ : ℝ} {M L : Fin 5 → ℝ} {g h g' h' : ℝ} (hM : ∀ i, 0 < M i)
    (hL : ∀ i, 0 < L i) (hg : 0 < g) (hh : 0 < h) (r : Reproduces δ M L g h g' h') :
    (1 - δ) * (M 1 * M 3) * L 2 ^ 2 ≤ (1 + δ) * M 2 ^ 2 * (L 1 * L 3) ∧
      (1 - δ) * (M 1 * M 3) * (L 0 * L 4) ≤ (1 + δ) * (M 0 * M 4) * (L 1 * L 3) := by
  obtain ⟨⟨l1, -⟩, ⟨-, u2⟩, ⟨-, u3⟩, ⟨l4, -⟩⟩ := r
  have c1 := gain_cross (div_pos (hL 3) (hL 2)).le (div_pos (hL 2) (hL 1)).le l4 u3
  have c2 := gain_cross (div_pos (hL 1) (hL 0)).le (div_pos (hL 4) (hL 3)).le l1 u2
  constructor
  · have k := mul_le_mul_of_nonneg_right c1
      (div_pos (mul_pos (mul_pos (mul_pos (hM 1) (hM 2)) (hL 1)) (hL 2)) hh).le
    have e1 : (1 - δ) * (h * (M 3 / M 2)) * (L 2 / L 1) * (M 1 * M 2 * L 1 * L 2 / h) =
        (1 - δ) * (M 1 * M 3) * L 2 ^ 2 * (h / h) * (M 2 / M 2) * (L 1 / L 1) := by ring
    have e2 : (1 + δ) * (h * (M 2 / M 1)) * (L 3 / L 2) * (M 1 * M 2 * L 1 * L 2 / h) =
        (1 + δ) * M 2 ^ 2 * (L 1 * L 3) * (h / h) * (M 1 / M 1) * (L 2 / L 2) := by ring
    rw [e1, e2, div_self hh.ne', div_self (hM 2).ne', div_self (hL 1).ne',
      div_self (hM 1).ne', div_self (hL 2).ne'] at k
    simpa only [mul_one] using k
  · have k := mul_le_mul_of_nonneg_right c2
      (div_pos (mul_pos (mul_pos (mul_pos (hM 0) (hM 3)) (hL 0)) (hL 3)) hg).le
    have e1 : (1 - δ) * (g * (M 1 / M 0)) * (L 4 / L 3) * (M 0 * M 3 * L 0 * L 3 / g) =
        (1 - δ) * (M 1 * M 3) * (L 0 * L 4) * (g / g) * (M 0 / M 0) * (L 3 / L 3) := by ring
    have e2 : (1 + δ) * (g * (M 4 / M 3)) * (L 1 / L 0) * (M 0 * M 3 * L 0 * L 3 / g) =
        (1 + δ) * (M 0 * M 4) * (L 1 * L 3) * (g / g) * (M 3 / M 3) * (L 0 / L 0) := by ring
    rw [e1, e2, div_self hg.ne', div_self (hM 0).ne', div_self (hL 3).ne',
      div_self (hM 3).ne', div_self (hL 0).ne'] at k
    simpa only [mul_one] using k

/-- **The counterexample below `3/5`.** For `δ < 3/5` there is a five-entry table with strictly
increasing (symmetric) orders and positive, strictly log-convex values whose four readings with
gains `g = h = 1` no nonnegative combination of finitely many powers reproduces within relative
error `δ`, whatever its gains. -/
theorem ratio_counterexample {δ : ℝ} (hδ : δ < 3 / 5) :
    ∃ s M : Fin 5 → ℝ, StrictMono s ∧ (∀ i, 0 < M i) ∧
      OrderedSlopes s (fun i => log (M i)) ∧ StrictSlopes s (fun i => log (M i)) ∧
      ∀ (n : ℕ) (a x : Fin n → ℝ) (g' h' : ℝ), (∀ k, 0 ≤ a k) → (∀ k, 0 < x k) →
        ¬ Reproduces δ M (fun j => ∑ k, a k * x k ^ s j) 1 1 g' h' := by
  rcases lt_or_ge δ 0 with hneg | δ0
  · refine ⟨orders (1 / 2), table (1 / 2) 0 1, orders_strictMono (by norm_num) (by norm_num),
      fun _ => exp_pos _, table_ordered (by norm_num) (by norm_num) le_rfl zero_le_one,
      table_strict (by norm_num) (by norm_num) le_rfl one_pos, ?_⟩
    intro n a x g' h' _ _ r
    have hM : ∀ i, 0 < table (1 / 2) 0 1 i := fun _ => exp_pos _
    exact absurd (reproduces_nonneg hM one_pos r) (not_le.mpr hneg)
  have h1δ : 0 < 1 + δ := by linarith
  have hdδ : 0 < 1 - δ := by linarith
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = √((1 - δ) / (1 + δ)) := ⟨_, rfl⟩
  have hσ2 : σ ^ 2 = (1 - δ) / (1 + δ) := by rw [hσ, sq_sqrt (div_pos hdδ h1δ).le]
  have hσh : 1 / 2 < σ := by
    rw [hσ]
    apply lt_sqrt_of_sq_lt
    rw [lt_div_iff₀ h1δ]
    nlinarith
  have hF : 1 / σ < 2 := by
    rw [div_lt_iff₀ (show (0:ℝ) < σ by linarith)]
    linarith
  obtain ⟨γ, c, g0, g1, hc, key⟩ := parameters (ε := 1) hF le_rfl
  refine ⟨orders γ, table γ c 1, orders_strictMono g0 g1, fun _ => exp_pos _,
    table_ordered g0 g1 hc zero_le_one, table_strict g0 g1 hc one_pos, ?_⟩
  intro n a x g' h' ha hx r
  have r' : Reproduces δ (table γ c 1) (fun j => power a x (orders γ j)) 1 1 g' h' := r
  have hM : ∀ i, 0 < table γ c 1 i := fun _ => exp_pos _
  have hne : power a x (orders γ 2) / power a x (orders γ 1) ≠ 0 :=
    fitted_ne (by linarith) hM one_pos r'
  rw [orders_two] at hne
  have h0 : 0 < power a x 0 :=
    lt_of_le_of_ne (power_nonneg ha hx 0) (Ne.symm (div_ne_zero_iff.mp hne).1)
  have hL : ∀ j, 0 < power a x (orders γ j) := fun j => power_pos ha hx h0 _
  obtain ⟨E1, E2⟩ := eliminate hM hL one_pos one_pos r'
  simp only [orders_zero, orders_one, orders_two, orders_three, orders_four, table_zero,
    table_one g0, table_two, table_three g0, table_four] at E1 E2
  obtain ⟨α, hα⟩ : ∃ α, α = exp (c * γ + 1 * γ ^ 2) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = exp (c + 1) := ⟨_, rfl⟩
  rw [← hα] at E1 E2
  rw [← hβ] at E2 key
  have hβ1 : 1 ≤ β := by
    rw [hβ]
    exact one_le_exp (by linarith)
  have hP : ∀ t, 0 ≤ power a x t := power_nonneg ha hx
  have u : σ * α * power a x 0 ≤ √(power a x (-γ) * power a x γ) := by
    apply le_sqrt_of_sq_le
    have e : (σ * α * power a x 0) ^ 2 = σ ^ 2 * (α * α * power a x 0 ^ 2) := by ring
    rw [e, hσ2, div_mul_eq_mul_div, div_le_iff₀ h1δ]
    linarith [E1]
  have v : σ * α * √(power a x (-1) * power a x 1) ≤ √(power a x (-γ) * power a x γ) * β := by
    rw [← sqrt_sq (zero_le_one.trans hβ1), ← sqrt_mul (mul_nonneg (hP _) (hP _))]
    apply le_sqrt_of_sq_le
    have e : (σ * α * √(power a x (-1) * power a x 1)) ^ 2 =
        σ ^ 2 * (α * α * (power a x (-1) * power a x 1)) := by
      rw [mul_pow, sq_sqrt (mul_nonneg (hP _) (hP _))]
      ring
    rw [e, hσ2, div_mul_eq_mul_div, div_le_iff₀ h1δ]
    linarith [E2]
  have rb := ratio_bound ha hx g0 g1 h0 hβ1 u v
  rw [div_one] at rb
  have up := curve_upper g0.le hβ1
  have hαc : exp (c * γ) ≤ α := by
    rw [hα]
    exact exp_le_exp.mpr (by nlinarith [sq_nonneg γ])
  have hσ0 : 0 < σ := by linarith
  have bound : α ≤ 1 / σ * ((exp (γ * log (2 * β)) + 1) / 2) := by
    rw [one_div_mul_eq_div, le_div_iff₀ hσ0]
    linarith
  linarith

/-- No tolerance below `3/5` is universal. -/
theorem not_universal {δ : ℝ} (hδ : δ < 3 / 5) : ¬ Universal δ := by
  intro U
  obtain ⟨s, M, p, u, h, -, no⟩ := ratio_counterexample hδ
  obtain ⟨n, a, x, g', h', ha, hx, r⟩ := U s M 1 1 p u h one_pos one_pos
  exact no n a x g' h' ha hx r

/-- **The ratio tolerance `3/5` is optimal**: a tolerance is universal for the four readings
exactly when it is at least `3/5`. -/
theorem universal_iff (δ : ℝ) : Universal δ ↔ 3 / 5 ≤ δ :=
  ⟨fun U => not_lt.mp fun h => not_universal h U, universal_of⟩

/-- Numerators of the four readings of sketch 2, as a family indexed by `Fin 4`. -/
def readNum : Fin 4 → Fin 5 := ![1, 4, 2, 3]

/-- Denominators of the four readings of sketch 2. -/
def readDen : Fin 4 → Fin 5 := ![0, 3, 1, 2]

/-- Gain groups of the four readings: the first two share one gain, the last two another. -/
def readGroup : Fin 4 → Fin 2 := ![0, 0, 1, 1]

/-- **`3/5` cannot be lowered in `ratio_readings`.** For `δ < 3/5` there is a five-entry table
admitted by `MomentApproximation.two` (strictly increasing orders, positive values,
`OrderedSlopes`) whose four readings `M (readNum r) / M (readDen r)` (all gains `1`) are not
reproduced within relative error `δ` by any nonnegative combination of finitely many powers with
any real gains `g' q` shared within the two groups `readGroup`. -/
theorem ratio_readings_sharp {δ : ℝ} (hδ : δ < 3 / 5) :
    ∃ s M : Fin 5 → ℝ, StrictMono s ∧ (∀ i, 0 < M i) ∧ OrderedSlopes s (fun i => log (M i)) ∧
      ∀ (n : ℕ) (a x : Fin n → ℝ) (g' : Fin 2 → ℝ), (∀ k, 0 ≤ a k) → (∀ k, 0 < x k) →
        ¬ ∀ r, Near δ (M (readNum r) / M (readDen r)) (g' (readGroup r) *
          ((∑ k, a k * x k ^ s (readNum r)) / ∑ k, a k * x k ^ s (readDen r))) := by
  obtain ⟨s, M, p, u, h, -, no⟩ := ratio_counterexample hδ
  refine ⟨s, M, p, u, h, fun n a x g' ha hx H => no n a x (g' 0) (g' 1) ha hx ?_⟩
  unfold Reproduces
  simp only [one_mul]
  exact ⟨H 0, H 1, H 2, H 3⟩

end
end Theory.MomentSharp
end

/- math/MomentSharpPlane.lean -/
section
/-!
# No universal tolerance for two-variable ratio readings

In one variable `MomentApproximation.two` and `three_fifths` give universal constants for ratio
readings of log-convex tables. This module shows that nothing of the kind survives in two
variables, for the data of sketch 3 in `ads_cft_handoff.md`.

Take the probe points `v₀ = 0` and `vᵢ = (i, 1)` for `1 ≤ i ≤ n` (`vec`), and the data
`F(v) = exp (T ‖v‖)` with the Euclidean length `‖v‖ = √(v₁² + v₂²)` (`data`, `length`). The
readings are `F(vᵢ + vⱼ)/F(vⱼ)` for `1 ≤ i ≤ n` and `0 ≤ j ≤ n` (`reading`; `j = 0` gives
`F(vᵢ)/F(0)`). A fit (`Fits δ T n a x y g`) uses moments of finitely many atoms with weights
`aₖ ≥ 0` at points `(xₖ, yₖ)` of the open positive quadrant,
`L(v) = ∑ₖ aₖ xₖ^{v₁} yₖ^{v₂}` (`moment`), and one real gain `gᵢ` for each `i`, shared by all
`j`, and asks `(1-δ) F(vᵢ+vⱼ)/F(vⱼ) ≤ gᵢ L(vᵢ+vⱼ)/L(vⱼ) ≤ (1+δ) F(vᵢ+vⱼ)/F(vⱼ)` for every pair.

`no_universal`: for every `δ < 1` there are `n` and `T > 0` such that no such fit exists, whatever
the number of atoms and the gains.

Proof (sketch 3). Removing the gain between `j = 0` and `j` bounds
`Gᵢⱼ = L(0) L(vᵢ+vⱼ)/(L(vᵢ) L(vⱼ))` by `w e^{T dᵢⱼ}`, with `w = (1+δ)/(1-δ)` and
`dᵢⱼ = ‖vᵢ+vⱼ‖ - ‖vᵢ‖ - ‖vⱼ‖` (`cross_ratio`). Here `dᵢᵢ = 0` and `dᵢⱼ < 0` for `i ≠ j`, since
`vᵢ, vⱼ` are not parallel (`defect_neg`). For moments, `∑ᵢⱼ Gᵢⱼ ≥ n²` (`gram`): the matrix
`G` minus the all-ones matrix is a covariance matrix; the Lean proof is the Cauchy–Schwarz
inequality `(∑ₖ aₖ Zₖ)² ≤ (∑ₖ aₖ)(∑ₖ aₖ Zₖ²)` with `Zₖ = ∑ᵢ xₖ^{vᵢ₁} yₖ^{vᵢ₂} / L(vᵢ)`. Taking
`n > w` and `T` large makes `∑ᵢⱼ w e^{T dᵢⱼ} < n²`.

What the data do satisfy (`data_pos`, `log_data_convex`, `line_slopes`): `F` is positive and
`log F = T ‖·‖` is convex on the plane for `T ≥ 0`; hence along every line `t ↦ p + t d`, at any
strictly increasing orders, the values satisfy the one-variable hypothesis `OrderedSlopes` of
`MomentApproximation.two`, so `two` applies to the values on each line separately. The
case `δ = 0` of `no_universal`, with all gains `1`, shows that for suitable `n` and `T` the data
are not moments of finitely many atoms at these probe points. The module says nothing about fits
that use more than one gain per `i`, other probe points, or measures with infinitely many atoms.
-/
namespace Theory.MomentSharp
noncomputable section
set_option autoImplicit false

open Real Finset Filter Topology
open MomentApproximation (OrderedSlopes)

universe u

/-- The Euclidean length on the plane `ℝ × ℝ` (Mathlib's norm on `ℝ × ℝ` is the sup norm). -/
def length (v : ℝ × ℝ) : ℝ := √(v.1 ^ 2 + v.2 ^ 2)

/-- The data `F(v) = exp (T ‖v‖)`, with the Euclidean length. -/
def data (T : ℝ) (v : ℝ × ℝ) : ℝ := exp (T * length v)

/-- The probe points: `vec 0 = 0` and `vec i = (i, 1)` for `i ≥ 1`. -/
def vec (i : ℕ) : ℝ × ℝ := if i = 0 then 0 else ((i : ℝ), 1)

/-- Moments of finitely many atoms in the open positive quadrant: weights `a k` at the points
`(x k, y k)`, at the two-variable order `v`. -/
def moment {κ : Type*} [Fintype κ] (a x y : κ → ℝ) (v : ℝ × ℝ) : ℝ :=
  ∑ k, a k * (x k ^ v.1 * y k ^ v.2)

/-- The true reading `F(vᵢ + vⱼ) / F(vⱼ)`. -/
def reading (T : ℝ) (i j : ℕ) : ℝ := data T (vec i + vec j) / data T (vec j)

/-- A fit of all readings `F(vᵢ + vⱼ)/F(vⱼ)`, `1 ≤ i ≤ n`, `0 ≤ j ≤ n`, by moments of atoms,
with one gain `g i` for each `i` (shared by all `j`) and relative error `δ`. -/
def Fits (δ T : ℝ) (n : ℕ) {κ : Type*} [Fintype κ] (a x y : κ → ℝ) (g : ℕ → ℝ) : Prop :=
  ∀ i ∈ Icc 1 n, ∀ j ∈ range (n + 1),
    (1 - δ) * reading T i j ≤ g i * (moment a x y (vec i + vec j) / moment a x y (vec j)) ∧
      g i * (moment a x y (vec i + vec j) / moment a x y (vec j)) ≤ (1 + δ) * reading T i j

/-- The exponent `‖vᵢ + vⱼ‖ - ‖vᵢ‖ - ‖vⱼ‖` of the gain-free ratio of readings. -/
def defect (i j : ℕ) : ℝ := length (vec i + vec j) - length (vec i) - length (vec j)

/-! ### The Euclidean length -/

theorem length_zero : length 0 = 0 := by
  simp [length]

theorem length_add_le (u w : ℝ × ℝ) : length (u + w) ≤ length u + length w := by
  unfold length
  rw [Prod.fst_add, Prod.snd_add, sqrt_le_left (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))]
  have su := sq_sqrt (show (0:ℝ) ≤ u.1 ^ 2 + u.2 ^ 2 by positivity)
  have sw := sq_sqrt (show (0:ℝ) ≤ w.1 ^ 2 + w.2 ^ 2 by positivity)
  have cs : u.1 * w.1 + u.2 * w.2 ≤ √(u.1 ^ 2 + u.2 ^ 2) * √(w.1 ^ 2 + w.2 ^ 2) := by
    rw [← sqrt_mul (show (0:ℝ) ≤ u.1 ^ 2 + u.2 ^ 2 by positivity)]
    exact le_sqrt_of_sq_le (by nlinarith [sq_nonneg (u.1 * w.2 - u.2 * w.1)])
  nlinarith [cs, su, sw]

/-- The strict triangle inequality for non-parallel vectors. -/
theorem length_add_lt {u w : ℝ × ℝ} (h : u.1 * w.2 ≠ u.2 * w.1) :
    length (u + w) < length u + length w := by
  have hs : 0 < (u.1 * w.2 - u.2 * w.1) ^ 2 := sq_pos_iff.mpr (sub_ne_zero.mpr h)
  unfold length
  rw [Prod.fst_add, Prod.snd_add]
  have su := sq_sqrt (show (0:ℝ) ≤ u.1 ^ 2 + u.2 ^ 2 by positivity)
  have sw := sq_sqrt (show (0:ℝ) ≤ w.1 ^ 2 + w.2 ^ 2 by positivity)
  have st := sq_sqrt (show (0:ℝ) ≤ (u.1 + w.1) ^ 2 + (u.2 + w.2) ^ 2 by positivity)
  have cs : u.1 * w.1 + u.2 * w.2 < √(u.1 ^ 2 + u.2 ^ 2) * √(w.1 ^ 2 + w.2 ^ 2) := by
    rw [← sqrt_mul (show (0:ℝ) ≤ u.1 ^ 2 + u.2 ^ 2 by positivity)]
    exact lt_sqrt_of_sq_lt (by nlinarith)
  refine lt_of_pow_lt_pow_left₀ 2 (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) ?_
  nlinarith [cs, su, sw, st]

theorem length_double (v : ℝ × ℝ) : length (v + v) = 2 * length v := by
  unfold length
  rw [Prod.fst_add, Prod.snd_add,
    show (v.1 + v.1) ^ 2 + (v.2 + v.2) ^ 2 = 2 ^ 2 * (v.1 ^ 2 + v.2 ^ 2) by ring,
    sqrt_mul (show (0:ℝ) ≤ 2 ^ 2 by norm_num), sqrt_sq (show (0:ℝ) ≤ 2 by norm_num)]

theorem length_smul (c : ℝ) (v : ℝ × ℝ) : length (c • v) = |c| * length v := by
  unfold length
  rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul,
    show (c * v.1) ^ 2 + (c * v.2) ^ 2 = c ^ 2 * (v.1 ^ 2 + v.2 ^ 2) by ring,
    sqrt_mul (sq_nonneg c), sqrt_sq_eq_abs]

theorem length_convex : ConvexOn ℝ Set.univ length := by
  refine ⟨convex_univ, fun u _ w _ a b ha hb _ => ?_⟩
  calc length (a • u + b • w) ≤ length (a • u) + length (b • w) := length_add_le _ _
    _ = a • length u + b • length w := by
      rw [length_smul, length_smul, abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul,
        smul_eq_mul]

/-! ### What the data satisfy -/

theorem data_pos (T : ℝ) (v : ℝ × ℝ) : 0 < data T v := exp_pos _

/-- `log F = T ‖·‖` is convex on the plane for `T ≥ 0`. -/
theorem log_data_convex {T : ℝ} (hT : 0 ≤ T) :
    ConvexOn ℝ Set.univ (fun v => log (data T v)) := by
  have h : (fun v => log (data T v)) = fun v => T • length v := by
    funext v
    rw [data, log_exp, smul_eq_mul]
  rw [h]
  exact length_convex.smul hT

/-- Along every line `t ↦ p + t d`, the logarithm of the data is convex in `t`. -/
theorem line_convex {T : ℝ} (hT : 0 ≤ T) (p d : ℝ × ℝ) :
    ConvexOn ℝ Set.univ (fun t : ℝ => log (data T (p + t • d))) := by
  refine ⟨convex_univ, fun t _ r _ a b ha hb hab => ?_⟩
  have h := (log_data_convex hT).2 (Set.mem_univ (p + t • d)) (Set.mem_univ (p + r • d))
    ha hb hab
  obtain rfl : b = 1 - a := by linarith
  have e : p + (a • t + (1 - a) • r) • d = a • (p + t • d) + (1 - a) • (p + r • d) := by
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      ring
  show log (data T (p + (a • t + (1 - a) • r) • d)) ≤
    a • log (data T (p + t • d)) + (1 - a) • log (data T (p + r • d))
  rw [e]
  exact h

/-- **The one-variable hypothesis holds on every line.** At any strictly increasing orders `s`,
the values `F(p + sᵢ d)` satisfy `OrderedSlopes`, the hypothesis of `MomentApproximation.two`. -/
theorem line_slopes {T : ℝ} (hT : 0 ≤ T) (p d : ℝ × ℝ) {ι : Type*} [LinearOrder ι] [Fintype ι]
    {s : ι → ℝ} (hs : StrictMono s) :
    OrderedSlopes s (fun i => log (data T (p + s i • d))) := by
  intro i j k hij hjk
  exact (line_convex hT p d).slope_mono_adjacent (Set.mem_univ _) (Set.mem_univ _) (hs hij)
    (hs hjk)

/-! ### The probe points -/

theorem vec_zero : vec 0 = 0 := if_pos rfl

theorem vec_ne {i : ℕ} (hi : i ≠ 0) : vec i = ((i : ℝ), 1) := if_neg hi

theorem defect_self (i : ℕ) : defect i i = 0 := by
  rw [defect, length_double]
  ring

theorem defect_neg {i j : ℕ} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) : defect i j < 0 := by
  have h := length_add_lt (u := vec i) (w := vec j) (by
    rw [vec_ne hi, vec_ne hj]
    simpa using hij)
  unfold defect
  linarith

theorem reading_pos (T : ℝ) (i j : ℕ) : 0 < reading T i j :=
  div_pos (data_pos _ _) (data_pos _ _)

/-- The gain-free ratio of two readings with the same `i`. -/
theorem reading_ratio (T : ℝ) (i j : ℕ) :
    reading T i j / reading T i 0 = exp (T * defect i j) := by
  unfold reading data defect
  rw [vec_zero, add_zero, length_zero, mul_zero, exp_zero, div_one, ← exp_sub, ← exp_sub]
  congr 1
  ring

/-! ### Moments in two variables -/

section moments

variable {κ : Type*} [Fintype κ] {a x y : κ → ℝ}

theorem moment_zero (a x y : κ → ℝ) : moment a x y 0 = ∑ k, a k := by
  simp [moment]

theorem moment_nonneg (ha : ∀ k, 0 ≤ a k) (hx : ∀ k, 0 < x k) (hy : ∀ k, 0 < y k)
    (v : ℝ × ℝ) : 0 ≤ moment a x y v :=
  sum_nonneg fun k _ =>
    mul_nonneg (ha k) (mul_pos (rpow_pos_of_pos (hx k) _) (rpow_pos_of_pos (hy k) _)).le

theorem moment_pos (ha : ∀ k, 0 ≤ a k) (hx : ∀ k, 0 < x k) (hy : ∀ k, 0 < y k)
    (h : 0 < moment a x y 0) (v : ℝ × ℝ) : 0 < moment a x y v := by
  rw [moment_zero] at h
  obtain ⟨k, -, hk⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => (0:ℝ)) (g := a)
    (by simpa using h)
  unfold moment
  exact lt_of_lt_of_le (mul_pos hk (mul_pos (rpow_pos_of_pos (hx k) _) (rpow_pos_of_pos (hy k) _)))
    (single_le_sum (f := fun j => a j * (x j ^ v.1 * y j ^ v.2))
      (fun j _ => mul_nonneg (ha j)
        (mul_pos (rpow_pos_of_pos (hx j) _) (rpow_pos_of_pos (hy j) _)).le) (mem_univ k))

theorem moment_add (hx : ∀ k, 0 < x k) (hy : ∀ k, 0 < y k) (u w : ℝ × ℝ) :
    moment a x y (u + w) =
      ∑ k, a k * ((x k ^ u.1 * y k ^ u.2) * (x k ^ w.1 * y k ^ w.2)) := by
  unfold moment
  refine sum_congr rfl fun k _ => ?_
  rw [Prod.fst_add, Prod.snd_add, rpow_add (hx k), rpow_add (hy k)]
  ring

end moments

/-- The Cauchy–Schwarz step behind `gram`, for weights `a k ≥ 0` and features `P k i`:
with `L i = ∑ₖ aₖ Pₖᵢ > 0`, `m = ∑ₖ aₖ` and `N i j = ∑ₖ aₖ Pₖᵢ Pₖⱼ`, the sum of
`m N i j / (L i L j)` over `i, j ∈ s` is at least `(#s)²`. -/
theorem gram_abstract {κ ι : Type*} [Fintype κ] (s : Finset ι) (a : κ → ℝ) (P : κ → ι → ℝ)
    (m : ℝ) (L : ι → ℝ) (N : ι → ι → ℝ) (ha : ∀ k, 0 ≤ a k) (hm : m = ∑ k, a k)
    (hL : ∀ i ∈ s, L i = ∑ k, a k * P k i) (hL0 : ∀ i ∈ s, 0 < L i)
    (hN : ∀ i ∈ s, ∀ j ∈ s, N i j = ∑ k, a k * (P k i * P k j)) :
    (s.card : ℝ) ^ 2 ≤ ∑ i ∈ s, ∑ j ∈ s, m * N i j / (L i * L j) := by
  have one : ∑ k, a k * ∑ i ∈ s, P k i / L i = s.card := by
    calc ∑ k, a k * ∑ i ∈ s, P k i / L i = ∑ k, ∑ i ∈ s, a k * P k i / L i := by
          refine sum_congr rfl fun k _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun i _ => ?_
          ring
      _ = ∑ i ∈ s, ∑ k, a k * P k i / L i := sum_comm
      _ = ∑ i ∈ s, (1 : ℝ) := by
          refine sum_congr rfl fun i hi => ?_
          rw [← sum_div, ← hL i hi, div_self (hL0 i hi).ne']
      _ = s.card := by rw [sum_const, nsmul_eq_mul, mul_one]
  have two : ∑ i ∈ s, ∑ j ∈ s, m * N i j / (L i * L j) =
      m * ∑ k, a k * (∑ i ∈ s, P k i / L i) ^ 2 := by
    calc ∑ i ∈ s, ∑ j ∈ s, m * N i j / (L i * L j)
        = m * ∑ i ∈ s, ∑ j ∈ s, ∑ k, a k * ((P k i / L i) * (P k j / L j)) := by
          rw [mul_sum]
          refine sum_congr rfl fun i hi => ?_
          rw [mul_sum]
          refine sum_congr rfl fun j hj => ?_
          rw [hN i hi j hj, mul_div_assoc, sum_div]
          congr 1
          refine sum_congr rfl fun k _ => ?_
          ring
      _ = m * ∑ k, ∑ i ∈ s, ∑ j ∈ s, a k * ((P k i / L i) * (P k j / L j)) := by
          congr 1
          calc ∑ i ∈ s, ∑ j ∈ s, ∑ k, a k * ((P k i / L i) * (P k j / L j))
              = ∑ i ∈ s, ∑ k, ∑ j ∈ s, a k * ((P k i / L i) * (P k j / L j)) :=
                sum_congr rfl fun i _ => sum_comm
            _ = ∑ k, ∑ i ∈ s, ∑ j ∈ s, a k * ((P k i / L i) * (P k j / L j)) := sum_comm
      _ = m * ∑ k, a k * (∑ i ∈ s, P k i / L i) ^ 2 := by
          congr 1
          refine sum_congr rfl fun k _ => ?_
          rw [sq, sum_mul_sum, mul_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum]
  rw [two, ← one, hm]
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun k _ => ha k)
    (fun k _ => mul_nonneg (ha k) (sq_nonneg _)) (fun k _ => le_of_eq (by ring))

/-- **Moment matrices dominate the all-ones matrix in total.** For moments of finitely many
atoms with `L(0) > 0` and any finite family of orders `u i`,
`∑ᵢⱼ L(0) L(uᵢ + uⱼ) / (L(uᵢ) L(uⱼ)) ≥ (#s)²`. -/
theorem gram {κ ι : Type*} [Fintype κ] {a x y : κ → ℝ} (s : Finset ι) (u : ι → ℝ × ℝ)
    (ha : ∀ k, 0 ≤ a k) (hx : ∀ k, 0 < x k) (hy : ∀ k, 0 < y k) (h0 : 0 < moment a x y 0) :
    (s.card : ℝ) ^ 2 ≤ ∑ i ∈ s, ∑ j ∈ s,
      moment a x y 0 * moment a x y (u i + u j) / (moment a x y (u i) * moment a x y (u j)) :=
  gram_abstract s a (fun k i => x k ^ (u i).1 * y k ^ (u i).2) _ (fun i => moment a x y (u i))
    (fun i j => moment a x y (u i + u j)) ha (moment_zero a x y) (fun _ _ => rfl)
    (fun i _ => moment_pos ha hx hy h0 (u i)) (fun i _ j _ => moment_add hx hy (u i) (u j))

/-- Removing the gain between the readings `(i, 0)` and `(i, j)`. -/
theorem cross_ratio {δ P Q m Li Lj Lij g : ℝ} (hδ : δ < 1) (hP : 0 < P) (hm : 0 < m)
    (hi : 0 < Li) (hj : 0 < Lj) (hij : 0 ≤ Lij) (lo : (1 - δ) * P ≤ g * (Li / m))
    (up : g * (Lij / Lj) ≤ (1 + δ) * Q) :
    m * Lij / (Li * Lj) ≤ (1 + δ) / (1 - δ) * (Q / P) := by
  have c := gain_cross (div_pos hi hm).le (div_nonneg hij hj.le) lo up
  have hK : 0 < (1 - δ) * P := mul_pos (by linarith) hP
  have hA : Lij / Lj ≤ (1 + δ) * Q * (Li / m) / ((1 - δ) * P) := by
    rw [le_div_iff₀ hK]
    linarith [c]
  have one : Li / m * (m / Li) = 1 := by
    rw [div_mul_div_comm, mul_comm Li m, div_self (mul_pos hm hi).ne']
  calc m * Lij / (Li * Lj) = Lij / Lj * (m / Li) := by ring
    _ ≤ (1 + δ) * Q * (Li / m) / ((1 - δ) * P) * (m / Li) :=
        mul_le_mul_of_nonneg_right hA (div_pos hm hi).le
    _ = (1 + δ) * Q / ((1 - δ) * P) * (Li / m * (m / Li)) := by ring
    _ = (1 + δ) / (1 - δ) * (Q / P) := by
        rw [one, mul_one, div_mul_div_comm]

/-- **No universal tolerance in two variables.** For every `δ < 1` there are `n` and `T > 0`
such that the readings `F(vᵢ + vⱼ)/F(vⱼ)` (`1 ≤ i ≤ n`, `0 ≤ j ≤ n`) of `F(v) = exp (T ‖v‖)`
at `vᵢ = (i, 1)`, `v₀ = 0` admit no fit by moments of finitely many atoms in the positive
quadrant with one gain per `i` and relative error `δ`. -/
theorem no_universal {δ : ℝ} (hδ : δ < 1) :
    ∃ (n : ℕ) (T : ℝ), 0 < T ∧ ∀ (κ : Type u) [Fintype κ] (a x y : κ → ℝ) (g : ℕ → ℝ),
      (∀ k, 0 ≤ a k) → (∀ k, 0 < x k) → (∀ k, 0 < y k) → ¬ Fits δ T n a x y g := by
  have hd : 0 < 1 - δ := by linarith
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (1 + δ) / (1 - δ) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊w⌋₊ + 1 := ⟨_, rfl⟩
  have hnw : w < n := by
    rw [hn, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one w
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have lim : Tendsto (fun T : ℝ => ∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 n, w * exp (T * defect i j))
      atTop (𝓝 (∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 n, if i = j then w else 0)) := by
    refine tendsto_finsetSum _ fun i hi => tendsto_finsetSum _ fun j hj => ?_
    by_cases hij : i = j
    · rw [if_pos hij, hij, defect_self]
      simp only [mul_zero, exp_zero, mul_one]
      exact tendsto_const_nhds
    · rw [if_neg hij]
      have hi0 : i ≠ 0 := by
        have := (mem_Icc.mp hi).1
        omega
      have hj0 : j ≠ 0 := by
        have := (mem_Icc.mp hj).1
        omega
      have h1 : Tendsto (fun T : ℝ => T * defect i j) atTop atBot :=
        tendsto_id.atTop_mul_const_of_neg (defect_neg hi0 hj0 hij)
      have h2 := (tendsto_exp_atBot.comp h1).const_mul w
      rw [mul_zero] at h2
      exact h2
  have sumeq : (∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 n, if i = j then w else 0) = n * w := by
    calc (∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 n, if i = j then w else 0) = ∑ i ∈ Icc 1 n, w :=
          sum_congr rfl fun i hi => by rw [sum_ite_eq, if_pos hi]
      _ = n * w := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  rw [sumeq] at lim
  have hlt : (n : ℝ) * w < (n : ℝ) ^ 2 := by
    rw [sq]
    exact mul_lt_mul_of_pos_left hnw hn0
  obtain ⟨T, hE, hT⟩ := ((lim.eventually (gt_mem_nhds hlt)).and (eventually_gt_atTop 0)).exists
  have hE' : ∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 n, w * exp (T * defect i j) < (n : ℝ) ^ 2 := hE
  refine ⟨n, T, hT, ?_⟩
  intro κ _ a x y g ha hx hy hfit
  have h1n : 1 ∈ Icc 1 n := mem_Icc.mpr ⟨le_rfl, hn1⟩
  have h0r : 0 ∈ range (n + 1) := mem_range.mpr (Nat.succ_pos n)
  have h0 : 0 < moment a x y 0 := by
    rcases (moment_nonneg ha hx hy 0).lt_or_eq with h | h
    · exact h
    · exfalso
      have k := (hfit 1 h1n 0 h0r).1
      rw [vec_zero, add_zero, ← h, div_zero, mul_zero] at k
      have : 0 < (1 - δ) * reading T 1 0 := mul_pos hd (reading_pos T 1 0)
      linarith
  have key : ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n,
      moment a x y 0 * moment a x y (vec i + vec j) /
        (moment a x y (vec i) * moment a x y (vec j)) ≤ w * exp (T * defect i j) := by
    intro i hi j hj
    have hj' : j ∈ range (n + 1) := mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hj).2)
    have lo := (hfit i hi 0 h0r).1
    have up := (hfit i hi j hj').2
    rw [vec_zero, add_zero] at lo
    have k := cross_ratio hδ (reading_pos T i 0) h0
      (moment_pos ha hx hy h0 (vec i)) (moment_pos ha hx hy h0 (vec j))
      (moment_nonneg ha hx hy _) lo up
    rwa [reading_ratio, ← hw] at k
  have lower := gram (Icc 1 n) vec ha hx hy h0
  rw [Nat.card_Icc, Nat.add_sub_cancel] at lower
  have upper : ∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 n, moment a x y 0 * moment a x y (vec i + vec j) /
      (moment a x y (vec i) * moment a x y (vec j)) ≤
      ∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 n, w * exp (T * defect i j) :=
    sum_le_sum fun i hi => sum_le_sum fun j hj => key i hi j hj
  linarith

end
end Theory.MomentSharp
end

/- Named claims in the paper. -/
#check Theory.MomentSharp.two_optimal
#check Theory.MomentSharp.factor_iff
#check Theory.MomentSharp.ratio_readings
#check Theory.MomentSharp.universal_iff
#check Theory.MomentSharp.line_slopes
#check Theory.MomentSharp.no_universal

#print axioms Theory.MomentSharp.two_optimal
#print axioms Theory.MomentSharp.factor_iff
#print axioms Theory.MomentSharp.ratio_readings
#print axioms Theory.MomentSharp.universal_iff
#print axioms Theory.MomentSharp.line_slopes
#print axioms Theory.MomentSharp.no_universal
