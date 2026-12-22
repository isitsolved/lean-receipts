import Localisation_II_Transfer_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

/-!
# Dirichlet Volterra iteration at real energies

Each Picard iterate is polynomial in the energy. A single exponentially
weighted contraction estimate will give degree linear in the spatial radius
plus an error allowance. No differentiability of the potential is used.
-/

namespace LocalisationII

/-- An energy polynomial at each spatial point can be integrated coefficient
by coefficient. Interpolation at fixed real nodes avoids any measurability
assumption on the initial choice of polynomial witnesses. -/
theorem integrate_polynomials {m : ℕ} {ρ : Measure ℝ} (F : ℝ → ℝ → ℂ)
    (hi : ∀ E, Integrable (F E) ρ)
    (hp : ∀ᵐ y ∂ρ, ∃ q : ℂ[X], q.natDegree ≤ m ∧ ∀ E : ℝ, F E y = val q E) :
    ∃ p : ℂ[X], p.natDegree ≤ m ∧ ∀ E : ℝ, (∫ y, F E y ∂ρ) = val p E := by
  let S := Finset.range (m+1)
  let u : ℕ → ℂ := fun i => ↑i
  have hu : Set.InjOn u S := Nat.cast_injective.injOn
  let r := fun i : ℕ => ∫ y, F i y ∂ρ
  refine ⟨Lagrange.interpolate S u r, natDegree_le_iff_degree_le.mpr ?_, ?_⟩
  · simpa [S] using Lagrange.degree_interpolate_le r hu
  intro E
  let a := fun i => (Lagrange.basis S u i).eval (E : ℂ)
  have hsum : (∫ y, F E y ∂ρ) = ∫ y, ∑ i ∈ S, F i y * a i ∂ρ := by
    apply integral_congr_ae
    filter_upwards [hp] with y hy
    obtain ⟨q, hd, hq⟩ := hy
    have ht : q.degree < ↑S.card := (degree_le_of_natDegree_le hd).trans_lt
      (by
        have hs : m < S.card := by simp [S]
        exact_mod_cast hs)
    have hq' := Lagrange.eq_interpolate_of_eval_eq (s := S) (v := u) (fun i => F i y) hu ht
      (fun i _ => by simpa [u, val] using (hq i).symm)
    rw [hq E, val, hq', Lagrange.interpolate_apply, eval_finsetSum]
    simp only [eval_mul, eval_C, a]
  rw [hsum, integral_finsetSum S (fun i _ => (hi i).mul_const (a i)), val,
    Lagrange.interpolate_apply, eval_finsetSum]
  simp only [integral_mul_const, eval_mul, eval_C, r, a]

/-- On the positive half-line it suffices to bound a measurable representative. -/
structure Potential (U : ℝ → ℝ) (M : ℝ) : Prop where
  meas : Measurable U
  nonneg : 0 ≤ M
  bounded : ∀ y : ℝ, 0 ≤ y → |U y| ≤ M

def vol (U : ℝ → ℝ) (E : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y in Icc 0 x, ((x:ℂ) - y) * (((U y : ℂ) - E) * f y)

def pic (U : ℝ → ℝ) : ℕ → ℝ → ℝ → ℂ
  | 0, _, _ => 0
  | n+1, E, x => (x:ℂ) + vol U E (pic U n E) x

/-- Dirichlet solution with unit initial derivative, in integral form. -/
structure Dirichlet (U : ℝ → ℝ) (s : ℝ → ℝ → ℂ) : Prop where
  cont : ∀ E R, ContinuousOn (s E) (Icc 0 R)
  eqn : ∀ E x, 0 ≤ x → s E x = (x:ℂ) + vol U E (s E) x

variable {U : ℝ → ℝ} {M x R : ℝ} {f : ℝ → ℂ}

theorem potential_mul_int (hU : Potential U M) (E : ℝ)
    (hf : ContinuousOn f (Icc 0 R)) :
    IntegrableOn (fun y => ((U y : ℂ) - E) * f y) (Icc 0 R) := by
  have hm : Measurable (fun y => (U y : ℂ) - (E : ℂ)) :=
    (Complex.continuous_ofReal.measurable.comp hU.meas).sub measurable_const
  apply (hf.integrableOn_Icc (μ := volume)).integrable.bdd_mul (c := M + |E|)
    hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  apply (norm_sub_le ..).trans
  simp only [Complex.norm_real, Real.norm_eq_abs]
  exact add_le_add (hU.bounded y hy.1) le_rfl

theorem vol_int (hU : Potential U M) (E x : ℝ) (hf : ContinuousOn f (Icc 0 R)) :
    IntegrableOn (fun y => ((x:ℂ) - y) * (((U y : ℂ) - E) * f y)) (Icc 0 R) :=
  IntegrableOn.continuousOn_mul (by fun_prop) (potential_mul_int hU E hf) isCompact_Icc

theorem vol_cont (hU : Potential U M) (E : ℝ) (hf : ContinuousOn f (Icc 0 R)) :
    ContinuousOn (vol U E f) (Icc 0 R) := by
  let g := fun y => ((U y : ℂ) - E) * f y
  have hg : IntegrableOn g (Icc 0 R) := potential_mul_int hU E hf
  have hk : IntegrableOn (fun y : ℝ => (y:ℂ)*g y) (Icc 0 R) :=
    IntegrableOn.continuousOn_mul Complex.continuous_ofReal.continuousOn hg isCompact_Icc
  apply ((Complex.continuous_ofReal.continuousOn.mul
    (intervalIntegral.continuousOn_primitive_Icc hg)).sub
    (intervalIntegral.continuousOn_primitive_Icc hk)).congr
  intro z hz
  have hsub : Icc 0 z ⊆ Icc 0 R := Icc_subset_Icc_right hz.2
  change (∫ y in Icc 0 z, ((z:ℂ) - y) * g y) = _
  simp only [sub_mul, Pi.sub_apply, Pi.mul_apply]
  rw [integral_sub ((hg.mono_set hsub).integrable.const_mul (z:ℂ))
    (hk.mono_set hsub), integral_const_mul]

theorem pic_cont (hU : Potential U M) (n : ℕ) (E R : ℝ) :
    ContinuousOn (pic U n E) (Icc 0 R) := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih => exact Complex.continuous_ofReal.continuousOn.add (vol_cont hU E ih)

theorem pic_poly (hU : Potential U M) (n : ℕ) (x : ℝ) :
    ∃ p : ℂ[X], p.natDegree ≤ n ∧ ∀ E : ℝ, pic U n E x = val p E := by
  induction n generalizing x with
  | zero => exact ⟨0, by simp, fun E => by simp [pic, val]⟩
  | succ n ih =>
    let F := fun (E y : ℝ) => ((x:ℂ) - y) * (((U y:ℂ) - E) * pic U n E y)
    have hi : ∀ E, Integrable (F E) (volume.restrict (Icc 0 x)) :=
      fun E => vol_int hU E x (pic_cont hU n E x)
    have hp : ∀ᵐ y ∂volume.restrict (Icc 0 x), ∃ q : ℂ[X], q.natDegree ≤ n+1 ∧
        ∀ E : ℝ, F E y = val q E := by
      apply Eventually.of_forall
      intro y
      obtain ⟨p, hd, he⟩ := ih y
      refine ⟨C ((x:ℂ) - y) * ((C (U y:ℂ) - X) * p), ?_, ?_⟩
      · have h₁ := natDegree_sub_le (C (U y:ℂ)) X
        have h₂ := natDegree_mul_le (p := C (U y:ℂ) - X) (q := p)
        apply (natDegree_mul_le ..).trans
        simp only [natDegree_C, natDegree_X] at *
        omega
      · intro E
        simp only [F, he E, val, eval_mul, eval_C, eval_sub, eval_X]
    obtain ⟨q, hd, he⟩ := integrate_polynomials F hi hp
    refine ⟨C (x:ℂ) + q, (natDegree_add_le ..).trans (max_le (by simp) hd), ?_⟩
    intro E
    rw [pic, val, eval_add, eval_C]
    exact congrArg ((x:ℂ) + ·) (he E)

/-- In the norm weighted by exp(-rate A * x) the integral part costs at most 1/2. -/
def rate (A : ℝ) : ℝ := 1 + 2*A

theorem vol_half {E A d : ℝ} (hA : 0 < A) (hd : 0 ≤ d) (hx : 0 ≤ x)
    (hV : ∀ y ∈ Icc 0 x, |U y - E| ≤ A)
    (hf : ∀ y ∈ Icc 0 x, ‖f y‖ ≤ d * Real.exp (rate A * y)) :
    ‖vol U E f x‖ ≤ d / 2 * Real.exp (rate A * x) := by
  let c := Real.exp x * A * d
  have hc : 0 ≤ c := by unfold c; positivity
  have hi : IntegrableOn (fun y => c * Real.exp ((2*A)*y)) (Icc 0 x) :=
    Continuous.integrableOn_Icc (by fun_prop)
  have he : (∫ y in Icc 0 x, Real.exp ((2*A)*y)) =
      (2*A)⁻¹ * (Real.exp ((2*A)*x) - 1) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx,
      intervalIntegral.integral_comp_mul_left Real.exp (by positivity : 2*A ≠ 0),
      integral_exp, mul_zero, Real.exp_zero, smul_eq_mul]
  unfold vol
  refine (norm_integral_le_of_norm_le hi ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [norm_mul, norm_mul, ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hy.2)]
    have hxy : x-y ≤ Real.exp (x-y) := by linarith [Real.add_one_le_exp (x-y)]
    calc
      _ ≤ Real.exp (x-y) * (A * (d * Real.exp (rate A * y))) :=
        mul_le_mul hxy (mul_le_mul (hV y hy) (hf y hy) (norm_nonneg _) hA.le)
          (by positivity) (by positivity)
      _ = c * Real.exp (2*A*y) := by
        unfold c rate
        rw [show (1+2*A)*y = y+2*A*y by ring, Real.exp_add,
          show Real.exp x = Real.exp (x-y) * Real.exp y by rw [← Real.exp_add]; ring_nf]
        ring
  · rw [integral_const_mul, he]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sub_le_self _ zero_le_one) (by positivity : 0 ≤ (2*A)⁻¹)) hc).trans
    unfold c rate
    rw [add_mul, one_mul, Real.exp_add]
    exact le_of_eq (by field_simp)

theorem sol_bound {s : ℝ → ℝ → ℂ} (hs : Dirichlet U s)
    {E A : ℝ} (hA : 0 < A) (hx : 0 ≤ x) (hV : ∀ y ∈ Icc 0 x, |U y - E| ≤ A) :
    ‖s E x‖ ≤ 2 * Real.exp (rate A*x) := by
  let g := fun y => ‖s E y‖ / Real.exp (rate A*y)
  have hg : ContinuousOn g (Icc 0 x) :=
    (hs.cont E x).norm.div (by fun_prop) (fun _ _ => (Real.exp_pos _).ne')
  obtain ⟨z, hz, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx, le_rfl⟩ hg
  have hmax : ∀ y ∈ Icc 0 x, g y ≤ g z := fun _ hy => hm hy
  have hd : 0 ≤ g z := by unfold g; positivity
  have hv : ‖vol U E (s E) z‖ ≤ g z / 2 * Real.exp (rate A*z) := by
    apply vol_half hA hd hz.1
    · exact fun y hy => hV y ⟨hy.1, hy.2.trans hz.2⟩
    · exact fun y hy => (div_le_iff₀ (Real.exp_pos _)).mp
        (hmax y ⟨hy.1, hy.2.trans hz.2⟩)
  have hz' : z ≤ Real.exp (rate A*z) := by
    apply (show z ≤ Real.exp z by linarith [Real.add_one_le_exp z]).trans
    rw [Real.exp_le_exp, rate, add_mul, one_mul]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) hz.1)
  have hineq : g z ≤ 1 + g z/2 := by
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    rw [hs.eqn E z hz.1, add_mul, one_mul]
    apply (norm_add_le _ _).trans
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz.1]
    exact add_le_add hz' hv
  exact (div_le_iff₀ (Real.exp_pos _)).mp
    ((hmax x ⟨hx, le_rfl⟩).trans (by linarith : g z ≤ 2))

theorem vol_sub (hU : Potential U M) (E : ℝ) {g : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 x)) (hg : ContinuousOn g (Icc 0 x)) :
    vol U E f x - vol U E g x = vol U E (f-g) x := by
  unfold vol
  rw [← integral_sub (vol_int hU E x hf) (vol_int hU E x hg)]
  simp only [Pi.sub_apply, mul_sub]

theorem pic_error (hU : Potential U M) {s : ℝ → ℝ → ℂ} (hs : Dirichlet U s)
    {B E : ℝ} (hB : 0 < B) (hE : |E| ≤ B) (n : ℕ) (hx : 0 ≤ x) :
    ‖s E x - pic U n E x‖ ≤ 2 * (1/2:ℝ)^n * Real.exp (rate (M+B)*x) := by
  have hA : 0 < M+B := add_pos_of_nonneg_of_pos hU.nonneg hB
  have hV (a : ℝ) (y : ℝ) (hy : y ∈ Icc 0 a) : |U y - E| ≤ M+B :=
    (abs_sub _ _).trans (add_le_add (hU.bounded y hy.1) hE)
  induction n generalizing x with
  | zero =>
    rw [pic, sub_zero, pow_zero, mul_one]
    exact sol_bound hs hA hx (hV x)
  | succ n ih =>
    rw [hs.eqn E x hx, pic, add_sub_add_left_eq_sub,
      vol_sub hU E (hs.cont E x) (pic_cont hU n E x)]
    rw [show 2 * (1/2:ℝ)^(n+1) = 2 * (1/2:ℝ)^n / 2 by rw [pow_succ]; ring]
    exact vol_half hA (by positivity) hx (hV x) (fun y hy => ih hy.1)

end LocalisationII
