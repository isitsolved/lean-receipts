import Localisation_II_Volterra_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

/-!
# Uniform approximation of the continuum endpoint transform

The energy interval is contained in [-B,B]. The degree and error depend
only on the radius, the time, B and the potential bound M. The quantitative
part needs no hypothesis on an energy measure.
-/

namespace LocalisationII

def endpoint (s : ℝ → ℝ → ℂ) (R : ℝ) (v : ℝ → ℂ) (E : ℝ) : ℂ :=
  ∫ x in Icc 0 R, s E x * v x

/-- Restriction to [0,R] is equivalent to extending the test by zero. -/
def UnitSegment (R : ℝ) (v : ℝ → ℂ) : Prop :=
  MemLp v 2 (volume.restrict (Icc 0 R)) ∧ (∫ x in Icc 0 R, ‖v x‖^2) ≤ 1

def continuumBall (s : ℝ → ℝ → ℂ) (R : ℝ) : Set (ℝ → ℂ) :=
  {b | ∃ v, UnitSegment R v ∧ b = endpoint s R v}

variable {U : ℝ → ℝ} {M R B : ℝ} {s : ℝ → ℝ → ℂ} {v : ℝ → ℂ}

theorem segment_L1 (hv : UnitSegment R v) (hR : 0 ≤ R) :
    (∫ x in Icc 0 R, ‖v x‖) ≤ R + 1 := by
  have hi : Integrable (fun _ => (1:ℝ)) (volume.restrict (Icc 0 R)) := integrable_const 1
  have hj := square_int hv.1
  calc
    _ ≤ ∫ x in Icc 0 R, 1 + ‖v x‖^2 := by
      apply integral_mono (hv.1.integrable (by norm_num)).norm (hi.add hj)
      intro x
      change ‖v x‖ ≤ 1 + ‖v x‖^2
      nlinarith [sq_nonneg (‖v x‖ - 1)]
    _ ≤ R + 1 := by
      rw [integral_add hi hj, setIntegral_const, Real.volume_real_Icc, sub_zero,
        max_eq_left hR, smul_eq_mul, mul_one]
      exact add_le_add le_rfl hv.2

theorem segment_mul_int (hv : UnitSegment R v) {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 R)) :
    IntegrableOn (fun x => f x * v x) (Icc 0 R) :=
  IntegrableOn.continuousOn_mul hf (hv.1.integrable (by norm_num)) isCompact_Icc

theorem integrated_pic_poly (hU : Potential U M) (hv : UnitSegment R v) (n : ℕ) :
    ∃ p : ℂ[X], p.natDegree ≤ n ∧ endpoint (pic U n) R v = val p := by
  let F := fun E x => pic U n E x * v x
  have hi : ∀ E, Integrable (F E) (volume.restrict (Icc 0 R)) :=
    fun E => segment_mul_int hv (pic_cont hU n E R)
  have hp : ∀ᵐ x ∂volume.restrict (Icc 0 R), ∃ q : ℂ[X], q.natDegree ≤ n ∧
      ∀ E, F E x = val q E := by
    apply Eventually.of_forall
    intro x
    obtain ⟨q, hd, he⟩ := pic_poly hU n x
    refine ⟨q*C (v x), natDegree_mul_le.trans ?_, ?_⟩
    · rw [natDegree_C, add_zero]; exact hd
    · intro E
      simp only [F, he E, val, eval_mul, eval_C]
  obtain ⟨q, hd, he⟩ := integrate_polynomials F hi hp
  exact ⟨q, hd, funext he⟩

theorem endpoint_error (hU : Potential U M) (hs : Dirichlet U s)
    (hv : UnitSegment R v) (hR : 0 ≤ R) (hB : 0 < B)
    {E : ℝ} (hE : |E| ≤ B) (n : ℕ) :
    ‖endpoint s R v E - endpoint (pic U n) R v E‖ ≤
      2 * (1/2:ℝ)^n * Real.exp ((rate (M+B)+1)*R) := by
  let c := rate (M+B)
  have hc : 0 ≤ c := by
    have := hU.nonneg
    unfold c rate
    positivity
  let d := 2 * (1/2:ℝ)^n * Real.exp (c*R)
  have hd : 0 ≤ d := by unfold d; positivity
  have hi := (hv.1.integrable (by norm_num)).norm.const_mul d
  unfold endpoint
  rw [← integral_sub (segment_mul_int hv (hs.cont E R))
    (segment_mul_int hv (pic_cont hU n E R))]
  refine (norm_integral_le_of_norm_le hi ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [← sub_mul, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (pic_error hU hs hB hE n hx.1).trans
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hx.2 hc)) (by positivity)
  · rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left ((segment_L1 hv hR).trans (Real.add_one_le_exp R)) hd).trans
    unfold d c
    rw [add_mul, one_mul, Real.exp_add, mul_assoc]

def cost (M B : ℝ) : ℝ := (rate (M+B)+1) / Real.log 2

def budget (M B R t : ℝ) : ℕ := ⌈cost M B * R + Real.sqrt |t|⌉₊

def tolerance (t : ℝ) : ℝ := 2 * Real.exp (-Real.log 2 * Real.sqrt |t|)

theorem budget_small (hM : 0 ≤ M) (hB : 0 < B) {R : ℝ → ℝ} (hR : ∀ t, 0 ≤ R t)
    (hr : Tendsto (fun t => R t / |t|) (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun t => (budget M B (R t) t : ℝ) / |t|) (cocompact ℝ) (𝓝 0) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 ≤ cost M B := by unfold cost rate; positivity
  have hs : Tendsto (fun t => Real.sqrt |t| / |t|) (cocompact ℝ) (𝓝 0) := by
    simp only [Real.sqrt_div_self]
    exact (Real.tendsto_sqrt_atTop.comp abs_time).inv_tendsto_atTop
  have hu : Tendsto (fun t => (cost M B * R t + Real.sqrt |t| + 1)/|t|)
      (cocompact ℝ) (𝓝 0) := by
    simp only [add_div, mul_div_assoc]
    simpa only [mul_zero, add_zero] using
      ((hr.const_mul (cost M B)).add hs).add ((tendsto_const_nhds (x := 1)).div_atTop abs_time)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => div_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
  intro t
  exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one
    (add_nonneg (mul_nonneg hc (hR t)) (Real.sqrt_nonneg _))).le (abs_nonneg _)

theorem tolerance_zero : Tendsto tolerance (cocompact ℝ) (𝓝 0) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs := (Real.tendsto_sqrt_atTop.comp abs_time).const_mul_atTop_of_neg (neg_neg_of_pos hl)
  unfold tolerance
  simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hs).const_mul (2:ℝ)

theorem budget_error (M B R t : ℝ) :
    2 * (1/2:ℝ)^(budget M B R t) * Real.exp ((rate (M+B)+1)*R) ≤ tolerance t := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : cost M B * R + Real.sqrt |t| ≤ (budget M B R t : ℝ) := Nat.le_ceil _
  have h := mul_le_mul_of_nonneg_left he hl.le
  have hid : Real.log 2 * cost M B = rate (M+B)+1 := by unfold cost; field_simp
  rw [mul_add, ← mul_assoc, hid] at h
  have hexp : (1/2:ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  unfold tolerance
  rw [hexp, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
  nlinarith

/-- The quantitative endpoint approximation. No isometry is used here. -/
theorem continuum_approx (hU : Potential U M) (hs : Dirichlet U s)
    (hv : UnitSegment R v) (hR : 0 ≤ R) (hB : 0 < B) (t : ℝ) :
    ∃ p : ℂ[X], p.natDegree ≤ budget M B R t ∧
      ∀ E : ℝ, |E| ≤ B → ‖endpoint s R v E - val p E‖ ≤ tolerance t := by
  obtain ⟨p, hd, he⟩ := integrated_pic_poly hU hv (budget M B R t)
  refine ⟨p, hd, ?_⟩
  rw [← he]
  exact fun E hE => (endpoint_error hU hs hv hR hB hE _).trans (budget_error ..)

/-- Only the upper bound from the endpoint transform on the full measure
is needed. No polynomial approximation or time decay is part of this input. -/
def Bessel (s : ℝ → ℝ → ℂ) (μ : Measure ℝ) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∀ v, UnitSegment R v → eLpNorm (endpoint s R v) 2 μ ≤ 1

variable {μ ν : Measure ℝ}

theorem continuum_near (hU : Potential U M) (hs : Dirichlet U s)
    (hμ : Bessel s μ) (hν : ν ≤ μ) (hB : 0 < B) (hI : ∀ᵐ E ∂ν, |E| ≤ B)
    {R : ℝ} (hR : 0 ≤ R) (t : ℝ) (b : ℝ → ℂ) (hb : b ∈ continuumBall s R) :
    NearTests ν (budget M B R t) (tolerance t) b := by
  obtain ⟨v, hv, rfl⟩ := hb
  obtain ⟨p, hd, he⟩ := continuum_approx hU hs hv hR hB t
  exact ⟨(eLpNorm_mono_measure _ hν).trans (hμ R hR v hv), p, hd, hI.mono he⟩

theorem continuum_limit [IsFiniteMeasure ν] (hU : Potential U M) (hs : Dirichlet U s)
    (hμ : Bessel s μ) (hν : ν ≤ μ) (hB : 0 < B) (hI : ∀ᵐ E ∂ν, |E| ≤ B)
    (hac : ν ≪ volume) {h : ℝ → ℂ} (hh : MemLp h 2 ν)
    {R : ℝ → ℝ} (hR : ∀ t, 0 ≤ R t)
    (hr : Tendsto (fun t => R t / |t|) (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun t => envelope ν h t (continuumBall s (R t))) (cocompact ℝ) (𝓝 0) :=
  transfer_limit hac hh (budget_small hU.nonneg hB hR hr) tolerance_zero
    (fun t => continuumBall s (R t)) (fun t =>
      continuum_near hU hs hμ hν hB hI (hR t) t)

end LocalisationII
