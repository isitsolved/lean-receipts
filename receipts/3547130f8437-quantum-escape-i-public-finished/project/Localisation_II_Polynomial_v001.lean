import Localisation_II_Translation_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

/-!
# The polynomial-tests lemma for individual-time escape

The polynomial tests control spectral pairings in the proof of escape.
See `polynomial_tests` for the finite absolutely continuous
measure case and `polynomial_tests_interval` for the interval case.
-/

namespace LocalisationII

/-- An arbitrary time-dependent selector is equivalent to a uniform upper
estimate. Choose a violating test whenever there is one. -/
theorem uniform_of_selectors {ι β : Type*} {l : Filter ι}
    (R : ι → β → Prop) (b₀ : β) (h₀ : ∀ i, R i b₀) (F : ι → β → ℝ)
    (h : ∀ b : ι → β, (∀ i, R i (b i)) → Tendsto (fun i => F i (b i)) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in l, ∀ b, R i b → F i b < ε := by
  classical
  have ex (i : ι) : ∃ b, R i b ∧ ((∃ c, R i c ∧ ε ≤ F i c) → ε ≤ F i b) := by
    by_cases hi : ∃ c, R i c ∧ ε ≤ F i c
    · obtain ⟨b, hb, hbad⟩ := hi
      exact ⟨b, hb, fun _ => hbad⟩
    · exact ⟨b₀, h₀ i, fun he => (hi he).elim⟩
  choose b hb hbad using ex
  filter_upwards [(h b hb).eventually (gt_mem_nhds hε)] with i hi
  exact fun c hc => lt_of_not_ge fun he => (not_le.mpr hi) (hbad i ⟨c, hc, he⟩)

private theorem clip_diff {L : ℝ} (hL : 0 ≤ L) (u : ℝ) :
    (u - clip L u)^2 ≤ u^2 := by
  rw [sq_le_sq]
  unfold clip
  rcases le_total u (-L) with h | h
  · rw [max_eq_left ((min_le_left u L).trans h), abs_of_nonpos (by linarith : u - -L ≤ 0),
      abs_of_nonpos (by linarith : u ≤ 0)]
    linarith
  rw [max_eq_right (le_min h (by linarith))]
  rcases le_total u L with h' | h'
  · simp [min_eq_left h']
  · rw [min_eq_right h', abs_of_nonneg (sub_nonneg.mpr h'), abs_of_nonneg (hL.trans h')]
    linarith

theorem cap_diff {L : ℝ} (hL : 0 ≤ L) (z : ℂ) : ‖z - cap L z‖ ≤ ‖z‖ := by
  suffices h : ‖z - cap L z‖^2 ≤ ‖z‖^2 by simpa only [abs_norm] using sq_le_sq.mp h
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, cap, ← sq]
  exact add_le_add (clip_diff hL _) (clip_diff hL _)

variable {μ : Measure ℝ} {h : ℝ → ℂ} {p : ℂ[X]}

theorem val_mem (hp : eLpNorm (val p) 2 μ ≤ 2) : MemLp (val p) 2 μ :=
  (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr (hp.trans_lt (by norm_num))

theorem square_int (hh : MemLp h 2 μ) : Integrable (fun x => ‖h x‖^2) μ := by
  have hh' : MemLp h (↑(2 : ℕ)) μ := by simpa using hh
  exact hh'.integrable_norm_pow (by decide)

theorem val_radius (hp : eLpNorm (val p) 2 μ ≤ 2) :
    Real.sqrt (∫ x, ‖val p x‖ ^ 2 ∂μ) ≤ 2 := by
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) (val_mem hp),
    ENNReal.ofReal_le_iff_le_toReal (by norm_num)] at hp
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow, one_div] using hp

theorem val_square (hp : eLpNorm (val p) 2 μ ≤ 2) :
    (∫ x, ‖val p x‖ ^ 2 ∂μ) ≤ 4 := by
  have hsq := (Real.sqrt_le_iff.mp (val_radius hp)).2
  norm_num at hsq
  exact hsq

theorem wave_norm (t : ℝ) (g b : ℝ → ℂ) (x : ℝ) :
    ‖wave t g b x‖ = ‖g x‖ * ‖b x‖ := by
  rw [wave, norm_mul, norm_mul, phase_norm, one_mul, Complex.norm_conj]

theorem wave_int (hh : MemLp h 2 μ) (hp : eLpNorm (val p) 2 μ ≤ 2) (t : ℝ) :
    Integrable (wave t h (val p)) μ := by
  have hprod : Integrable (fun x => ‖h x‖ * ‖val p x‖) μ :=
    hh.norm.integrable_mul (val_mem hp).norm
  have hc : Continuous (fun x => conj (val p x)) := by
    have := val_cont p
    fun_prop
  exact hprod.mono' (((phase_cont t).aestronglyMeasurable.mul hh.aestronglyMeasurable).mul
    hc.aestronglyMeasurable) (Eventually.of_forall fun x => (wave_norm t h (val p) x).le)

theorem cs_two (hh : MemLp h 2 μ) (hp : eLpNorm (val p) 2 μ ≤ 2) :
    (∫ x, ‖h x‖ * ‖val p x‖ ∂μ) ≤ Real.sqrt (∫ x, ‖h x‖^2 ∂μ) * 2 := by
  have hc := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (show MemLp h (ENNReal.ofReal 2) μ by simpa using hh)
    (show MemLp (val p) (ENNReal.ofReal 2) μ by simpa using val_mem hp)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (val_radius hp) (Real.sqrt_nonneg _))

/-- A closed superlevel set is convenient for Markov's inequality. -/
def tailSet (L : ℝ) (p : ℂ[X]) : Set ℝ := {x | L^2 ≤ ‖val p x‖^2}

theorem zero_test (μ : Measure ℝ) : eLpNorm (val 0) 2 μ ≤ 2 := by
  rw [show val (0 : ℂ[X]) = 0 by funext x; simp [val], eLpNorm_zero]
  exact bot_le

variable [IsFiniteMeasure μ]

theorem tail_size (hp : eLpNorm (val p) 2 μ ≤ 2) {L : ℝ} (hL : 0 < L) :
    μ (tailSet L p) ≤ ENNReal.ofReal (4 / L^2) := by
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun x => sq_nonneg _) (square_int (val_mem hp)) (L^2)).trans
      (val_square hp)

theorem tail_uniform (hh : MemLp h 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ p : ℂ[X], eLpNorm (val p) 2 μ ≤ 2 →
      Real.sqrt (∫ x in tailSet L p, ‖h x‖^2 ∂μ) * 2 < ε := by
  refine uniform_of_selectors (l := atTop) (fun _ p => eLpNorm (val p) 2 μ ≤ 2)
    0 (fun _ => zero_test μ)
    (fun L p => Real.sqrt (∫ x in tailSet L p, ‖h x‖^2 ∂μ) * 2) ?_ hε
  intro q hq
  have hu : Tendsto (fun L : ℝ => ENNReal.ofReal (4 / L^2)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
      ((tendsto_const_nhds (x := (4 : ℝ))).div_atTop
        (tendsto_pow_atTop (n := 2) (by decide)))
  have hs : Tendsto (fun L => μ (tailSet L (q L))) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => bot_le)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    exact tail_size (hq L) hL
  have hi := (square_int hh).tendsto_setIntegral_nhds_zero
    (s := fun L => tailSet L (q L)) hs
  simpa only [Real.sqrt_zero, zero_mul] using (hi.sqrt.mul_const (2 : ℝ))

/-- The error estimate is taken in μ, with no division by its density. -/
theorem clipping_loss (hh : MemLp h 2 μ) (hp : eLpNorm (val p) 2 μ ≤ 2)
    {L : ℝ} (hL : 0 ≤ L) (t : ℝ) :
    ‖(∫ x, wave t h (val p) x ∂μ) - (∫ x, wave t h (clipped L p) x ∂μ)‖ ≤
      Real.sqrt (∫ x in tailSet L p, ‖h x‖^2 ∂μ) * 2 := by
  let A := tailSet L p
  have hm : MeasurableSet A :=
    measurableSet_le measurable_const ((val_cont p).norm.pow 2).measurable
  have hi : Integrable (fun x => ‖h x‖ * ‖val p x‖) μ :=
    hh.norm.integrable_mul (val_mem hp).norm
  have hb (x : ℝ) :
      ‖wave t h (val p) x - wave t h (clipped L p) x‖ ≤
        A.indicator (fun y => ‖h y‖ * ‖val p y‖) x := by
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, wave, wave, ← mul_sub, ← map_sub, norm_mul, norm_mul,
        phase_norm, one_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (cap_diff hL _) (norm_nonneg _)
    · have hl : ‖val p x‖ ≤ L := by
        have hh' : ¬ L^2 ≤ ‖val p x‖^2 := hx
        exact le_of_not_ge fun he => hh' (pow_le_pow_left₀ hL he 2)
      rw [indicator_of_notMem hx, wave, wave, clipped, cap_eq hl, sub_self, norm_zero]
  rw [← integral_sub (wave_int hh hp t) (clipped_int (hh.integrable (by norm_num)) hL p t)]
  apply (norm_integral_le_of_norm_le (hi.indicator hm) (Eventually.of_forall hb)).trans
  rw [integral_indicator hm]
  exact cs_two (hh.restrict A) ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hp)

/-- Move a clipped pairing to Lebesgue measure. The fixed factor absorbs
the density and remains integrable. -/
theorem clipped_ac (hac : μ ≪ volume) (hh : MemLp h 2 μ)
    {L : ℝ} (hL : 0 ≤ L) {n : ℝ → ℕ}
    (hn : Tendsto (fun t => (n t : ℝ)/|t|) (cocompact ℝ) (𝓝 0))
    (p : ℝ → ℂ[X]) (hp : ∀ t, (p t).natDegree ≤ n t) :
    Tendsto (fun t => ‖∫ x, wave t h (clipped L (p t)) x ∂μ‖) (cocompact ℝ) (𝓝 0) := by
  let g : ℝ → ℂ := fun x => (μ.rnDeriv volume x).toReal • h x
  have hg : Integrable g := (integrable_rnDeriv_smul_iff hac).mpr (hh.integrable (by norm_num))
  refine (clipped_limit hg hL hn p hp).congr' (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← integral_rnDeriv_smul hac (f := wave t h (clipped L (p t)))]
  apply congrArg norm
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [wave, g, mul_smul_comm, smul_mul_assoc]

/-- Uniform ε-form. Each p may be chosen after observing t. -/
theorem polynomial_tests_uniform (hac : μ ≪ volume) (hh : MemLp h 2 μ) {n : ℝ → ℕ}
    (hn : Tendsto (fun t => (n t : ℝ)/|t|) (cocompact ℝ) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in cocompact ℝ, ∀ p : ℂ[X], p.natDegree ≤ n t → eLpNorm (val p) 2 μ ≤ 2 →
      ‖∫ x, wave t h (val p) x ∂μ‖ < ε := by
  have he := half_pos hε
  obtain ⟨L, hL, htail⟩ := ((eventually_ge_atTop (0:ℝ)).and (tail_uniform hh he)).exists
  have hu := uniform_of_selectors (l := cocompact ℝ)
    (fun t (p : ℂ[X]) => p.natDegree ≤ n t) 0 (by simp)
    (fun t p => ‖∫ x, wave t h (clipped L p) x ∂μ‖) (clipped_ac hac hh hL hn) he
  filter_upwards [hu] with t ht
  intro p hd hp
  have ha := lt_of_le_of_lt (clipping_loss hh hp hL t) (htail p hp)
  exact (norm_le_norm_sub_add _ _).trans_lt
    ((add_lt_add ha (ht p hd)).trans_eq (add_halves ε))

/-- The range of the absolute pairings at a given time and degree budget. -/
def values (μ : Measure ℝ) (h : ℝ → ℂ) (m : ℕ) (t : ℝ) : Set ℝ :=
  {a | ∃ p : ℂ[X], p.natDegree ≤ m ∧ eLpNorm (val p) 2 μ ≤ 2 ∧
    a = ‖∫ x, wave t h (val p) x ∂μ‖}

theorem values_zero (μ : Measure ℝ) (h : ℝ → ℂ) (m : ℕ) (t : ℝ) :
    0 ∈ values μ h m t := by
  refine ⟨0, by simp, zero_test μ, ?_⟩
  simp [wave, val]

omit [IsFiniteMeasure μ] in
theorem values_bounded (hh : MemLp h 2 μ) (m : ℕ) (t : ℝ) :
    BddAbove (values μ h m t) := by
  refine ⟨Real.sqrt (∫ x, ‖h x‖^2 ∂μ) * 2, ?_⟩
  rintro _ ⟨p, _, hp, rfl⟩
  apply (norm_integral_le_integral_norm _).trans
  simp only [wave_norm]
  exact cs_two hh hp

/-- Polynomial tests, in a form allowing any finite absolutely continuous
measure on the energy line and both signs of time. -/
theorem polynomial_tests (hac : μ ≪ volume) (hh : MemLp h 2 μ) {n : ℝ → ℕ}
    (hn : Tendsto (fun t => (n t : ℝ)/|t|) (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun t => sSup (values μ h (n t) t)) (cocompact ℝ) (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun t =>
    ha.trans_le (le_csSup (values_bounded hh _ _) (values_zero _ _ _ _)), ?_⟩
  intro ε hε
  filter_upwards [polynomial_tests_uniform hac hh hn (half_pos hε)] with t ht
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply csSup_le ⟨0, values_zero _ _ _ _⟩
  rintro _ ⟨p, hd, hp, rfl⟩
  exact (ht p hd hp).le

/-- Manuscript form. I = [a,b], dν = w(E)dE on I. We use the nonnegative
extended-real density convention. Only the mass on I must be finite.
No lower bound, upper bound or regularity of the density is required. -/
theorem polynomial_tests_interval (a b : ℝ) (w : ℝ → ℝ≥0∞)
    [IsFiniteMeasure ((volume.withDensity w).restrict (Icc a b))]
    (hh : MemLp h 2 ((volume.withDensity w).restrict (Icc a b))) {n : ℝ → ℕ}
    (hn : (fun t => (n t : ℝ)) =o[cocompact ℝ] (fun t : ℝ => |t|)) :
    Tendsto (fun t : ℝ => sSup {u : ℝ | ∃ p : ℂ[X], p.natDegree ≤ n t ∧
      eLpNorm (fun E : ℝ => p.eval (E : ℂ)) 2
        ((volume.withDensity w).restrict (Icc a b)) ≤ 2 ∧
      u = ‖∫ E in Icc a b, Complex.exp (((-t*E : ℝ) : ℂ) * Complex.I) *
        h E * conj (p.eval (E : ℂ)) ∂volume.withDensity w‖})
      (cocompact ℝ) (𝓝 0) :=
  polynomial_tests
    (Measure.absolutelyContinuous_restrict.trans (withDensity_absolutelyContinuous volume w))
    hh hn.tendsto_div_nhds_zero

end LocalisationII
