import Localisation_II_Correlation_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Scatter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →L[ℂ] H}

/-! Real spectral cutoffs. We need no external spectral projection theorem. -/
theorem multiplier_pair (h : IsSelfAdjoint A) (z : H) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    ⟪cfc f A z,cfc g A z⟫_ℂ = ((∫ x, f x * g x ∂endpointMeasure h z : ℝ) : ℂ) := by
  rw [self_symm (cfc_predicate f A)]
  change ⟪z,(cfc f A * cfc g A) z⟫_ℂ = _
  rw [← cfc_mul f g A hf.continuousOn hg.continuousOn]
  exact real_pair h z _ (hf.mul hg)

theorem multiplier_dist (h : IsSelfAdjoint A) (z : H) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    dist (cfc f A z) (cfc g A z) ^ 2 =
      ∫ x, (f x - g x)^2 ∂endpointMeasure h z := by
  rw [dist_eq_norm]
  change ‖(cfc f A - cfc g A) z‖^2 = _
  rw [← cfc_sub f g A hf.continuousOn hg.continuousOn]
  have he := multiplier_pair h z (hf.sub hg) (hf.sub hg)
  rw [inner_self_eq_norm_sq_to_K] at he
  change (↑‖(cfc (f - g) A) z‖ : ℂ)^2 = _ at he
  rw [← Complex.ofReal_pow, Complex.ofReal_inj] at he
  simpa only [Pi.sub_apply, sq] using he

theorem scalar_limit (h : IsSelfAdjoint A) (z : H) {K : Set ℝ} (hk : IsClosed K)
    {f : ℕ → ℝ → ℝ} (hc : ∀ n, Continuous (f n)) (hb : ∀ n x, f n x ∈ Icc (0:ℝ) 1)
    (ht : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (K.indicator (fun _ => (1:ℝ)) x))) :
    ∃ w : H, endpointMeasure h w = (endpointMeasure h z).restrict K ∧
      dist w z ^ 2 = ((endpointMeasure h z) Kᶜ).toReal := by
  let y := fun n => cfc (f n) A z
  let μ := endpointMeasure h z
  have hy : CauchySeq y := by
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    have hd : Tendsto (fun p : ℕ × ℕ => ∫ x, (f p.1 x - f p.2 x)^2 ∂μ)
        atTop (𝓝 (∫ _ : ℝ, (0:ℝ) ∂μ)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ)) _ _ (integrable_const _) _
      · exact Eventually.of_forall fun p => (((hc p.1).sub (hc p.2)).pow 2).aestronglyMeasurable
      · exact Eventually.of_forall fun p => Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          refine le_trans ?_ (le_of_eq (one_pow 2 : (1:ℝ)^2 = 1))
          rw [sq_le_sq, abs_one]
          exact abs_le.mpr ⟨by linarith [(hb p.1 x).1, (hb p.2 x).2],
            by linarith [(hb p.1 x).2, (hb p.2 x).1]⟩
      · apply Eventually.of_forall
        intro x
        rw [← prod_atTop_atTop_eq]
        simpa using (((ht x).comp tendsto_fst).sub ((ht x).comp tendsto_snd)).pow 2
    simp only [integral_zero, μ, ← fun m n => multiplier_dist h z (hc m) (hc n)] at hd
    simpa [Real.sqrt_sq dist_nonneg, y] using hd.sqrt
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hy
  refine ⟨w, ?_, ?_⟩
  · apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro g
    have he : Tendsto (fun n => (⟪y n,cfc (fun x => g x) A (y n)⟫_ℂ).re)
        atTop (𝓝 (∫ x, g x ∂endpointMeasure h w)) := by
      rw [vector_integral h w g g.continuous]
      exact (hw.inner (𝕜 := ℂ) (((cfc (fun x => g x) A).continuous.tendsto _).comp hw)).re
    apply tendsto_nhds_unique he
    rw [← integral_indicator hk.measurableSet]
    have eq (n : ℕ) : (⟪y n,cfc (fun x => g x) A (y n)⟫_ℂ).re =
        ∫ x, f n x * (g x * f n x) ∂μ := by
      change (⟪y n,(cfc (fun x => g x) A * cfc (f n) A) z⟫_ℂ).re = _
      rw [← cfc_mul _ _ _ g.continuous.continuousOn (hc n).continuousOn]
      exact congrArg Complex.re (multiplier_pair h z (hc n) (g.continuous.mul (hc n)))
    simp_rw [eq]
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖) _ _
      (c_int h z g.continuous).norm _
    · exact Eventually.of_forall fun n => ((hc n).mul (g.continuous.mul (hc n))).aestronglyMeasurable
    · exact Eventually.of_forall fun n => Eventually.of_forall fun x => by
        have hb' : ‖f n x‖ ≤ 1 := by rw [Real.norm_of_nonneg (hb n x).1]; exact (hb n x).2
        rw [norm_mul, norm_mul]
        simpa only [mul_one, one_mul] using mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hb' (norm_nonneg (g x))) (norm_nonneg (f n x)) |>.trans
            (mul_le_mul_of_nonneg_right hb' (by positivity))
    · exact Eventually.of_forall fun x => by
        by_cases hx : x ∈ K <;>
          simpa [hx] using (ht x).mul ((ht x).const_mul (g x))
  · have hd := (hw.dist (tendsto_const_nhds (x := z))).pow 2
    apply tendsto_nhds_unique hd
    have eq (n : ℕ) : dist (y n) z ^ 2 = ∫ x, (f n x - 1)^2 ∂μ := by
      simpa only [cfc_const_one ℝ A h] using!
        multiplier_dist h z (hc n) (continuous_const (y := (1:ℝ)))
    simp_rw [eq]
    have hi : (μ Kᶜ).toReal = ∫ x, Kᶜ.indicator (fun _ => (1:ℝ)) x ∂μ := by
      rw [integral_indicator hk.measurableSet.compl, setIntegral_const]
      simp [Measure.real_def]
    rw [hi]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ)) _ _ (integrable_const _) _
    · exact Eventually.of_forall fun n => (((hc n).sub continuous_const).pow 2).aestronglyMeasurable
    · exact Eventually.of_forall fun n => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        refine le_trans ?_ (le_of_eq (one_pow 2 : (1:ℝ)^2 = 1))
        rw [sq_le_sq, abs_one]
        exact abs_le.mpr ⟨by linarith [(hb n x).1], by linarith [(hb n x).2]⟩
    · exact Eventually.of_forall fun x => by
        by_cases hx : x ∈ K <;> simpa [hx] using ((ht x).sub_const 1).pow 2

theorem trim (h : IsSelfAdjoint A) (z : H) {K : Set ℝ} (hk : IsClosed K) :
    ∃ w : H, endpointMeasure h w = (endpointMeasure h z).restrict K ∧
      dist w z ^ 2 = ((endpointMeasure h z) Kᶜ).toReal := by
  let δ := fun n : ℕ => ((n:ℝ)+1)⁻¹
  have hp (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have ht : Tendsto δ atTop (𝓝 0) := (show Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop from
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hl := thickenedIndicator_tendsto_indicator_closure hp ht K
  rw [hk.closure_eq, tendsto_pi_nhds] at hl
  apply scalar_limit h z hk (f := fun n x => (thickenedIndicator (hp n) K x : ℝ))
  · exact fun n => NNReal.continuous_coe.comp (thickenedIndicator (hp n) K).continuous
  · exact fun n x => ⟨NNReal.coe_nonneg _, by exact_mod_cast thickenedIndicator_le_one (hp n) K x⟩
  · intro x
    have hx := NNReal.tendsto_coe.mpr (hl x)
    by_cases he : x ∈ K <;> simpa [he] using hx

theorem smooth_approx (h : IsSelfAdjoint A) (z : H) (ha : endpointMeasure h z ≪ volume)
    {ε : ℝ} (he : 0 < ε) :
    ∃ w : H, dist w z < ε ∧ ∃ N : ℕ, endpointMeasure h w ≤ (N:ℝ≥0∞) • volume := by
  let μ := endpointMeasure h z
  let d := μ.rnDeriv volume
  let s (n : ℕ) := {x | (n : ℝ≥0∞) < d x}
  have hs (n : ℕ) : MeasurableSet (s n) :=
    measurableSet_lt measurable_const (Measure.measurable_rnDeriv _ _)
  have hm : Antitone s := fun i j hij x hx => lt_of_le_of_lt
    (show (i : ℝ≥0∞) ≤ (j : ℝ≥0∞) by exact_mod_cast hij) (show (j : ℝ≥0∞) < d x from hx)
  have hz : μ (⋂ n, s n) = 0 := by
    apply measure_mono_null _ (show μ {x | ¬ d x < ∞} = 0 from
      ((μ.rnDeriv_lt_top volume).filter_mono ha.ae_le))
    intro x hx h'
    obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt h'.ne
    exact hn.not_ge (le_of_lt (mem_iInter.mp hx n))
  have hl := tendsto_measure_iInter_atTop (μ := μ) (fun n => (hs n).nullMeasurableSet)
    hm ⟨0,measure_ne_top _ _⟩
  rw [hz] at hl
  obtain ⟨N,hN⟩ := (hl.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (sq_pos_of_pos he)))).exists
  obtain ⟨O, hO, ho, ho'⟩ := (s N).exists_isOpen_lt_of_lt (μ := μ) _ hN
  obtain ⟨w,hw,hd⟩ := trim h z ho.isClosed_compl
  refine ⟨w, ?_, N, ?_⟩
  · rw [compl_compl] at hd
    have hl' := ENNReal.toReal_lt_toReal (measure_ne_top μ O) ENNReal.ofReal_ne_top |>.mpr ho'
    rw [ENNReal.toReal_ofReal (sq_nonneg _)] at hl'
    exact lt_of_not_ge fun h' => hl'.not_ge (hd ▸ (pow_le_pow_left₀ he.le h' 2))
  · rw [hw]
    change μ.restrict Oᶜ ≤ _
    conv_lhs => rw [← μ.withDensity_rnDeriv_eq volume ha, restrict_withDensity ho.measurableSet.compl]
    have hsm : (N:ℝ≥0∞) • (volume.restrict Oᶜ) ≤ (N:ℝ≥0∞) • volume := by
      apply Measure.le_iff.mpr
      intro S _
      simp only [smul_apply, smul_eq_mul]
      exact mul_le_mul_right (Measure.restrict_le_self S) _
    refine le_trans ?_ hsm
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem ho.measurableSet.compl] with x hx
    exact le_of_not_gt fun hx' => hx (hO hx')
end LocalisationII.Scatter
