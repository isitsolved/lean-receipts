import Localisation_II_HalfLine_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

/-!
# Removal of the energy cutoff

The measure on the entire energy line need only be finite on compact sets.
The input h is fixed in L². No pointwise integral at unbounded energies is
required. We control all the dual pairings and hence any representing wave.
-/
namespace LocalisationII
variable {ν : Measure ℝ} {h : ℝ → ℂ} {U : ℝ → ℝ} {M : ℝ} {s : ℝ → ℝ → ℂ}

theorem tail_zero (hh : MemLp h 2 ν) :
    Tendsto (fun b : ℝ => Real.sqrt (∫ E in (Icc (-b) b)ᶜ, ‖h E‖^2 ∂ν))
      atTop (𝓝 0) := by
  let S := fun b : ℝ => (Icc (-b) b)ᶜ
  have ant : Antitone S := fun _ _ hab => compl_subset_compl.mpr
    (Icc_subset_Icc (neg_le_neg hab) hab)
  have he : (⋂ b, S b) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro E hE
    exact mem_iInter.mp hE |E| (abs_le.mp le_rfl)
  have ht := tendsto_setIntegral_of_antitone (fun _ => measurableSet_Icc.compl)
    ant ⟨0, (square_int hh).integrableOn⟩
  rw [he, setIntegral_empty] at ht
  simpa only [Real.sqrt_zero] using ht.sqrt

theorem response_cut (hh : MemLp h 2 ν) {f : ℝ → ℂ} (hf : eLpNorm f 2 ν ≤ 1)
    (t b : ℝ) :
    response ν h t f ≤ response (ν.restrict (Icc (-b) b)) h t f +
      Real.sqrt (∫ E in (Icc (-b) b)ᶜ, ‖h E‖^2 ∂ν) := by
  have ht := response_bound (hh.restrict (Icc (-b) b)ᶜ)
    ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hf) t
  unfold response
  rw [← integral_add_compl (measurableSet_Icc (a := -b) (b := b)) (wave_integrable hh (mem_unit hf) t)]
  exact (norm_add_le _ _).trans (add_le_add le_rfl ht)

variable [IsFiniteMeasureOnCompacts ν]

theorem interval_bessel_full (hU : Potential U M) (hs : Dirichlet U s)
    (ha : IntervalApprox s ν) : Bessel s ν := by
  intro R hR v hv
  let f := endpoint s R v
  have hf : Continuous f := endpoint_continuous hU hs hv hR
  apply Lp.eLpNorm_le_of_ae_tendsto (u := (atTop : Filter ℝ))
    (f := fun b => (Icc (-b) b).indicator f) _ _ hf.aestronglyMeasurable
  · apply Eventually.of_forall
    intro E
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop |E|] with b hb
    exact (indicator_of_mem (abs_le.mp hb) f).symm
  · apply Eventually.of_forall
    intro b
    rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.nullMeasurableSet]
    have ha' : IntervalApprox s (ν.restrict (Icc (-b) b)) := by
      intro L hL φ hc hk hn ε hε
      obtain ⟨q, hq⟩ := ha L hL φ hc hk hn ε hε
      exact ⟨q, (integral_mono_measure Measure.restrict_le_self (Eventually.of_forall hn)
        (hc.integrable_of_hasCompactSupport hk)).trans hq⟩
    let : IsFiniteMeasure (ν.restrict (Icc (-b) b)) :=
      isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
    have hI : ∀ᵐ E ∂ν.restrict (Icc (-b) b), |E| ≤ b :=
      (ae_restrict_mem measurableSet_Icc).mono (fun _ hx => abs_le.mpr hx)
    exact interval_bessel hU hs ha' hI R hR v hv
  · exact fun _ => hf.aestronglyMeasurable.indicator measurableSet_Icc

theorem continuum_all_energies (hU : Potential U M) (hs : Dirichlet U s)
    (hb : Bessel s ν) (hac : ν ≪ volume) (hh : MemLp h 2 ν)
    {R : ℝ → ℝ} (hR : ∀ t, 0 ≤ R t)
    (hr : Tendsto (fun t => R t / |t|) (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun t => envelope ν h t (continuumBall s (R t))) (cocompact ℝ) (𝓝 0) := by
  have hu (t : ℝ) : ∀ f ∈ continuumBall s (R t), eLpNorm f 2 ν ≤ 1 := by
    rintro _ ⟨v, hv, rfl⟩
    exact hb _ (hR t) _ hv
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun t => ha.trans_le
    (le_csSup (envelope_bounded hh t (hu t)) (mem_insert _ _)), ?_⟩
  intro ε hε
  obtain ⟨b, hb', ht⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((tail_zero hh).eventually (gt_mem_nhds (half_pos hε)))).exists
  let : IsFiniteMeasure (ν.restrict (Icc (-b) b)) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have hI : ∀ᵐ E ∂ν.restrict (Icc (-b) b), |E| ≤ b :=
    (ae_restrict_mem measurableSet_Icc).mono (fun _ hx => abs_le.mpr hx)
  have he := continuum_limit hU hs hb Measure.restrict_le_self hb' hI
    ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans hac)
    (hh.restrict _) hR hr
  filter_upwards [he.eventually (gt_mem_nhds (half_pos hε))] with t hsmall
  refine lt_of_le_of_lt (csSup_le ⟨0, mem_insert _ _⟩ ?_)
    (lt_of_lt_of_eq (add_lt_add hsmall ht) (add_halves ε))
  rintro a (rfl | ⟨f, hf, rfl⟩)
  · exact add_nonneg (le_csSup (envelope_bounded (hh.restrict _) t
      (fun g hg => (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hu t g hg)))
      (mem_insert _ _)) (Real.sqrt_nonneg _)
  · apply (response_cut hh (hu t f hf) t b).trans
    apply add_le_add_left
    exact le_csSup (envelope_bounded (hh.restrict _) t
      (fun g hg => (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hu t g hg)))
      (mem_insert_of_mem _ ⟨f, hf, rfl⟩)

theorem represented_mass (hU : Potential U M) (ha : IntervalApprox (kernel U) ν)
    (hac : ν ≪ volume) (hh : MemLp h 2 ν)
    {w : ℝ → ℝ → ℂ}
    (hw : ∀ t r : ℝ, 0 ≤ r → MemLp (w t) 2 (volume.restrict (Icc 0 r)))
    (hp : ∀ t r : ℝ, 0 ≤ r → ∀ v, UnitSegment r v →
      response ν h t (endpoint (kernel U) r v) = ‖∫ x in Icc 0 r, w t x * conj (v x)‖)
    {R : ℝ → ℝ} (hR : ∀ t, 0 ≤ R t)
    (hr : Tendsto (fun t => R t / |t|) (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun t => ∫ x in Icc 0 (R t), ‖w t x‖^2) (cocompact ℝ) (𝓝 0) := by
  have hb := interval_bessel_full hU (kernel_dirichlet hU) ha
  exact mass_from_pairings hh hb hR (fun t => hw t _ (hR t)) (fun t => hp t _ (hR t))
    (continuum_all_energies hU (kernel_dirichlet hU) hb hac hh hR hr)

end LocalisationII
