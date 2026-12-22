import Localisation_II_Physical_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Orbit

variable {μ : Measure ℝ} [IsFiniteMeasure μ]
variable {W : ℝ → ℝ} {M B R : ℝ}

/-! Consistency under restriction of the cyclic energy measure. -/

theorem Represents.trace {J : Lp ℂ 2 μ →ₗᵢ[ℂ] Space} {g : Lp ℂ 2 μ}
    (h : Represents W J g) (hW : Potential W M) (hB : 0 < B) (hb : ∀ᵐ E ∂μ, |E| ≤ B)
    (f : Lp ℂ 2 μ) :
    Fits (J f) (potential hW (J f) - J (energy hb f)) ⟪g,f⟫_ℂ := by
  filter_upwards [on_half (h f),ae_restrict_mem measurableSet_Ici] with x h1 hx
  rw [h1,(synth_eq hW hB hb g f x hx).2,prim]
  congr 1
  apply integral_congr_ae
  filter_upwards [h f x hx,h (energy hb f) x hx,
    ae_mono (local_le x) (Lp.coeFn_sub (potential hW (J f)) (J (energy hb f))),
    ae_mono (local_le x) (potential_ae hW (J f))] with y he hy h2 h3
  rw [forcing,h2,Pi.sub_apply,h3,he,hy]

theorem Represents.unique {J : Lp ℂ 2 μ →ₗᵢ[ℂ] Space} {g k : Lp ℂ 2 μ}
    (h : Represents W J g) (h' : Represents W J k)
    (hW : Potential W M) (hB : 0 < B) (hb : ∀ᵐ E ∂μ, |E| ≤ B) :
    g = k :=
  ext_inner_right ℂ fun f => (h.trace hW hB hb f).unique (h'.trace hW hB hb f)

variable {S T : Set ℝ} {J : Lp ℂ 2 μ →ₗᵢ[ℂ] Space}

theorem consistent (hs : MeasurableSet S) (ht : MeasurableSet T) (hst : S ⊆ T)
    {g : Lp ℂ 2 (μ.restrict S)} {k : Lp ℂ 2 (μ.restrict T)}
    (hg : Represents W (J.comp (put μ hs)) g) (hk : Represents W (J.comp (put μ ht)) k)
    (hW : Potential W M) (hB : 0 < B) (hb : ∀ᵐ E ∂μ.restrict S, |E| ≤ B) :
    ∀ᵐ E ∂μ.restrict S, g E = k E := by
  have hm := (Lp.memLp k).mono_measure (Measure.restrict_mono_set μ hst)
  let l := hm.toLp _
  have hl : ∀ᵐ E ∂μ.restrict S, l E = k E := hm.coeFn_toLp
  suffices he : Represents W (J.comp (put μ hs)) l by
    rwa [hg.unique he hW hB hb]
  intro f R hR
  have hp := (Lp.memLp (put μ hs f)).mono_measure
    (show μ.restrict T ≤ μ from Measure.restrict_le_self)
  let a := hp.toLp _
  have ha : ∀ᵐ E ∂μ.restrict T, a E = put μ hs f E := hp.coeFn_toLp
  have hu : put μ hs f = put μ ht a := by
    apply Lp.ext
    filter_upwards [put_ae ht a,(ae_restrict_iff' ht).mp ha,put_ae hs f] with E h1 h2 h3
    rw [h1]
    by_cases hx : E ∈ T
    · rw [indicator_of_mem hx,h2 hx]
    · rw [indicator_of_notMem hx,h3,indicator_of_notMem (mt (@hst E) hx)]
  filter_upwards [hk a R hR] with x hx
  change J (put μ ht a) x = _ at hx
  change J (put μ hs f) x = _
  rw [hu,hx,synth,synth,← integral_indicator ht,← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' hs).mp hl,(ae_restrict_iff' ht).mp ha,put_ae hs f]
    with E h1 h2 h3
  by_cases he : E ∈ S
  · rw [indicator_of_mem he,indicator_of_mem (hst he),term,term,coeff,coeff,h1 he,
      h2 (hst he),h3,indicator_of_mem he]
  · rw [indicator_of_notMem he]
    by_cases ht' : E ∈ T
    · rw [indicator_of_mem ht',term,coeff,h2 ht',h3,indicator_of_notMem he,zero_mul,zero_mul]
    · rw [indicator_of_notMem ht']

end LocalisationII.Orbit
