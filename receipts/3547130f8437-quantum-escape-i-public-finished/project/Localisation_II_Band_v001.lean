import Localisation_II_Modulation_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Orbit

variable {μ : Measure ℝ}

/-! Zero extension is an isometry. This also embeds spatial tests. -/

variable {S : Set ℝ}

theorem extend_mem (hs : MeasurableSet S) (f : Lp ℂ 2 (μ.restrict S)) :
    MemLp (S.indicator f) 2 μ :=
  (memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr (Lp.memLp f)

def put (μ : Measure ℝ) (hs : MeasurableSet S) :
    Lp ℂ 2 (μ.restrict S) →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun f := (extend_mem hs f).toLp _
  map_add' := by
    intro f g
    apply Lp.ext
    have h := (ae_restrict_iff' hs).mp (Lp.coeFn_add f g)
    filter_upwards [(extend_mem hs (f+g)).coeFn_toLp, Lp.coeFn_add
      ((extend_mem hs f).toLp _) ((extend_mem hs g).toLp _),
      (extend_mem hs f).coeFn_toLp, (extend_mem hs g).coeFn_toLp,h] with x h1 h2 h3 h4 h5
    refine h1.trans (Eq.trans ?_ h2.symm)
    rw [Pi.add_apply,h3,h4]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx,indicator_of_mem hx,indicator_of_mem hx,h5 hx,Pi.add_apply]
    · simp only [indicator_of_notMem hx,add_zero]
  map_smul' := by
    intro c f
    apply Lp.ext
    have h := (ae_restrict_iff' hs).mp (Lp.coeFn_smul c f)
    filter_upwards [(extend_mem hs (c • f)).coeFn_toLp, Lp.coeFn_smul c
      ((extend_mem hs f).toLp _), (extend_mem hs f).coeFn_toLp,h] with x h1 h2 h3 h4
    refine h1.trans (Eq.trans ?_ h2.symm)
    rw [Pi.smul_apply,h3]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx,indicator_of_mem hx,h4 hx,Pi.smul_apply]
    · simp only [indicator_of_notMem hx,smul_zero]
  norm_map' f := by
    change ‖(extend_mem hs f).toLp _‖ = _
    rw [Lp.norm_toLp,eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,Lp.norm_def]

theorem put_ae (hs : MeasurableSet S) (f : Lp ℂ 2 (μ.restrict S)) :
    ∀ᵐ x ∂μ, put μ hs f x = S.indicator f x := (extend_mem hs f).coeFn_toLp

theorem put_rotate (hs : MeasurableSet S) (f : Lp ℂ 2 (μ.restrict S)) (t : ℝ) :
    rotate μ t (put μ hs f) = put μ hs (rotate (μ.restrict S) t f) := by
  apply Lp.ext
  filter_upwards [put_ae hs f, rotate_ae t (put μ hs f), put_ae hs (rotate _ t f),
    (ae_restrict_iff' hs).mp (rotate_ae t f)] with x h1 h2 h3 h4
  rw [h2,h1,h3]
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx,indicator_of_mem hx,h4 hx]
  · simp only [indicator_of_notMem hx,mul_zero]

theorem norm_square (f : Lp ℂ 2 μ) : ‖f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  apply Complex.ofReal_injective
  have h : ⟪f,f⟫_ℂ = (↑‖f‖:ℂ)^2 := inner_self_eq_norm_sq_to_K f
  rw [Complex.ofReal_pow, ← h, L2.inner_def,
    ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with x
  rw [RCLike.inner_apply, Complex.mul_conj,Complex.normSq_eq_norm_sq]

variable [IsFiniteMeasure μ]

theorem put_char (hs : MeasurableSet S) (t : ℝ) :
    ∀ᵐ x ∂μ, put μ hs (char (μ.restrict S) t) x = S.indicator (phase t) x := by
  filter_upwards [put_ae hs (char (μ.restrict S) t),
    (ae_restrict_iff' hs).mp (char_ae (μ.restrict S) t)] with x h1 h2
  rw [h1]
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx,indicator_of_mem hx,h2 hx]
  · simp [hx]

theorem tail (μ : Measure ℝ) [IsFiniteMeasure μ] (B t : ℝ) :
    ‖char μ t - put μ measurableSet_Icc (char (μ.restrict (Icc (-B) B)) t)‖^2 =
      ∫ _E in (Icc (-B) B)ᶜ, ‖(1:ℂ)‖^2 ∂μ := by
  rw [norm_square, ← integral_indicator measurableSet_Icc.compl]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (char μ t) (put μ measurableSet_Icc
    (char (μ.restrict (Icc (-B) B)) t)), char_ae μ t,
    put_char (μ := μ) (S := Icc (-B) B) measurableSet_Icc t] with x h1 h2 h3
  rw [h1,Pi.sub_apply,h2,h3]
  by_cases hx : x ∈ Icc (-B) B <;> simp [hx,phase_norm]

end LocalisationII.Orbit
