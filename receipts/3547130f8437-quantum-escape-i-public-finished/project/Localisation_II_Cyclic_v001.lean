import Localisation_II_Fourier_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Orbit

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

/-! Construct the isometry on a single orbit, with no cyclicity requirement on H. -/

theorem phase_mem (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    MemLp (phase t) 2 μ :=
  MemLp.of_bound (phase_cont t).aestronglyMeasurable 1
    (Eventually.of_forall fun E => (phase_norm t E).le)

def char (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) : Lp ℂ 2 μ :=
  (phase_mem μ t).toLp _

theorem char_ae (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    ∀ᵐ E ∂μ, char μ t E = phase t E := (phase_mem μ t).coeFn_toLp

theorem total (μ : Measure ℝ) [IsFiniteMeasure μ] :
    DenseRange (Finsupp.linearCombination ℂ (char μ)) := by
  change Dense (↑(LinearMap.range (Finsupp.linearCombination ℂ (char μ))) : Set (Lp ℂ 2 μ))
  rw [Finsupp.range_linearCombination, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff]
  apply eq_bot_iff.mpr
  intro f hf
  have ha := (Submodule.mem_orthogonal _ _).mp hf
  have he (t : ℝ) : (∫ E, phase t E * f E ∂μ) = 0 := by
    have hh := ha (char μ (-t)) (Submodule.subset_span (mem_range_self _))
    rw [L2.inner_def] at hh
    refine Eq.trans (integral_congr_ae ?_) hh
    filter_upwards [char_ae μ (-t)] with E hx
    rw [RCLike.inner_apply,hx,phase_neg,neg_neg,mul_comm]
  have hz := fourier_zero (Lp.stronglyMeasurable f).measurable
    ((Lp.memLp f).integrable (by norm_num)) he
  change f = 0
  apply Lp.ext
  filter_upwards [hz,Lp.coeFn_zero ℂ 2 μ] with E he h0
  exact he.trans h0.symm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure Dynamics (V : ℝ → H →L[ℂ] H) : Prop where
  start : ∀ z, V 0 z = z
  add : ∀ t s z, V (t+s) z = V t (V s z)
  isom : ∀ t z w, ⟪V t z,V t w⟫_ℂ = ⟪z,w⟫_ℂ
  cont : ∀ z, Continuous (fun t => V t z)

def Law (V : ℝ → H →L[ℂ] H) (z : H) (μ : Measure ℝ) : Prop :=
  ∀ t, ⟪z,V t z⟫_ℂ = ∫ E, phase t E ∂μ

variable {V : ℝ → H →L[ℂ] H} {z : H}

omit [CompleteSpace H] in
theorem gram (hv : Dynamics V) (hz : Law V z μ) (s t : ℝ) :
    ⟪V s z,V t z⟫_ℂ = ⟪char μ s,char μ t⟫_ℂ := by
  rw [← hv.isom (-s), ← hv.add, ← hv.add, neg_add_cancel, hv.start,hz,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [char_ae μ s,char_ae μ t] with E hs ht
  rw [RCLike.inner_apply,hs,ht,Scatter.phase_pair]

theorem cyclic (hv : Dynamics V) (hz : Law V z μ) :
    ∃ J : Lp ℂ 2 μ →ₗᵢ[ℂ] H, ∀ t, J (char μ t) = V t z := by
  let g := Finsupp.linearCombination ℂ (fun t => V t z)
  have he (c : ℝ →₀ ℂ) : ‖g c‖ = ‖Finsupp.linearCombination ℂ (char μ) c‖ := by
    have hh : ⟪g c,g c⟫_ℂ =
        ⟪Finsupp.linearCombination ℂ (char μ) c,Finsupp.linearCombination ℂ (char μ) c⟫_ℂ := by
      simp only [g,Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,
        inner_smul_left,inner_smul_right,gram hv hz]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hh
    have h : ‖g c‖^2 = ‖Finsupp.linearCombination ℂ (char μ) c‖^2 := by exact_mod_cast hh
    nlinarith [norm_nonneg (g c),norm_nonneg (Finsupp.linearCombination ℂ (char μ) c)]
  refine ⟨g.extendOfIsometry (total μ) he,fun t => ?_⟩
  have h := LinearMap.extendOfIsometry_eq g (total μ) he (Finsupp.single t 1)
  simpa only [g,Finsupp.linearCombination_single, one_smul] using h

end LocalisationII.Orbit
