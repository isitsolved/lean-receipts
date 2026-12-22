import Localisation_II_Normalisation_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Orbit

variable {μ : Measure ℝ} [IsFiniteMeasure μ]
variable {W : ℝ → ℝ} {M B R : ℝ}

open scoped LinearPMap
variable {A : Space →ₗ.[ℂ] Space} {V : ℝ → Space →L[ℂ] Space} {z : Space}

/-! The physical packet and escape on the Dirichlet half-line. -/

theorem physical_packet (hW : Potential W M) (ha : IsSelfAdjoint A)
    (hA : ∀ u : A.domain, DirichletGraph W u (A u))
    (hv : Dynamics V) (hg : Generates A V) (hz : Law V z μ)
    (hB : 0 < B) (hb : ∀ᵐ E ∂μ, |E| ≤ B) :
    ∃ (ν : Measure ℝ) (h : ℝ → ℂ), IsFiniteMeasure ν ∧ ν ≪ μ ∧
      (∀ᵐ E ∂ν, |E| ≤ B) ∧ MemLp h 2 ν ∧
      ν.withDensity (fun E => ENNReal.ofReal (‖h E‖^2)) = μ ∧
      Bessel (kernel W) ν ∧
      (∀ t, ∀ᵐ x ∂dx, V t z x = packet W ν h t x) ∧
      (∀ (t R : ℝ), 0 ≤ R → ∀ v, UnitSegment R v →
        (∫ x in Icc 0 R, V t z x * conj (v x)) =
          ∫ E, phase t E * h E * conj (endpoint (kernel W) R v E) ∂ν) := by
  obtain ⟨J,hJ⟩ := cyclic hv hz
  obtain ⟨g,he⟩ := identify hW hB hb J (dirichlet_flow hW ha hA hv hg) (transport hv hJ)
  refine ⟨weighted g,input g,inferInstance,weighted_ac g,(weighted_ac g).ae_le hb,
    input_mem g,recover he,weighted_bessel hW hB hb he,?_,?_⟩
  · intro t
    rw [← hJ]
    apply on_half
    intro R hR
    simp_rw [input_id]
    exact he _ _ hR
  · intro t R hR v hv'
    rw [← hJ,pairing hW hB hb he _ hR hv',weighted,
      integral_withDensity_eq_integral_toReal_smul (weight_meas g)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [char_ae μ t,slope_ne he] with E h1 h2
    rw [weight,ENNReal.toReal_ofReal (sq_nonneg _),Complex.real_smul,input,coeff,h1,
      ← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    field_simp

theorem physical (hW : Potential W M) (ha : IsSelfAdjoint A)
    (hA : ∀ u : A.domain, DirichletGraph W u (A u))
    (hv : Dynamics V) (hg : Generates A V) (hz : Law V z μ)
    (hac : μ ≪ volume) {r : ℝ → ℝ} (hr : ∀ t, 0 ≤ r t)
    (hl : Tendsto (fun t => r t / |t|) (atBot ⊔ atTop) (𝓝 0)) :
    Tendsto (fun t => ‖window (r t) (V t z)‖) (atBot ⊔ atTop) (𝓝 0) ∧
    Tendsto (fun t => ∫ x in Icc 0 (r t), ‖V t z x‖^2) (atBot ⊔ atTop) (𝓝 0) := by
  have hd := dirichlet_flow hW ha hA hv hg
  refine ⟨?_,escape hW hv hd hz hac hr hl⟩
  rw [← cocompact_eq_atBot_atTop] at hl ⊢
  exact escape_norm hW hv hd hz hac hr hl

end LocalisationII.Orbit
