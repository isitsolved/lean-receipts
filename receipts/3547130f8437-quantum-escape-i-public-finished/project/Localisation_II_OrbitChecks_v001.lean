import Localisation_II_Resolution_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Orbit

variable {μ : Measure ℝ} [IsFiniteMeasure μ]
variable {W : ℝ → ℝ} {M B R : ℝ}

open scoped LinearPMap
variable {A : Space →ₗ.[ℂ] Space} {V : ℝ → Space →L[ℂ] Space} {z : Space}

/-! Two checks on what the conclusions actually quantify over. -/

/-- A detector chosen separately at each time. No regularity in time is imposed. -/
theorem Check.moving_test (hW : Potential W M) (ha : IsSelfAdjoint A)
    (hA : ∀ u : A.domain, DirichletGraph W u (A u))
    (hv : Dynamics V) (hg : Generates A V) (hz : Law V z μ)
    (hac : μ ≪ volume) {r : ℝ → ℝ} (hr : ∀ t, 0 ≤ r t)
    (hl : Tendsto (fun t => r t / |t|) (atBot ⊔ atTop) (𝓝 0))
    (v : ℝ → ℝ → ℂ) (ht : ∀ t, UnitSegment (r t) (v t)) :
    Tendsto (fun t => ∫ x in Icc 0 (r t), V t z x * conj (v t x))
      (atBot ⊔ atTop) (𝓝 0) := by
  obtain ⟨ν,h,hf,hν,_,hh,_,hb,hp⟩ := resolution hW ha hA hv hg hz
  rw [← cocompact_eq_atBot_atTop] at hl ⊢
  have he := continuum_all_energies hW (kernel_dirichlet hW) hb (hν.trans hac) hh hr hl
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
  · exact fun _ => norm_nonneg _
  · intro t
    simp only [sub_zero,hp t _ (hr t) _ (ht t)]
    have hs : ∀ b ∈ continuumBall (kernel W) (r t), eLpNorm b 2 ν ≤ 1 := by
      rintro _ ⟨u,hu,rfl⟩
      exact hb _ (hr t) u hu
    exact le_csSup (envelope_bounded hh t hs)
      (mem_insert_of_mem _ ⟨endpoint (kernel W) (r t) (v t),⟨v t,ht t,rfl⟩,rfl⟩)

/-- Public half-line statement with the differential, group, launch and radius
hypotheses exposed. Lebesgue measure is restricted to the positive half-line. -/
theorem Check.half_line (hm : Measurable W) (hM : 0 ≤ M)
    (hW : ∀ x : ℝ, 0 ≤ x → |W x| ≤ M) (ha : IsSelfAdjoint A)
    (hA : ∀ a : A.domain, ∃ u v : ℝ → ℂ,
      u =ᵐ[dx] (a : Space) ∧ u 0 = 0 ∧ MemLp v 2 dx ∧
      (∀ R : ℝ, 0 ≤ R → AbsolutelyContinuousOnInterval u 0 R) ∧
      (∀ R : ℝ, 0 ≤ R → AbsolutelyContinuousOnInterval v 0 R) ∧
      (∀ᵐ x ∂dx, HasDerivAt u (v x) x) ∧
      (∀ᵐ x ∂dx, HasDerivAt v ((W x:ℂ)*u x - A a x) x))
    (h0 : ∀ a, V 0 a = a) (hs : ∀ t s a, V (t+s) a = V t (V s a))
    (hu : ∀ t a b, ⟪V t a,V t b⟫_ℂ = ⟪a,b⟫_ℂ)
    (hc : ∀ a, Continuous (fun t => V t a))
    (hg : ∀ a : A.domain, HasDerivAt (fun t => V t (a:Space)) ((-Complex.I) • A a) 0)
    (hz : ∀ t, ⟪z,V t z⟫_ℂ = ∫ E, Complex.exp (((-t*E : ℝ) : ℂ) * Complex.I) ∂μ)
    (hac : μ ≪ volume) {r : ℝ → ℝ} (hr : ∀ t, 0 ≤ r t)
    (hl : Tendsto (fun t => r t / |t|) (atBot ⊔ atTop) (𝓝 0)) :
    Tendsto (fun t => Real.sqrt (∫ x in Icc 0 (r t), ‖V t z x‖^2))
      (atBot ⊔ atTop) (𝓝 0) ∧
    Tendsto (fun t => ∫ x in Icc 0 (r t), ‖V t z x‖^2) (atBot ⊔ atTop) (𝓝 0) := by
  have hp : Potential W M := ⟨hm,hM,hW⟩
  have hv : Dynamics V := ⟨h0,hs,hu,hc⟩
  have h : Law V z μ := hz
  refine ⟨?_,all_energies hp ha hA hv hg h hac hr hl⟩
  simpa only [← window_sq,Real.sqrt_sq (norm_nonneg _)] using
    (physical hp ha hA hv hg h hac hr hl).1

end LocalisationII.Orbit

#print axioms LocalisationII.polynomial_tests_uniform
#print axioms LocalisationII.Check.specification
#print axioms LocalisationII.Check.atom_control
#print axioms LocalisationII.Check.moving_input_control
#print axioms LocalisationII.Check.free_control
#print axioms LocalisationII.kernel_dirichlet
#print axioms LocalisationII.continuum_limit
#print axioms LocalisationII.continuum_mass
#print axioms LocalisationII.mass_from_pairings
#print axioms LocalisationII.continuum_all_energies
#print axioms LocalisationII.Scatter.Line.Check.physical
#print axioms LocalisationII.Scatter.Line.Check.ballistic
#print axioms LocalisationII.Orbit.fourier_zero
#print axioms LocalisationII.Orbit.total
#print axioms LocalisationII.Orbit.gram
#print axioms LocalisationII.Orbit.cyclic
#print axioms LocalisationII.Orbit.transport
#print axioms LocalisationII.Orbit.put_rotate
#print axioms LocalisationII.Orbit.tail
#print axioms LocalisationII.Orbit.energy_exp
#print axioms LocalisationII.Orbit.generator
#print axioms LocalisationII.Orbit.Fits.bound
#print axioms LocalisationII.Orbit.Fits.unique
#print axioms LocalisationII.Orbit.boundary
#print axioms LocalisationII.Orbit.synth_eq
#print axioms LocalisationII.Orbit.coupled_unique
#print axioms LocalisationII.Orbit.identify
#print axioms LocalisationII.Orbit.pairing
#print axioms LocalisationII.Orbit.weighted_bessel
#print axioms LocalisationII.Orbit.input_mem
#print axioms LocalisationII.Orbit.input_id
#print axioms LocalisationII.Orbit.band_packet
#print axioms LocalisationII.Orbit.band_escape
#print axioms LocalisationII.Orbit.escape_norm
#print axioms LocalisationII.Orbit.escape
#print axioms LocalisationII.Orbit.fundamental
#print axioms LocalisationII.Orbit.integrate_twice
#print axioms LocalisationII.Orbit.graph_fits
#print axioms LocalisationII.Orbit.generator_graph
#print axioms LocalisationII.Orbit.dirichlet_flow
#print axioms LocalisationII.Orbit.slope_ne
#print axioms LocalisationII.Orbit.recover
#print axioms LocalisationII.Orbit.physical_packet
#print axioms LocalisationII.Orbit.physical
#print axioms LocalisationII.Orbit.Represents.trace
#print axioms LocalisationII.Orbit.Represents.unique
#print axioms LocalisationII.Orbit.consistent
#print axioms LocalisationII.Orbit.assemble
#print axioms LocalisationII.Orbit.Assembled.ne
#print axioms LocalisationII.Orbit.Assembled.recover
#print axioms LocalisationII.Orbit.Assembled.input
#print axioms LocalisationII.Orbit.Assembled.restrict
#print axioms LocalisationII.Orbit.Assembled.finite
#print axioms LocalisationII.Orbit.Assembled.bessel
#print axioms LocalisationII.Orbit.Assembled.on_band
#print axioms LocalisationII.Orbit.pair_diff
#print axioms LocalisationII.Orbit.Assembled.pair
#print axioms LocalisationII.Orbit.Assembled.local_finite
#print axioms LocalisationII.Orbit.resolution
#print axioms LocalisationII.Orbit.all_energies
#print axioms LocalisationII.Orbit.Check.moving_test
#print axioms LocalisationII.Orbit.Check.half_line
