import Localisation_II_AllPairings_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Orbit

variable {μ : Measure ℝ} [IsFiniteMeasure μ]
variable {W : ℝ → ℝ} {M B R : ℝ}

open scoped LinearPMap
variable {A : Space →ₗ.[ℂ] Space} {V : ℝ → Space →L[ℂ] Space} {z : Space}

/-! A launch-dependent spectral representation at every energy.
No absolute continuity is required until the escape step. -/

omit [IsFiniteMeasure μ] in
theorem Assembled.local_finite {J : Lp ℂ 2 μ →ₗᵢ[ℂ] Space} {G : ℝ → ℂ}
    (h : Assembled W J G) : IsLocallyFiniteMeasure (scaled μ G) := by
  constructor
  intro E
  have hb : |E| < (⌈|E|⌉₊:ℝ)+1 := (Nat.le_ceil _).trans_lt (lt_add_one _)
  refine ⟨band ⌈|E|⌉₊, Icc_mem_nhds (abs_lt.mp hb).1 (abs_lt.mp hb).2,?_⟩
  exact lt_top_iff_ne_top.mpr (isFiniteMeasure_restrict.mp (h.finite _))

theorem resolution (hW : Potential W M) (ha : IsSelfAdjoint A)
    (hA : ∀ u : A.domain, DirichletGraph W u (A u))
    (hv : Dynamics V) (hg : Generates A V) (hz : Law V z μ) :
    ∃ (ν : Measure ℝ) (h : ℝ → ℂ), IsLocallyFiniteMeasure ν ∧ ν ≪ μ ∧
      Measurable h ∧ MemLp h 2 ν ∧
      ν.withDensity (fun E => ENNReal.ofReal (‖h E‖^2)) = μ ∧
      Bessel (kernel W) ν ∧
      ∀ (t R : ℝ), 0 ≤ R → ∀ v, UnitSegment R v →
        (∫ x in Icc 0 R, V t z x * conj (v x)) =
          ∫ E, phase t E * h E * conj (endpoint (kernel W) R v E) ∂ν := by
  obtain ⟨J,hJ⟩ := cyclic hv hz
  obtain ⟨G,h⟩ := assemble hW hv (dirichlet_flow hW ha hA hv hg) hJ
  refine ⟨scaled μ G,G⁻¹,h.local_finite,withDensity_absolutelyContinuous _ _,
    h.1.inv,h.input,h.recover,h.bessel hW,?_⟩
  intro t R hR v hv'
  rw [← hJ]
  exact h.pair hW t hR hv'

/-- Another route to escape using only the single global pairing and the
uniform estimate for the endpoint tests. -/
theorem all_energies (hW : Potential W M) (ha : IsSelfAdjoint A)
    (hA : ∀ u : A.domain, DirichletGraph W u (A u))
    (hv : Dynamics V) (hg : Generates A V) (hz : Law V z μ)
    (hac : μ ≪ volume) {r : ℝ → ℝ} (hr : ∀ t, 0 ≤ r t)
    (hl : Tendsto (fun t => r t / |t|) (atBot ⊔ atTop) (𝓝 0)) :
    Tendsto (fun t => ∫ x in Icc 0 (r t), ‖V t z x‖^2) (atBot ⊔ atTop) (𝓝 0) := by
  obtain ⟨ν,h,hf,hν,_,hh,_,hb,hp⟩ := resolution hW ha hA hv hg hz
  rw [← cocompact_eq_atBot_atTop] at hl ⊢
  apply mass_from_pairings hh hb hr (fun t => local_mem (V t z) _)
    _ (continuum_all_energies hW (kernel_dirichlet hW) hb (hν.trans hac) hh hr hl)
  intro t v hv'
  rw [hp t _ (hr t) _ hv']
  rfl

end LocalisationII.Orbit
