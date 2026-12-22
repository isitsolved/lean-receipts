import Localisation_II_Regular_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Orbit

variable {μ : Measure ℝ}
variable {W : ℝ → ℝ} {M B R : ℝ}

/-! Self-adjoint, possibly unbounded Hamiltonians.
Only the differential action on the domain is required. -/

open scoped LinearPMap

def DirichletGraph (W : ℝ → ℝ) (z y : Space) : Prop :=
  ∃ u v : ℝ → ℂ, u =ᵐ[dx] z ∧ u 0 = 0 ∧ MemLp v 2 dx ∧
    (∀ R : ℝ, 0 ≤ R → AbsolutelyContinuousOnInterval u 0 R) ∧
    (∀ R : ℝ, 0 ≤ R → AbsolutelyContinuousOnInterval v 0 R) ∧
    (∀ᵐ x ∂dx, HasDerivAt u (v x) x) ∧
    (∀ᵐ x ∂dx, HasDerivAt v ((W x:ℂ)*u x - y x) x)

theorem graph_fits (hW : Potential W M) {z y : Space} (hg : DirichletGraph W z y) :
    ∃ a, Fits z (potential hW z - y) a := by
  obtain ⟨u,v,hz,h0,_,hu,hv,hd,he⟩ := hg
  have hq : ∀ᵐ x ∂dx, HasDerivAt v ((potential hW z - y) x) x := by
    filter_upwards [he,hz,Lp.coeFn_sub (potential hW z) y,potential_ae hW z] with x h h1 h2 h3
    rw [h2,Pi.sub_apply,h3,← h1]
    exact h
  refine ⟨v 0,?_⟩
  unfold Fits
  filter_upwards [hz,ae_restrict_mem measurableSet_Ici] with x h1 hx
  rw [← h1]
  exact integrate_twice h0 hu hv hd hq hx

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def Generates (A : H →ₗ.[ℂ] H) (V : ℝ → H →L[ℂ] H) : Prop :=
  ∀ u : A.domain, HasDerivAt (fun t => V t (u:H)) ((-Complex.I) • A u) 0

variable {A : H →ₗ.[ℂ] H} {V : ℝ → H →L[ℂ] H}

theorem generator_graph (ha : IsSelfAdjoint A) (hv : Dynamics V) (hg : Generates A V)
    {z y : H} (hz : HasDerivAt (fun t => V t z) ((-Complex.I) • y) 0) :
    ∃ u : A.domain, (u : H) = z ∧ A u = y := by
  have h (u : A.domain) : ⟪y,(u:H)⟫_ℂ = ⟪z,A u⟫_ℂ := by
    have hd := HasDerivAt.inner ℂ hz (hg u)
    simp only [hv.isom,hv.start,inner_smul_right,inner_smul_left,map_neg,Complex.conj_I,
      neg_neg] at hd
    have h0 := hd.unique (hasDerivAt_const (0:ℝ) ⟪z,(u:H)⟫_ℂ)
    apply mul_left_cancel₀ Complex.I_ne_zero
    rw [neg_mul,neg_add_eq_zero] at h0
    exact h0.symm
  have hm : z ∈ A†.domain := LinearPMap.mem_adjoint_domain_of_exists z ⟨y,h⟩
  have hx : ∃ u : A†.domain, (u:H) = z ∧ A† u = y :=
    ⟨⟨z,hm⟩,rfl,LinearPMap.adjoint_apply_eq ha.dense_domain _ h⟩
  rwa [LinearPMap.isSelfAdjoint_def.mp ha] at hx

theorem dirichlet_flow (hW : Potential W M) {A : Space →ₗ.[ℂ] Space}
    (ha : IsSelfAdjoint A) (hA : ∀ u : A.domain, DirichletGraph W u (A u))
    {V : ℝ → Space →L[ℂ] Space} (hv : Dynamics V) (hg : Generates A V) : DirichletFlow hW V := by
  intro z y h
  obtain ⟨u,rfl,rfl⟩ := generator_graph ha hv hg h
  exact graph_fits hW (hA u)

end LocalisationII.Orbit
