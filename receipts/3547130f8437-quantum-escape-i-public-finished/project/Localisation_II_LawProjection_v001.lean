import Localisation_II_Disjoint_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {U : ℝ → Line →L[ℂ] Line} {z y : Line}

/-! Use a closed span so that the projection exists without postulating a
spectral measure for every vector. On any launch with a scalar law it
selects exactly the absolutely continuous part of that law. -/

def spaceAC (U : ℝ → Line →L[ℂ] Line) : Submodule ℂ Line :=
  (Submodule.span ℂ {x | ∃ ρ : Measure ℝ, IsFiniteMeasure ρ ∧ ρ ≪ volume ∧ Law U x ρ}).topologicalClosure

instance completeAC : CompleteSpace (spaceAC U) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

def project (U : ℝ → Line →L[ℂ] Line) : Line →L[ℂ] Line := (spaceAC U).starProjection

theorem singular_orthogonal (hu : Dynamics U) (hz : Law U z μ) (hm : μ ⟂ₘ volume) :
    z ∈ (spaceAC U)ᗮ := by
  rw [spaceAC,Submodule.orthogonal_closure,Submodule.mem_orthogonal]
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨ρ,_,hr,hl⟩ := h
    exact orthogonal_laws hu hz hl (hm.mono_ac (Measure.absolutelyContinuous_refl _) hr)
  | zero => exact inner_zero_left _
  | add x y _ _ ih ik => rw [inner_add_left,ih,ik,zero_add]
  | smul a x _ ih => rw [inner_smul_left,ih,mul_zero]

theorem restricted_law (hu : Dynamics U) {K : Lp ℂ 2 μ →ₗᵢ[ℂ] Line}
    (hK : ∀ t, K (char μ t) = U t z) {S : Set ℝ} (hs : MeasurableSet S) :
    Law U (K (put μ hs (char (μ.restrict S) 0))) (μ.restrict S) := by
  intro t
  rw [transport hu hK,put_rotate,rotate_char,add_zero,K.inner_map_map,
    (put μ hs).inner_map_map,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [char_ae (μ.restrict S) 0,char_ae (μ.restrict S) t] with E h1 h2
  rw [RCLike.inner_apply,h1,h2]
  simp [phase]

theorem project_law (hu : Dynamics U) (hz : Law U z μ) :
    Law U (project U z) (volume.withDensity (μ.rnDeriv volume)) ∧
    Law U (z - project U z) (μ.singularPart volume) := by
  obtain ⟨K,hK⟩ := cyclic hu hz
  let ρ := volume.withDensity (μ.rnDeriv volume)
  let σ := μ.singularPart volume
  have hc : ρ ≪ volume := withDensity_absolutelyContinuous _ _
  have hd : σ ⟂ₘ volume := μ.mutuallySingular_singularPart volume
  obtain ⟨S,hs,h1,h2⟩ := μ.mutuallySingular_singularPart volume
  have he : μ = σ + ρ := μ.haveLebesgueDecomposition_add volume
  have hm : μ.restrict S = ρ := by
    rw [he,Measure.restrict_add,Measure.restrict_eq_zero.mpr h1,zero_add]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (hc h2))
  have hn : μ.restrict Sᶜ = σ := by
    rw [he,Measure.restrict_add,Measure.restrict_eq_zero.mpr (hc h2),add_zero]
    exact Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.mp h1)
  let a := K (put μ hs (char (μ.restrict S) 0))
  let b := K (put μ hs.compl (char (μ.restrict Sᶜ) 0))
  have ha : Law U a ρ := by
    exact hm ▸ (show Law U a (μ.restrict S) from restricted_law hu hK hs)
  have hb : Law U b σ := by
    exact hn ▸ (show Law U b (μ.restrict Sᶜ) from restricted_law hu hK hs.compl)
  have hsum : z = a + b := by
    unfold a b
    rw [← map_add,← hu.start z,← hK]
    apply congrArg K
    apply Lp.ext
    filter_upwards [char_ae μ 0,put_char hs 0 (μ := μ),put_char hs.compl 0 (μ := μ),
      Lp.coeFn_add (put μ hs (char (μ.restrict S) 0))
        (put μ hs.compl (char (μ.restrict Sᶜ) 0))] with E h0 hx hy hab
    rw [h0,hab,Pi.add_apply,hx,hy]
    by_cases h : E ∈ S <;> simp [h]
  have hs' : z - a = b := by rw [hsum,add_sub_cancel_left]
  have hρ : IsFiniteMeasure ρ := isFiniteMeasure_of_le _ (Measure.withDensity_rnDeriv_le μ volume)
  have hm' : a ∈ spaceAC U :=
    (Submodule.le_topologicalClosure _) (Submodule.subset_span ⟨ρ,hρ,hc,ha⟩)
  have hp : project U z = a :=
    Submodule.eq_starProjection_of_mem_orthogonal hm' (hs'.symm ▸ singular_orthogonal hu hb hd)
  rw [hp,hs']
  exact ⟨ha,hb⟩

omit [IsFiniteMeasure μ] in
theorem mass (hu : Dynamics U) (hz : Law U z μ) : ‖z‖^2 = μ.real univ := by
  apply Complex.ofReal_injective
  have hi : ⟪z,z⟫_ℂ = (↑‖z‖:ℂ)^2 := inner_self_eq_norm_sq_to_K z
  rw [Complex.ofReal_pow,← hi]
  have h := hz 0
  simpa [hu.start,phase,Complex.real_smul] using h

theorem law_unique (h1 : Law U z μ) (h2 : Law U z ν) : μ = ν := by
  apply Measure.ext_of_charFun
  funext t
  have h := (h1 (-t)).symm.trans (h2 (-t))
  simpa [charFun_apply_real,phase,mul_comm] using h

theorem in_spaceAC (hu : Dynamics U) (hz : Law U z μ) : z ∈ spaceAC U ↔ μ ≪ volume := by
  constructor
  · intro h
    have he := (project_law hu hz).1
    have hp : project U z = z := Submodule.starProjection_eq_self_iff.mpr h
    rw [hp] at he
    have : IsFiniteMeasure (volume.withDensity (μ.rnDeriv volume)) :=
      isFiniteMeasure_of_le _ (Measure.withDensity_rnDeriv_le μ volume)
    exact (law_unique he hz) ▸ (withDensity_absolutelyContinuous volume (μ.rnDeriv volume))
  · intro h
    exact (Submodule.le_topologicalClosure _) (Submodule.subset_span ⟨μ,inferInstance,h,hz⟩)

theorem projected_mass (hu : Dynamics U) (hz : Law U z μ) :
    ‖project U z‖^2 = (volume.withDensity (μ.rnDeriv volume)).real univ := by
  exact mass hu (project_law hu hz).1

end LocalisationII.Separation
