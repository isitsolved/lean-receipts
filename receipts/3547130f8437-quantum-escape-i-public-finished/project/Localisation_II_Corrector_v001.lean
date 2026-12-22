import Localisation_II_SpectralBridge_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →L[ℂ] H} {J : H →L[ℂ] Space}
  {B : Space →ₗ.[ℂ] Space} {W : ℝ → ℝ} {M : ℝ} {V : ℝ → Space →L[ℂ] Space}

/-! Correct the restriction map to land in the Dirichlet domain.
Both its correction and its generator defect have one-dimensional range. -/

theorem factor (D : H →L[ℂ] Space) (b : Space) (h : ∀ x, ∃ c : ℂ, D x = c • b) :
    ∃ a, ∀ x, D x = ⟪a,x⟫_ℂ • b := by
  by_cases hb : b = 0
  · refine ⟨0,fun x => ?_⟩
    obtain ⟨c,hc⟩ := h x
    rw [hc,hb,smul_zero,smul_zero]
  have hn : ⟪b,b⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hb
  refine ⟨ContinuousLinearMap.adjoint D (conj ((⟪b,b⟫_ℂ)⁻¹) • b),?_⟩
  intro x
  obtain ⟨c,hc⟩ := h x
  rw [ContinuousLinearMap.adjoint_inner_left,hc,inner_smul_right,inner_smul_left,
    starRingEnd_self_apply,inv_mul_cancel₀ hn,mul_one]

theorem correct (hW : Potential W M) (hb : IsSelfAdjoint B) (hB : Side W B)
    (hg : Generates B V) (h : ∀ x, ∃ a b, Profile W (J x) (J (A x)) a b) :
    ∃ (F : H →L[ℂ] Space) (u a : H) (b : Space),
      (∀ x, F x - J x = ⟪u,x⟫_ℂ • b) ∧ Defect A V F a b := by
  let s := -Complex.I
  obtain ⟨S,hs⟩ := inverse_I hb
  have h1 : Function.Surjective (shift B (conj s)) :=
    (shift_bijective hb (lower_nonreal hb (by simp [s])) (lower_nonreal hb (by simp [s]))).2
  obtain ⟨b,he⟩ := boundary_response hW hb hB hs h1
  let L := A + s • ContinuousLinearMap.id ℂ H
  let F := S.comp (J.comp L)
  have hid (x : H) : F x = S (J (A x) + s • J x) := by
    change S (J (A x + s • x)) = _
    rw [map_add,map_smul]
  obtain ⟨u,hu⟩ := factor (F - J) b (by
    intro x
    obtain ⟨a,d,hd⟩ := h x
    refine ⟨-a,?_⟩
    change F x - J x = _
    rw [hid,neg_smul a b,← he _ _ _ _ hd,neg_sub])
  refine ⟨F,u,ContinuousLinearMap.adjoint L u,b,hu,?_⟩
  intro x
  have hL : F (A x) + s • F x - (J (A x) + s • J x) = ⟪u,L x⟫_ℂ • b := by
    rw [← hu]
    change _ = F (A x + s • x) - J (A x + s • x)
    rw [map_add,map_add,map_smul,map_smul]
  obtain ⟨v,hv,hA⟩ := hs.1 (J (A x) + s • J x)
  rw [← hid] at hv hA
  have hd := hg v
  rw [hv,hA] at hd
  rw [ContinuousLinearMap.adjoint_inner_left,← hL,
    show F (A x) - (F (A x) + s • F x - (J (A x) + s • J x)) =
      J (A x) + s • J x - s • F x by abel]
  exact hd

end LocalisationII.Separation
