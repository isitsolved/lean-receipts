import E19.Blocks
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unitary

/-!
# Decomposing a unitary into spectral projections

A unitary has finite spectrum in finite dimension. The indicator functions
of its eigenvalues give positive effects whose sum is the identity and
whose phase-weighted sum is the unitary.
-/
noncomputable section
namespace E19.Phase
open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator

variable {n : Type} [Fintype n] [DecidableEq n]

theorem spectral {U : Mat n} (hU : U ∈ unitaryGroup n ℂ) :
    ∃ (κ : Type) (_ : Fintype κ) (z : κ → ℂ) (P : κ → Mat n),
      (∀ i, conj (z i) * z i = 1) ∧ (∀ i, (P i).PosSemidef) ∧
      (∑ i, P i) = 1 ∧ (∑ i, z i • P i) = U := by
  classical
  have h : U ∈ unitary (Mat n) := hU
  let _ : Fintype (spectrum ℂ U) := U.finite_spectrum.fintype
  let χ (i : spectrum ℂ U) : C(spectrum ℂ U, ℂ) :=
    ⟨fun j => if i = j then 1 else 0, continuous_of_discreteTopology⟩
  let φ : C(spectrum ℂ U, ℂ) →⋆ₐ[ℂ] Mat n := cfcHom (isStarNormal_of_mem_unitary h)
  refine ⟨spectrum ℂ U, inferInstance, Subtype.val, fun i => φ (χ i), ?_, ?_, ?_, ?_⟩
  · intro i
    exact (spectrum_subset_unitary_of_mem_unitary h i.property).1
  · intro i
    have e : star (χ i) * χ i = χ i := by
      ext1 j
      by_cases hj : i = j <;> simp [χ, hj]
    have he := congrArg φ e
    rw [map_mul, map_star, Matrix.star_eq_conjTranspose] at he
    have hp := Matrix.posSemidef_conjTranspose_mul_self (φ (χ i))
    rw [he] at hp
    exact hp
  · have e : ∑ i, χ i = 1 := by
      ext1 j
      simp [ContinuousMap.sum_apply, χ]
    rw [← map_sum, e, map_one]
  · have e : (∑ i, i.val • χ i) = (ContinuousMap.id ℂ).restrict (spectrum ℂ U) := by
      ext1 j
      simp [ContinuousMap.sum_apply, χ]
    simp_rw [← map_smul]
    rw [← map_sum, e]
    exact cfcHom_id (R := ℂ) (isStarNormal_of_mem_unitary h)

end E19.Phase
