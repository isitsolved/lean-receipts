import E19.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Frames and local changes of coordinates

Equal column Gram matrices give a unitary on the ambient space. We use
this both for a single prescribed row and for a square singular value
decomposition, including zero singular values.
-/
noncomputable section
namespace E19.Frames
open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

variable {n k : Type} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

theorem left {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) : Uᴴ * U = 1 :=
  hU.1

theorem right {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) : U * Uᴴ = 1 :=
  hU.2

theorem adj {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) : Uᴴ ∈ unitaryGroup n ℂ :=
  Matrix.mem_unitaryGroup_iff'.mpr (by rw [star_eq_conjTranspose, conjTranspose_conjTranspose, right hU])

private theorem gram_norm (A B : Matrix n k ℂ) (h : Aᴴ*A = Bᴴ*B)
    (x : EuclideanSpace ℂ k) : ‖A.toEuclideanLin x‖ = ‖B.toEuclideanLin x‖ := by
  have h' := congrArg Matrix.toEuclideanLin h
  rw [toLpLin_mul_same, toLpLin_mul_same, toEuclideanLin_conjTranspose_eq_adjoint,
    toEuclideanLin_conjTranspose_eq_adjoint] at h'
  have he := congrArg (fun y => inner ℂ x y) (LinearMap.congr_fun h' x)
  simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast he)

theorem gram_unitary (A B : Matrix n k ℂ) (h : Aᴴ*A = Bᴴ*B) :
    ∃ U : Matrix n n ℂ, U ∈ unitaryGroup n ℂ ∧ U*A = B := by
  let f := A.toEuclideanLin
  let g := B.toEuclideanLin
  have hfg : ∀ x, ‖f x‖ = ‖g x‖ := gram_norm A B h
  obtain ⟨r,hr⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  have sec (y : LinearMap.range f) : f (r y) = y :=
    congrArg Subtype.val (LinearMap.congr_fun hr y)
  let L : LinearMap.range f →ₗᵢ[ℂ] EuclideanSpace ℂ n :=
    { toLinearMap := g.comp r
      norm_map' := fun y => by
        change ‖g (r y)‖ = ‖(y : EuclideanSpace ℂ n)‖
        rw [← hfg, sec] }
  let U := Matrix.toEuclideanLin.symm L.extend.toLinearMap
  have hU : U.toEuclideanLin = L.extend.toLinearMap := LinearEquiv.apply_symm_apply _ _
  refine ⟨U, Matrix.mem_unitaryGroup_iff'.mpr ?_, ?_⟩
  · apply Matrix.toEuclideanLin.injective
    rw [star_eq_conjTranspose, toLpLin_mul_same, toEuclideanLin_conjTranspose_eq_adjoint,
      hU, toLpLin_one]
    exact L.extend.adjoint_comp_self'
  · apply Matrix.toEuclideanLin.injective
    rw [toLpLin_mul_same, hU]
    refine LinearMap.ext fun x => ?_
    change L.extend (f.rangeRestrict x).val = g x
    rw [LinearIsometry.extend_apply]
    change g (r (f.rangeRestrict x)) = g x
    apply sub_eq_zero.mp
    rw [← map_sub, ← norm_eq_zero, ← hfg, map_sub, sec]
    simp

/-- A Hermitian basis change, written with ordinary matrix multiplication. -/
theorem diagonalize {A : Matrix n n ℂ} (h : A.IsHermitian) :
    ∃ V : Matrix n n ℂ, V ∈ unitaryGroup n ℂ ∧
      Vᴴ * A * V = diagonal fun i => (h.eigenvalues i : ℂ) := by
  refine ⟨h.eigenvectorUnitary, h.eigenvectorUnitary.property, ?_⟩
  simpa only [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
    RCLike.ofReal_eq_complex_ofReal] using h.conjStarAlgAut_star_eigenvectorUnitary

theorem svd (A : Matrix n n ℂ) :
    ∃ (U V : Matrix n n ℂ) (d : n → ℝ),
      U ∈ unitaryGroup n ℂ ∧ V ∈ unitaryGroup n ℂ ∧
      (∀ i, 0 ≤ d i) ∧ U * A * V = diagonal fun i => (d i : ℂ) := by
  have hp := Matrix.posSemidef_conjTranspose_mul_self A
  obtain ⟨V,hV,hdiag⟩ := diagonalize hp.isHermitian
  let d := fun i => Real.sqrt (hp.isHermitian.eigenvalues i)
  let D := diagonal (fun i => (d i : ℂ))
  have hgram : (A*V)ᴴ * (A*V) = Dᴴ * D := by
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Vᴴ, hdiag]
    unfold D
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    funext i
    change (hp.isHermitian.eigenvalues i : ℂ) = star (d i : ℂ) * (d i : ℂ)
    rw [Complex.star_def, Complex.conj_ofReal, ← pow_two]
    exact_mod_cast (Real.sq_sqrt (hp.eigenvalues_nonneg i)).symm
  obtain ⟨U,hU,h⟩ := gram_unitary _ _ hgram
  exact ⟨U, V, d, hU, hV, fun _ => Real.sqrt_nonneg _, by rw [Matrix.mul_assoc]; exact h⟩

/-- Squared Euclidean norm in coefficient notation. -/
def weight (x : n → ℂ) : ℝ := ∑ i, Complex.normSq (x i)

omit [DecidableEq n] in
theorem weight_nonneg (x : n → ℂ) : 0 ≤ weight x :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

omit [DecidableEq n] in
theorem weight_zero {x : n → ℂ} (hx : weight x = 0) : x = 0 := by
  funext i
  exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => Complex.normSq_nonneg (x j))).mp hx i (Finset.mem_univ _))

omit [DecidableEq n] in
theorem weight_cast (x : n → ℂ) : (weight x : ℂ) = ∑ j, conj (x j) * x j := by
  simp only [weight, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]

theorem row_frame (x : n → ℂ) (i : n) :
    ∃ (U : Matrix n n ℂ) (a : ℝ), U ∈ unitaryGroup n ℂ ∧
      0 ≤ a ∧ ∀ j, x j = (a : ℂ) * U i j := by
  let a := Real.sqrt (weight x)
  let A : Matrix n Unit ℂ := Matrix.of fun j _ => if j = i then (a : ℂ) else 0
  let B : Matrix n Unit ℂ := Matrix.of fun j _ => x j
  have h : Aᴴ * A = Bᴴ * B := by
    ext j k
    simp only [A, B, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
      Complex.star_def]
    rw [← weight_cast x]
    simp [← pow_two, a, ← Complex.ofReal_pow, Real.sq_sqrt (weight_nonneg x)]
  obtain ⟨U,hU,h⟩ := gram_unitary A B h
  refine ⟨Uᵀ, a, Matrix.transpose_mem_unitaryGroup_iff.mpr hU, Real.sqrt_nonneg _, fun j => ?_⟩
  have e := congrArg (fun M : Matrix n Unit ℂ => M j ()) h
  simpa [A, B, Matrix.mul_apply, mul_comm] using e.symm

end E19.Frames
