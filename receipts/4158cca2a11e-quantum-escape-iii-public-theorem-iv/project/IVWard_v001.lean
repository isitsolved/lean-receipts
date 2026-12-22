module
public import AndersonAC.S9Fin.Core
@[expose] public section
/- Adaptations from Yao Xu, anderson-ac-lean4 27247591f6ccabad193e530c2babcffe4fc7fd96,
   S9Fin/{Algebra,Dissipative,Columns,Scalar} and S9FiniteAvg/{Kernel,RankOne}.
   Apache-2.0. Selected statements for a conditional averaging proof. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open AndersonAC.S9
open scoped ComplexConjugate

namespace AndersonAC.SolS9

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem damped_ward_identity_proof (S : Matrix n n ℂ) (hS : S.IsHermitian)
    (η : ℝ) (hη : 0 < η) (r : n → ℂ) (hr : ∀ i, 0 < (r i).im) :
    let G := (S - (η : ℂ) • Matrix.diagonal r)⁻¹
    matrixImaginaryPart G = (η : ℂ) •
      (star G * Matrix.diagonal (fun i => ((r i).im : ℂ)) * G) := by
  let A := S - (η : ℂ) • Matrix.diagonal r
  change matrixImaginaryPart A⁻¹ = (η : ℂ) •
    (star A⁻¹ * Matrix.diagonal (fun i => ((r i).im : ℂ)) * A⁻¹)
  by_cases hA : IsUnit A.det
  · have hAG : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
    have hsAG : star A⁻¹ * star A = 1 := by
      rw [← star_mul, hAG, star_one]
    have hid : A⁻¹ - star A⁻¹ = star A⁻¹ * (star A - A) * A⁻¹ := by
      rw [mul_sub, sub_mul, hsAG, one_mul, Matrix.mul_assoc, hAG, mul_one]
    have him : star A - A = (2 * Complex.I) •
        ((η : ℂ) • Matrix.diagonal (fun i => ((r i).im : ℂ))) := by
      simp only [A]
      simp only [star_sub, star_smul, hS.star_eq]
      have hreal : star (η : ℂ) = (η : ℂ) := by simp
      rw [hreal]
      ext i j
      by_cases hij : i = j
      · subst j
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
          Matrix.star_apply, smul_eq_mul]
        apply Complex.ext <;> simp
        all_goals ring
      · simp [hij, Matrix.star_apply, eq_comm]
    unfold matrixImaginaryPart
    rw [hid, him]
    simp [smul_smul, ← mul_assoc]
  · rw [Matrix.nonsing_inv_apply_not_isUnit A hA]
    simp [matrixImaginaryPart]

end AndersonAC.SolS9
noncomputable section
open AndersonAC.S9
open scoped ComplexConjugate Matrix

namespace AndersonAC.SolS9

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma diagonal_quadratic_im (r x : n → ℂ) :
    (star x ⬝ᵥ (Matrix.diagonal r *ᵥ x)).im = ∑ i, (r i).im * ‖x i‖ ^ 2 := by
  simp only [dotProduct, Matrix.mulVec_diagonal, Complex.im_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (star (x i) * (r i * x i)).im = (r i).im * ‖x i‖ ^ 2
  change RCLike.im (star (x i) * (r i * x i)) = RCLike.im (r i) * ‖x i‖ ^ 2
  calc
    RCLike.im (star (x i) * (r i * x i)) = RCLike.im (r i * (x i * star (x i))) := by
      congr 1
      ring
    _ = RCLike.im (r i) * ‖x i‖ ^ 2 := by
      rw [RCLike.star_def, RCLike.mul_conj, RCLike.mul_im,
        RCLike.im_ofReal_pow, RCLike.re_ofReal_pow, mul_zero, zero_add]

lemma damped_quadratic_im (S : Matrix n n ℂ) (hS : S.IsHermitian)
    (η : ℝ) (r : n → ℂ) (x : EuclideanSpace ℂ n) :
    (inner ℂ x ((S - (η : ℂ) • Matrix.diagonal r).toEuclideanLin x)).im =
      -η * ∑ i, (r i).im * ‖x i‖ ^ 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (((S - (η : ℂ) • Matrix.diagonal r) *ᵥ WithLp.ofLp x) ⬝ᵥ
    star (WithLp.ofLp x)).im = _
  rw [dotProduct_comm, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul]
  have hHerm : (star (WithLp.ofLp x) ⬝ᵥ S *ᵥ WithLp.ofLp x).im = 0 :=
    hS.im_star_dotProduct_mulVec_self (WithLp.ofLp x)
  rw [Complex.sub_im, hHerm, smul_eq_mul, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    diagonal_quadratic_im]
  ring

lemma damped_lower_bound (S : Matrix n n ℂ) (hS : S.IsHermitian)
    (η p : ℝ) (hη : 0 < η) (hp : 0 < p) (r : n → ℂ)
    (hr : ∀ i, p ≤ (r i).im) (x : EuclideanSpace ℂ n) :
    (η * p) * ‖x‖ ≤ ‖(S - (η : ℂ) • Matrix.diagonal r).toEuclideanLin x‖ := by
  have hsum : p * ∑ i, ‖x i‖ ^ 2 ≤ ∑ i, (r i).im * ‖x i‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _))
  have hquad : (η * p) * ‖x‖ ^ 2 ≤
      -(inner ℂ x ((S - (η : ℂ) • Matrix.diagonal r).toEuclideanLin x)).im := by
    rw [damped_quadratic_im S hS η r x, EuclideanSpace.norm_sq_eq]
    nlinarith [mul_le_mul_of_nonneg_left hsum hη.le]
  have habs := neg_le_abs
    (inner ℂ x ((S - (η : ℂ) • Matrix.diagonal r).toEuclideanLin x)).im
  have himnorm := Complex.abs_im_le_norm
    (inner ℂ x ((S - (η : ℂ) • Matrix.diagonal r).toEuclideanLin x))
  have hcs := norm_inner_le_norm (𝕜 := ℂ) x ((S - (η : ℂ) • Matrix.diagonal r).toEuclideanLin x)
  have hprod := hquad.trans (habs.trans (himnorm.trans hcs))
  by_cases hx : x = 0
  · simp [hx]
  · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    apply (mul_le_mul_iff_right₀ hn).mp
    simpa only [pow_two, mul_assoc, mul_left_comm, mul_comm] using hprod

lemma damped_isUnit (S : Matrix n n ℂ) (hS : S.IsHermitian)
    (η p : ℝ) (hη : 0 < η) (hp : 0 < p) (r : n → ℂ)
    (hr : ∀ i, p ≤ (r i).im) : IsUnit (S - (η : ℂ) • Matrix.diagonal r) := by
  let A := S - (η : ℂ) • Matrix.diagonal r
  have hinj : Function.Injective A.toEuclideanLin := by
    intro x y hxy
    have hl := damped_lower_bound S hS η p hη hp r hr (x - y)
    have hz : A.toEuclideanLin (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    change (η * p) * ‖x - y‖ ≤ ‖A.toEuclideanLin (x - y)‖ at hl
    rw [hz, norm_zero] at hl
    have hn : ‖x - y‖ = 0 := by
      have hh : ‖x - y‖ ≤ (0 : ℝ) :=
        (mul_le_mul_iff_right₀ (mul_pos hη hp)).mp (by simpa using hl)
      exact le_antisymm hh (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y hxy
  have h : A.toEuclideanLin (WithLp.toLp 2 x) =
      A.toEuclideanLin (WithLp.toLp 2 y) := by
    change WithLp.toLp 2 (A *ᵥ x) = WithLp.toLp 2 (A *ᵥ y)
    rw [hxy]
  exact congrArg WithLp.ofLp (hinj h)

set_option maxHeartbeats 800000 in
theorem dissipative_inverse_bound_proof (S : Matrix n n ℂ) (hS : S.IsHermitian)
    (η p : ℝ) (hη : 0 < η) (hp : 0 < p) (r : n → ℂ)
    (hr : ∀ i, p ≤ (r i).im) :
    matrixOpNorm ((S - (η : ℂ) • Matrix.diagonal r)⁻¹) ≤ (η * p)⁻¹ := by
  let A := S - (η : ℂ) • Matrix.diagonal r
  have hA := damped_isUnit S hS η p hη hp r hr
  have hAd : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  change ‖A⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ (η * p)⁻¹
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have hl := damped_lower_bound S hS η p hη hp r hr (A⁻¹.toEuclideanLin x)
  have heq : A.toEuclideanLin (A⁻¹.toEuclideanLin x) = x := by
    have hm := congrArg (fun M : Matrix n n ℂ => M.toEuclideanLin x)
      (Matrix.mul_nonsing_inv A hAd)
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply, Matrix.toLpLin_one, LinearMap.id_apply] using hm
  change (η * p) * ‖A⁻¹.toEuclideanLin x‖ ≤ ‖A.toEuclideanLin (A⁻¹.toEuclideanLin x)‖ at hl
  rw [heq] at hl
  exact (le_inv_mul_iff₀ (mul_pos hη hp)).mpr hl

end AndersonAC.SolS9
noncomputable section
open AndersonAC.S9
open scoped Matrix ComplexConjugate

namespace AndersonAC.SolS9

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma activeSchur_isHermitian (H : Matrix n n ℂ) (hH : H.IsHermitian)
    (E : ℝ) (A : Finset n) : (activeSchur H E A).IsHermitian := by
  let H0 := H - (E : ℂ) • 1
  let Ac := Finset.univ \ A
  let U := H0.submatrix (fun j : Ac => (j : n)) (fun i : A => (i : n))
  have hH0 : H0.IsHermitian := hH.sub (by simp [Matrix.IsHermitian])
  have hAc : (compress Ac H0).IsHermitian := hH0.submatrix _
  have hcross : H0.submatrix (fun i : A => (i : n)) (fun j : Ac => (j : n)) = Uᴴ := by
    ext i j
    exact (hH0.apply i j).symm
  change (compress A H0 - H0.submatrix (fun i : A => (i : n))
    (fun j : Ac => (j : n)) * (compress Ac H0)⁻¹ * U).IsHermitian
  rw [hcross]
  exact (hH0.submatrix _).sub (Matrix.isHermitian_conjTranspose_mul_mul U hAc.inv)

lemma columnNormSq_eq_norm (G : Matrix n n ℂ) (i : n) :
    columnNormSq G i = ‖G.toEuclideanLin (EuclideanSpace.single i 1)‖ ^ 2 := by
  have hv : G.toEuclideanLin (EuclideanSpace.single i 1) = WithLp.toLp 2 (fun j => G j i) := by
    change WithLp.toLp 2 (G *ᵥ Pi.single i 1) = WithLp.toLp 2 (fun j => G j i)
    rw [Matrix.mulVec_single_one]
    rfl
  rw [hv, EuclideanSpace.norm_sq_eq]
  rfl

lemma norm_diagonal_apply_le (v : n → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hv : ∀ i, ‖v i‖ ≤ C) (x : EuclideanSpace ℂ n) :
    ‖(Matrix.diagonal v).toEuclideanLin x‖ ≤ C * ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [mul_pow]
  simp only [EuclideanSpace.norm_sq_eq]
  change (∑ i, ‖(Matrix.diagonal v *ᵥ WithLp.ofLp x) i‖ ^ 2) ≤ C ^ 2 * ∑ i, ‖x i‖ ^ 2
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Matrix.mulVec_diagonal, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right
    ((sq_le_sq₀ (norm_nonneg _) hC).mpr (hv i)) (sq_nonneg _)

lemma matrixImaginaryPart_diag (G : Matrix n n ℂ) (i : n) :
    matrixImaginaryPart G i i = ((G i i).im : ℂ) := by
  unfold matrixImaginaryPart
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.star_apply, smul_eq_mul]
  apply Complex.ext <;> norm_num [Complex.inv_re, Complex.inv_im, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.star_def] <;> ring

lemma weighted_ward_diag (S : Matrix n n ℂ) (hS : S.IsHermitian)
    (η : ℝ) (hη : 0 < η) (r : n → ℂ) (hr : ∀ i, 0 < (r i).im) (i : n) :
    ((S - (η : ℂ) • Matrix.diagonal r)⁻¹ i i).im =
      η * ∑ j, (r j).im * ‖(S - (η : ℂ) • Matrix.diagonal r)⁻¹ j i‖ ^ 2 := by
  let G := (S - (η : ℂ) • Matrix.diagonal r)⁻¹
  have hw := congrArg (fun M : Matrix n n ℂ => M i i)
    (damped_ward_identity_proof S hS η hη r hr)
  change matrixImaginaryPart G i i =
    ((η : ℂ) • (star G * Matrix.diagonal (fun j => ((r j).im : ℂ)) * G)) i i at hw
  rw [matrixImaginaryPart_diag] at hw
  have heq : (star G * Matrix.diagonal (fun j => ((r j).im : ℂ)) * G) i i =
      ((∑ j, (r j).im * ‖G j i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.star_apply]
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    change star (G j i) * ((r j).im : ℂ) * G j i = ((r j).im : ℂ) * (‖G j i‖ : ℂ) ^ 2
    calc
      _ = ((r j).im : ℂ) * (G j i * star (G j i)) := by ring
      _ = _ := by rw [RCLike.star_def, RCLike.mul_conj]; rfl
  rw [Matrix.smul_apply, smul_eq_mul, heq, ← Complex.ofReal_mul] at hw
  exact Complex.ofReal_injective hw


end AndersonAC.SolS9
