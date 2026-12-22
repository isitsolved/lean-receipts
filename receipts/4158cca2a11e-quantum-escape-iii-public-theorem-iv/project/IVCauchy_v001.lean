module
public import IVWard_v001
@[expose] public section
/- Adaptations from Yao Xu, anderson-ac-lean4 27247591f6ccabad193e530c2babcffe4fc7fd96,
   S9Fin/{Algebra,Dissipative,Columns,Scalar} and S9FiniteAvg/{Kernel,RankOne}.
   Apache-2.0. Selected statements for a conditional averaging proof. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open MeasureTheory OAI.Anderson AndersonAC.S9
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace AndersonAC.SolS9

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma measurable_matrix_inverse : Measurable (fun M : Matrix n n ℂ => M⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact continuous_id.matrix_det.measurable.inv.smul
    continuous_id.matrix_adjugate.measurable

lemma scalarQ_measurable {Ξ : Type*} [MeasurableSpace Ξ]
    (H : Ξ → Matrix n n ℂ) (hH : Measurable H) (E η : ℝ) (i : n) :
    Measurable (fun ω => scalarQ (H ω) E η i) := by
  unfold scalarQ matrixResolvent
  exact Complex.measurable_im.comp
    ((measurable_matrix_inverse.comp (hH.sub measurable_const)).eval_matrix)

lemma scalar_damped_matrix_eq (H : Matrix n n ℂ) (E η : ℝ) :
    H - ((E : ℂ) + η * Complex.I) • 1 =
      (H - (E : ℂ) • 1) - (η : ℂ) • Matrix.diagonal (fun _ : n => Complex.I) := by
  ext i j
  by_cases hij : i = j <;>
    simp [Matrix.one_apply, Matrix.diagonal_apply, hij, smul_eq_mul] <;> ring

lemma scalarQ_eq_ward (H : Matrix n n ℂ) (hH : H.IsHermitian)
    (E η : ℝ) (hη : 0 < η) (i : n) :
    scalarQ H E η i = η * columnNormSq (matrixResolvent H E η) i := by
  have hw := weighted_ward_diag (H - (E : ℂ) • 1)
    (hH.sub (by simp [Matrix.IsHermitian])) η hη (fun _ : n => Complex.I)
    (by simp) i
  simpa only [scalarQ, matrixResolvent, scalar_damped_matrix_eq, Complex.I_im,
    one_mul, columnNormSq] using hw

lemma scalarQ_nonneg (H : Matrix n n ℂ) (hH : H.IsHermitian)
    (E η : ℝ) (hη : 0 < η) (i : n) : 0 ≤ scalarQ H E η i := by
  rw [scalarQ_eq_ward H hH E η hη i]
  exact mul_nonneg hη.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma scalarQ_zero (H : Matrix n n ℂ) (hH : H.IsHermitian) (E : ℝ) (i : n) :
    scalarQ H E 0 i = 0 := by
  have hG : (matrixResolvent H E 0).IsHermitian := by
    simpa [matrixResolvent] using (hH.sub (by simp [Matrix.IsHermitian])).inv
  have hh := congrArg Complex.im (hG.apply i i)
  unfold scalarQ
  simp at hh
  linarith

lemma matrixResolvent_star (H : Matrix n n ℂ) (hH : H.IsHermitian) (E η : ℝ) :
    matrixResolvent H E (-η) = star (matrixResolvent H E η) := by
  unfold matrixResolvent
  rw [Matrix.nonsing_inv_eq_ringInverse, Matrix.nonsing_inv_eq_ringInverse,
    ← Ring.inverse_star]
  congr 1
  simp only [star_sub, star_smul, star_one, hH.star_eq]
  congr 2
  simp

lemma matrixResolvent_norm_pos (H : Matrix n n ℂ) (hH : H.IsHermitian)
    (E η : ℝ) (hη : 0 < η) : matrixOpNorm (matrixResolvent H E η) ≤ η⁻¹ := by
  have hb := dissipative_inverse_bound_proof (H - (E : ℂ) • 1)
    (hH.sub (by simp [Matrix.IsHermitian])) η 1 hη zero_lt_one
    (fun _ : n => Complex.I) (by simp)
  simpa only [matrixResolvent, scalar_damped_matrix_eq, mul_one] using hb


end AndersonAC.SolS9
noncomputable section
open MeasureTheory OAI.Anderson AndersonAC.S9
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace AndersonAC.SolS9

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma matrix_entry_norm_le (G : Matrix n n ℂ) (i j : n) :
    ‖G j i‖ ≤ matrixOpNorm G := by
  let ei : EuclideanSpace ℂ n := EuclideanSpace.single i 1
  have heq : G.toEuclideanLin ei = WithLp.toLp 2 (fun j => G j i) := by
    change WithLp.toLp 2 (G *ᵥ Pi.single i 1) = _
    rw [Matrix.mulVec_single_one]
    rfl
  calc
    ‖G j i‖ ≤ ‖G.toEuclideanLin ei‖ := by
      rw [heq]
      change ‖(WithLp.toLp 2 (fun k => G k i) : EuclideanSpace ℂ n) j‖ ≤
        ‖(WithLp.toLp 2 (fun k => G k i) : EuclideanSpace ℂ n)‖
      exact PiLp.norm_apply_le _ _
    _ ≤ matrixOpNorm G * ‖ei‖ := G.toEuclideanLin.toContinuousLinearMap.le_opNorm _
    _ = matrixOpNorm G := by simp [ei]


end AndersonAC.SolS9
noncomputable section
open MeasureTheory OAI.Anderson

namespace AndersonAC.SolS9

lemma cauchy_interval_integral_bound (c a γ : ℝ) (hc : 0 < c) (_hγ : 0 < γ) :
    (∫ x in (-1 : ℝ)..1, γ / ((c * x + a) ^ 2 + γ ^ 2)) ≤ Real.pi / c := by
  rw [intervalIntegral.integral_comp_mul_add
    (f := fun y : ℝ => γ / (y ^ 2 + γ ^ 2)) hc.ne' a]
  have hden : (fun y : ℝ => γ / (y ^ 2 + γ ^ 2)) =
      fun y => γ / (γ ^ 2 + y ^ 2) := by
    funext y
    congr 1
    ring
  rw [hden, integral_div_sq_add_sq]
  have hlow : -(Real.pi / 2) < Real.arctan ((c * -1 + a) / γ) :=
    Real.neg_pi_div_two_lt_arctan _
  have hupp : Real.arctan ((c * 1 + a) / γ) < Real.pi / 2 :=
    Real.arctan_lt_pi_div_two _
  have hdiff : Real.arctan ((c * 1 + a) / γ) -
      Real.arctan ((c * -1 + a) / γ) ≤ Real.pi := by
    linarith
  have hcpos : 0 ≤ c⁻¹ := (inv_pos.mpr hc).le
  rw [smul_eq_mul]
  calc
    c⁻¹ * (Real.arctan ((c * 1 + a) / γ) -
        Real.arctan ((c * -1 + a) / γ)) ≤ c⁻¹ * Real.pi :=
      mul_le_mul_of_nonneg_left hdiff hcpos
    _ = Real.pi / c := by rw [div_eq_mul_inv]; ring

lemma uniformSite_cauchy_integral_bound (c a γ : ℝ) (hc : 0 < c) (hγ : 0 < γ) :
    (∫ s : SingleSite, γ / ((c * (s : ℝ) + a) ^ 2 + γ ^ 2) ∂uniformSite) ≤
      Real.pi / (2 * c) := by
  let f : ℝ → ℝ := fun x => γ / ((c * x + a) ^ 2 + γ ^ 2)
  have hfcont : Continuous f := by
    dsimp [f]
    have hd : ∀ x : ℝ, (c * x + a) ^ 2 + γ ^ 2 ≠ 0 := by
      intro x
      positivity
    exact continuous_const.div (by fun_prop) hd
  have hfmap : AEStronglyMeasurable f
      (uniformSite.map (fun s : SingleSite => (s : ℝ))) :=
    hfcont.aestronglyMeasurable
  have hrestrict : volume.restrict (Set.Icc (-1 : ℝ) 1) =
      volume.restrict (Set.Ioc (-1 : ℝ) 1) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
  calc
    (∫ s : SingleSite, f s ∂uniformSite) =
        ∫ x : ℝ, f x ∂uniformSite.map (fun s : SingleSite => (s : ℝ)) := by
      symm
      exact MeasureTheory.integral_map measurable_subtype_coe.aemeasurable hfmap
    _ = ((2 : ENNReal)⁻¹).toReal * (∫ x : ℝ, f x ∂volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
      rw [uniformSite_map_val, MeasureTheory.integral_smul_measure, smul_eq_mul]
    _ = (1 / 2) * (∫ x in (-1 : ℝ)..1, f x) := by
      rw [show ((2 : ENNReal)⁻¹).toReal = (1 / 2 : ℝ) by norm_num,
        show volume.restrict (Set.Icc (-1 : ℝ) 1) =
          volume.restrict (Set.Ioc (-1 : ℝ) 1) from hrestrict,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    _ ≤ (1 / 2) * (Real.pi / c) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact cauchy_interval_integral_bound c a γ hc hγ
    _ = Real.pi / (2 * c) := by field_simp

end AndersonAC.SolS9
noncomputable section
open AndersonAC.S9
open scoped Matrix ComplexConjugate

namespace AndersonAC.SolS9

variable {n : Type*} [Fintype n] [DecidableEq n]

def siteProjection (i : n) : Matrix n n ℂ :=
  Matrix.diagonal (fun j => if j = i then 1 else 0)

lemma siteProjection_mul_entry (X Y : Matrix n n ℂ) (i : n) :
    (X * siteProjection i * Y) i i = X i i * Y i i := by
  unfold siteProjection
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  simp

lemma inverse_rank_one_diagonal (A B : Matrix n n ℂ) (i : n) (α : ℂ)
    (hA : IsUnit A) (hB : IsUnit B)
    (hBA : B = A + α • siteProjection i) (h0 : A⁻¹ i i ≠ 0) :
    B⁻¹ i i = (α + (A⁻¹ i i)⁻¹)⁻¹ := by
  have hinv := Matrix.inv_sub_inv (A := A) (B := B) (iff_of_true hA hB)
  have hBsub : B - A = α • siteProjection i := by rw [hBA]; abel
  rw [hBsub] at hinv
  have hdiag := congrArg (fun M : Matrix n n ℂ => M i i) hinv
  have hmul : (A⁻¹ * (α • siteProjection i) * B⁻¹) i i =
      α * (A⁻¹ i i) * (B⁻¹ i i) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    rw [siteProjection_mul_entry]
    ring
  rw [hmul] at hdiag
  let g₀ := A⁻¹ i i
  let g := B⁻¹ i i
  have hg₀ : g₀ ≠ 0 := by simpa [g₀] using h0
  have hsum : g₀ = (1 + α * g₀) * g := by
    dsimp [g₀, g] at hdiag ⊢
    calc
      A⁻¹ i i = (A⁻¹ i i - B⁻¹ i i) + B⁻¹ i i := by ring
      _ = α * (A⁻¹ i i) * (B⁻¹ i i) + B⁻¹ i i := by rw [hdiag]
      _ = (1 + α * (A⁻¹ i i)) * (B⁻¹ i i) := by ring
  have hprod : (α + g₀⁻¹) * g = 1 := by
    field_simp [hg₀]
    linear_combination -hsum
  rw [eq_inv_of_mul_eq_one_left hprod, inv_inv]

lemma matrixResolvent_diagonal_im_pos (H : Matrix n n ℂ) (hH : H.IsHermitian)
    (E η : ℝ) (hη : 0 < η) (i : n) :
    0 < (matrixResolvent H E η i i).im := by
  let A := H - ((E : ℂ) + η * Complex.I) • 1
  have hA : IsUnit A := by
    dsimp [A]
    rw [scalar_damped_matrix_eq]
    exact damped_isUnit (H - (E : ℂ) • 1)
      (hH.sub (by simp [Matrix.IsHermitian])) η 1 hη zero_lt_one
      (fun _ : n => Complex.I) (by norm_num)
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hmul := Matrix.mul_nonsing_inv A hdet
  have hentry : (∑ j, A i j * A⁻¹ j i) = 1 := by
    have hh := congrArg (fun M : Matrix n n ℂ => M i i) hmul
    simpa [Matrix.mul_apply, Matrix.one_apply] using hh
  have hsome : ∃ j, A⁻¹ j i ≠ 0 := by
    by_contra h
    push Not at h
    have hz : (∑ j, A i j * A⁻¹ j i) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [h j]
      simp
    rw [hz] at hentry
    norm_num at hentry
  obtain ⟨j, hj⟩ := hsome
  have hterm : 0 < ‖A⁻¹ j i‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hj)
  have hsum : 0 < ∑ k, ‖A⁻¹ k i‖ ^ 2 :=
    lt_of_lt_of_le hterm
      (Finset.single_le_sum (fun k hk => sq_nonneg (‖A⁻¹ k i‖)) (Finset.mem_univ j))
  have hcol : 0 < columnNormSq (matrixResolvent H E η) i := by
    simpa [columnNormSq, matrixResolvent, A] using hsum
  have hq : 0 < scalarQ H E η i := by
    rw [scalarQ_eq_ward H hH E η hη i]
    exact mul_pos hη hcol
  simpa [scalarQ] using hq

lemma matrixResolvent_add_siteProjection_diagonal
    (H H' : Matrix n n ℂ) (hH : H.IsHermitian) (hH' : H'.IsHermitian)
    (E η : ℝ) (hη : 0 < η) (α : ℂ) (i : n)
    (hpert : H' = H + α • siteProjection i) :
    matrixResolvent H' E η i i =
      ((matrixResolvent H E η i i)⁻¹ + α)⁻¹ := by
  let A := H - ((E : ℂ) + η * Complex.I) • 1
  let B := H' - ((E : ℂ) + η * Complex.I) • 1
  have hA : IsUnit A := by
    dsimp [A]
    rw [scalar_damped_matrix_eq]
    exact damped_isUnit (H - (E : ℂ) • 1)
      (hH.sub (by simp [Matrix.IsHermitian])) η 1 hη zero_lt_one
      (fun _ : n => Complex.I) (by norm_num)
  have hB : IsUnit B := by
    dsimp [B]
    rw [scalar_damped_matrix_eq]
    exact damped_isUnit (H' - (E : ℂ) • 1)
      (hH'.sub (by simp [Matrix.IsHermitian])) η 1 hη zero_lt_one
      (fun _ : n => Complex.I) (by norm_num)
  have hBA : B = A + α • siteProjection i := by
    ext j k
    simp [A, B, hpert, siteProjection, Matrix.diagonal_apply] <;> ring
  have h0 : A⁻¹ i i ≠ 0 := by
    have hp := matrixResolvent_diagonal_im_pos H hH E η hη i
    have hpeq : A⁻¹ = matrixResolvent H E η := rfl
    rw [← hpeq] at hp
    intro hz
    rw [hz] at hp
    norm_num at hp
  have h := inverse_rank_one_diagonal A B i α hA hB hBA h0
  simpa [A, B, matrixResolvent, add_comm] using h

lemma matrixResolvent_inverse_diagonal_im_neg (H : Matrix n n ℂ)
    (hH : H.IsHermitian) (E η : ℝ) (hη : 0 < η) (i : n) :
    0 < -((matrixResolvent H E η i i)⁻¹).im := by
  have hpos := matrixResolvent_diagonal_im_pos H hH E η hη i
  have hne : matrixResolvent H E η i i ≠ 0 := by
    intro hz
    rw [hz] at hpos
    norm_num at hpos
  have hnorm : 0 < Complex.normSq (matrixResolvent H E η i i) :=
    Complex.normSq_pos.mpr hne
  rw [Complex.inv_im]
  exact neg_pos.mpr (div_neg_of_neg_of_pos (by linarith) hnorm)

lemma scalarQ_rankOne_cauchy_kernel
    (H H' : Matrix n n ℂ) (hH : H.IsHermitian) (hH' : H'.IsHermitian)
    (E η a : ℝ) (hη : 0 < η) (i : n)
    (hpert : H' = H + (a : ℂ) • siteProjection i) :
    scalarQ H' E η i =
      (-((matrixResolvent H E η i i)⁻¹).im) /
        ((a + (matrixResolvent H E η i i)⁻¹).re ^ 2 +
          ((matrixResolvent H E η i i)⁻¹).im ^ 2) := by
  rw [scalarQ, matrixResolvent_add_siteProjection_diagonal H H' hH hH' E η hη
    (a : ℂ) i hpert]
  let z := (matrixResolvent H E η i i)⁻¹
  change ((z + (a : ℂ))⁻¹).im = -z.im / ((a + z.re) ^ 2 + z.im ^ 2)
  rw [Complex.inv_im, Complex.normSq_apply]
  simp [Complex.add_re, Complex.add_im]
  ring

end AndersonAC.SolS9
