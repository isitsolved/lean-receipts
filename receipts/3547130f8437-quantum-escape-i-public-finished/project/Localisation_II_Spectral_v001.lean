import Localisation_II_Lattice_v001
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.InnerProductSpace.l2Space
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace ComplexOrder
open CompactlySupportedContinuousMap

open scoped CompactlySupported
/-!
# Constructing the lattice endpoint measure from the operator

For a bounded self-adjoint operator with an orthonormal Jacobi chain, apply
Riesz representation to the real vector functional on its compact spectrum.
No spectral measure or orthogonality of polynomials is assumed.
-/

namespace LocalisationII

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →L[ℂ] H} {e : ℕ → H} {U : ℕ → ℝ}

structure JacobiChain (A : H →L[ℂ] H) (e : ℕ → H) (U : ℕ → ℝ) : Prop where
  selfadj : IsSelfAdjoint A
  ortho : Orthonormal ℂ e
  first : A (e 0) = e 1 + (U 0) • e 0
  next : ∀ j : ℕ, A (e (j+1)) = e (j+2) + (U (j+1)) • e (j+1) + e j

omit [CompleteSpace H] in
private theorem subApp (F G : H →L[ℂ] H) (x : H) : (F-G) x = F x - G x := rfl
omit [CompleteSpace H] in
private theorem addApp (F G : H →L[ℂ] H) (x : H) : (F+G) x = F x + G x := rfl
omit [CompleteSpace H] in
private theorem smulApp (r : ℝ) (F : H →L[ℂ] H) (x : H) : (r • F) x = r • F x := rfl

theorem jac_action (J : JacobiChain A e U) (n : ℕ) :
    ((aeval A) (jac U n)) (e 0) = e n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [jac, map_one]; rfl
  | one =>
    rw [jac, map_sub, aeval_X, aeval_C, subApp,
      ContinuousLinearMap.algebraMap_apply, J.first, add_sub_cancel_right]
  | more j hj hk =>
    rw [jac, map_sub, map_mul, map_sub, aeval_X, aeval_C, subApp, hj]
    change (A - algebraMap ℝ (H →L[ℂ] H) (U (j+1))) ((aeval A) (jac U (j+1)) (e 0)) -
      e j = e (j+2)
    rw [hk, subApp, ContinuousLinearMap.algebraMap_apply, J.next]
    abel

def vectorState (ha : IsSelfAdjoint A) (v : H) : C_c(spectrum ℝ A, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun f => (inner ℂ v ((cfcHom (R := ℝ) ha f.toContinuousMap) v)).re
      map_add' := by
        intro f g
        change (inner ℂ v ((cfcHom (R := ℝ) ha (f.toContinuousMap + g.toContinuousMap)) v)).re =
          (inner ℂ v ((cfcHom (R := ℝ) ha f.toContinuousMap) v)).re +
          (inner ℂ v ((cfcHom (R := ℝ) ha g.toContinuousMap) v)).re
        rw [map_add, addApp, inner_add_right, Complex.add_re]
      map_smul' := by
        intro r f
        change (inner ℂ v ((cfcHom (R := ℝ) ha (r • f.toContinuousMap)) v)).re =
          r • (inner ℂ v ((cfcHom (R := ℝ) ha f.toContinuousMap) v)).re
        rw [map_smul, smulApp,
          RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_right, Complex.smul_re] }
    (by
      intro f hf
      have hh : 0 ≤ cfcHom (R := ℝ) ha f.toContinuousMap := by
        simpa only [map_zero] using cfcHom_mono (R := ℝ) ha
          (show (0 : C(spectrum ℝ A, ℝ)) ≤ f.toContinuousMap from fun x => hf x)
      exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hh).re_inner_nonneg_right v)

def endpointMeasure (ha : IsSelfAdjoint A) (v : H) : Measure ℝ :=
  (RealRMK.rieszMeasure (vectorState ha v)).map (fun x : spectrum ℝ A => (x:ℝ))

instance endpoint_finite (ha : IsSelfAdjoint A) (v : H) :
    IsFiniteMeasure (endpointMeasure ha v) := by
  unfold endpointMeasure
  infer_instance

theorem vector_integral (ha : IsSelfAdjoint A) (v : H) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x, f x ∂endpointMeasure ha v) = (inner ℂ v (cfc f A v)).re := by
  let g : C(spectrum ℝ A, ℝ) := ⟨fun x => f x, hf.comp continuous_subtypeVal⟩
  let k : C_c(spectrum ℝ A, ℝ) := continuousMapEquiv g
  rw [endpointMeasure, integral_map_of_stronglyMeasurable measurable_subtypeVal
    hf.stronglyMeasurable, cfc_apply f A ha hf.continuousOn]
  exact RealRMK.integral_rieszMeasure (vectorState ha v) k

theorem vector_polynomial (ha : IsSelfAdjoint A) (v : H) (p : ℝ[X]) :
    (∫ x, p.eval x ∂endpointMeasure ha v) = (inner ℂ v ((aeval A) p v)).re := by
  rw [vector_integral ha v _ p.continuous, cfc_polynomial p A ha]

theorem endpoint_ae (ha : IsSelfAdjoint A) (v : H) :
    ∀ᵐ x ∂endpointMeasure ha v, x ∈ spectrum ℝ A := by
  rw [endpointMeasure, ae_map_iff (p := fun x => x ∈ spectrum ℝ A) measurable_subtypeVal.aemeasurable
    (spectrum.isCompact ℝ A).measurableSet]
  exact Eventually.of_forall fun x => x.property

theorem endpoint_jacobi (J : JacobiChain A e U) :
    JacobiMeasure U (endpointMeasure J.selfadj (e 0)) := by
  constructor
  · intro j
    have hc := Complex.continuous_ofReal.comp (jac U j).continuous
    obtain ⟨K, hK⟩ := (spectrum.isCompact ℝ A).exists_bound_of_continuousOn hc.continuousOn
    exact MemLp.of_bound hc.aestronglyMeasurable K
      ((endpoint_ae J.selfadj (e 0)).mono hK)
  intro i j
  have ht : IsSelfAdjoint (aeval A (jac U i)) := by
    rw [← cfc_polynomial (jac U i) A J.selfadj,
      cfc_apply _ _ J.selfadj (jac U i).continuous.continuousOn]
    exact cfcHom_predicate J.selfadj _
  have hm := vector_polynomial J.selfadj (e 0) (jac U i * jac U j)
  simp only [eval_mul, map_mul] at hm
  rw [hm]
  change (inner ℂ (e 0) (aeval A (jac U i) (aeval A (jac U j) (e 0)))).re = _
  have eq : inner ℂ (e 0) (aeval A (jac U i) (e j)) = inner ℂ (aeval A (jac U i) (e 0)) (e j) :=
    (ht.isSymmetric (e 0) (e j)).symm
  rw [jac_action J, eq, jac_action J, orthonormal_iff_ite.mp J.ortho i j]
  split <;> simp

theorem spectral_lattice_limit (J : JacobiChain A e U) {ν : Measure ℝ}
    (hν : ν ≤ endpointMeasure J.selfadj (e 0)) (hac : ν ≪ volume)
    {h : ℝ → ℂ} (hh : MemLp h 2 ν) {R : ℝ → ℝ} (hR : ∀ t, 0 ≤ R t)
    (hr : Tendsto (fun t => R t / |t|) (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun t => envelope ν h t (latticeBall U ⌊R t⌋₊)) (cocompact ℝ) (𝓝 0) := by
  let : IsFiniteMeasure ν := isFiniteMeasure_of_le _ hν
  exact lattice_limit (endpoint_jacobi J) hν hac hh hR hr

namespace Lattice

abbrev Space := lp (fun _ : ℕ => ℂ) 2

def site (j : ℕ) : Space := lp.single 2 j (1:ℂ)

theorem site_val (j k : ℕ) : site j k = if k = j then 1 else 0 := by
  by_cases h : k = j
  · subst k; exact (lp.single_apply_self ..).trans (ite_eq_left rfl).symm
  · exact (lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 j (1:ℂ) h).trans (ite_eq_right h).symm

theorem site_inner (j : ℕ) (z : Space) : inner ℂ (site j) z = z j := by
  rw [site, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]

theorem site_ortho : Orthonormal ℂ site := by
  rw [orthonormal_iff_ite]
  exact fun i j => (site_inner i (site j)).trans (site_val j i)

private theorem weighted_mem {K : ℝ} {w : ℕ → ℝ}
    (hw : ∀ j, |w j| ≤ K) {u : ℕ → ℕ} (hu : Function.Injective u) (z : Space) :
    Memℓp (fun j => (w j : ℂ)*z (u j)) 2 := by
  have ht := (lp.memℓp z).summable (by norm_num)
  apply memℓp_gen
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at ht ⊢
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _
    ((ht.comp_injective hu).mul_left (K^2))
  intro j
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hw j) 2) (sq_nonneg _)

def weighted {K : ℝ} {w : ℕ → ℝ} (hw : ∀ j, |w j| ≤ K)
    {u : ℕ → ℕ} (hu : Function.Injective u) : Space →L[ℂ] Space :=
  LinearMap.mkContinuous
    ({ toFun := fun z => ⟨fun j => (w j : ℂ)*z (u j), weighted_mem hw hu z⟩
       map_add' := by
         intro a b
         apply lp.ext
         funext j
         exact mul_add _ (a (u j)) (b (u j))
       map_smul' := by
         intro c a
         apply lp.ext
         funext j
         exact mul_left_comm (w j : ℂ) c (a (u j)) } : Space →ₗ[ℂ] Space)
    K (by
      intro z
      have hK := (abs_nonneg _).trans (hw 0)
      apply lp.norm_le_of_forall_sum_le (by norm_num) (mul_nonneg hK (norm_nonneg _))
      intro S
      change (∑ j ∈ S, ‖(w j : ℂ) * z (u j)‖ ^ (2 : ℝ≥0∞).toReal) ≤ _
      have ht := lp.sum_rpow_le_norm_rpow (by norm_num) z (S.image u)
      rw [Finset.sum_image hu.injOn] at ht
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, mul_pow, norm_mul,
        Complex.norm_real, Real.norm_eq_abs] at ht ⊢
      apply le_trans _ (mul_le_mul_of_nonneg_left ht (sq_nonneg K))
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hw j) 2) (sq_nonneg _))

def left : Space →L[ℂ] Space :=
  weighted (K := 1) (w := fun _ => 1) (by simp) Nat.succ_injective

theorem left_val (z : Space) (k : ℕ) : left z k = z (k+1) := by
  change ((1:ℝ):ℂ) * z (k+1) = _
  simp

theorem right_site (j : ℕ) : star left (site j) = site (j+1) := by
  apply lp.ext
  funext k
  rw [← site_inner, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, site_inner, left_val]
  simp only [site_val, apply_ite (starRingEnd ℂ), map_one, map_zero]
  simp [eq_comm]

theorem left_site_zero : left (site 0) = 0 := by
  apply lp.ext
  funext k
  rw [left_val, site_val, ite_eq_right (Nat.succ_ne_zero k)]
  rfl

theorem left_site_succ (j : ℕ) : left (site (j+1)) = site j := by
  apply lp.ext
  funext k
  rw [left_val, site_val, site_val]
  simp

variable {K : ℝ} {W : ℕ → ℝ}

def diagonal (hw : ∀ j, |W j| ≤ K) := weighted hw Function.injective_id

theorem diag_self (hw : ∀ j, |W j| ≤ K) : IsSelfAdjoint (diagonal hw) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro j
  change inner ℂ ((W j : ℂ) * x j) (y j) = inner ℂ (x j) ((W j : ℂ) * y j)
  rw [RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem diag_site (hw : ∀ j, |W j| ≤ K) (j : ℕ) : diagonal hw (site j) = W j • site j := by
  apply lp.ext
  funext k
  change (W k : ℂ) * site j k = W j • site j k
  rw [Complex.real_smul, site_val]
  split <;> simp_all

def operator (hw : ∀ j, |W j| ≤ K) : Space →L[ℂ] Space :=
  left + star left + diagonal hw

theorem chain (hw : ∀ j, |W j| ≤ K) : JacobiChain (operator hw) site W where
  selfadj := (show IsSelfAdjoint (left + star left) by
    rw [IsSelfAdjoint, star_add, star_star, add_comm]).add (diag_self hw)
  ortho := site_ortho
  first := by
    rw [operator, addApp, addApp, left_site_zero, zero_add, right_site, diag_site]
  next := by
    intro j
    rw [operator, addApp, addApp, left_site_succ, right_site, diag_site]
    abel

/-- The scalar measure built from the actual unit-hopping operator. -/
def spectral (hw : ∀ j, |W j| ≤ K) := endpointMeasure (chain hw).selfadj (site 0)

theorem spectral_gram (hw : ∀ j, |W j| ≤ K) : JacobiMeasure W (spectral hw) :=
  endpoint_jacobi (chain hw)

theorem limit (hw : ∀ j, |W j| ≤ K) {ν : Measure ℝ} (hν : ν ≤ spectral hw)
    (hac : ν ≪ volume) {h : ℝ → ℂ} (hh : MemLp h 2 ν)
    {R : ℝ → ℝ} (hR : ∀ t, 0 ≤ R t)
    (hr : Tendsto (fun t => R t / |t|) (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun t => envelope ν h t (latticeBall W ⌊R t⌋₊)) (cocompact ℝ) (𝓝 0) :=
  spectral_lattice_limit (chain hw) hν hac hh hR hr

end Lattice

end LocalisationII
