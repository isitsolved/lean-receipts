import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Localisation_II_Spectral_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace

namespace LocalisationII.Lattice

variable {W : ℕ → ℝ} {K : ℝ}

/-!
# The endpoint transform for the unit-hopping Jacobi half-line

The map is built from the actual operator's endpoint measure. The two
limiting operations below are in the Hilbert space, with common subsequences
used only to identify representatives almost everywhere.
-/

def basisFun (hw : ∀ j, |W j| ≤ K) (j : ℕ) : Lp ℂ 2 (spectral hw) :=
  ((spectral_gram hw).mem j).toLp _

theorem basisFun_ae (hw : ∀ j, |W j| ≤ K) (j : ℕ) :
    ∀ᵐ E ∂spectral hw, basisFun hw j E = Complex.ofReal ((jac W j).eval E) :=
  ((spectral_gram hw).mem j).coeFn_toLp

theorem basisFun_orthonormal (hw : ∀ j, |W j| ≤ K) :
    Orthonormal ℂ (basisFun hw) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [L2.inner_def]
  calc
    _ = ∫ E, (↑((jac W i).eval E * (jac W j).eval E) : ℂ) ∂spectral hw := by
      apply integral_congr_ae
      filter_upwards [basisFun_ae hw i, basisFun_ae hw j] with E hi hj
      rw [RCLike.inner_apply, hi, hj, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]
    _ = _ := by
      rw [integral_complex_ofReal, (spectral_gram hw).gram]
      split <;> simp

def transform (hw : ∀ j, |W j| ≤ K) : Space →ₗᵢ[ℂ] Lp ℂ 2 (spectral hw) :=
  (basisFun_orthonormal hw).orthogonalFamily.linearIsometry

theorem transform_site (hw : ∀ j, |W j| ≤ K) (j : ℕ) :
    transform hw (site j) = basisFun hw j := by
  rw [transform, site, OrthogonalFamily.linearIsometry_apply_single]
  change (1 : ℂ) • basisFun hw j = _
  exact one_smul _ _

theorem transform_site_ae (hw : ∀ j, |W j| ≤ K) (j : ℕ) :
    ∀ᵐ E ∂spectral hw, transform hw (site j) E = Complex.ofReal ((jac W j).eval E) := by
  rw [transform_site]
  exact basisFun_ae hw j

theorem inverse_coordinate (hw : ∀ j, |W j| ≤ K) (z : Space) (j : ℕ) :
    z j = ∫ E, transform hw z E * conj (Complex.ofReal ((jac W j).eval E)) ∂spectral hw := by
  rw [← site_inner, ← (transform hw).inner_map_map, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [transform_site_ae hw j] with E he
  rw [RCLike.inner_apply, he]

theorem ae_limit {ν : Measure ℝ} {F : ℕ → Lp ℂ 2 ν} {g : Lp ℂ 2 ν}
    {u : ℕ → ℝ → ℂ} {v : ℝ → ℂ} (hF : Tendsto F atTop (𝓝 g))
    (he : ∀ n, ∀ᵐ x ∂ν, F n x = u n x)
    (hv : ∀ᵐ x ∂ν, Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    ∀ᵐ x ∂ν, g x = v x := by
  obtain ⟨l, hl, h⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  filter_upwards [h, ae_all_iff.mpr he, hv] with x hx hxe hxv
  exact tendsto_nhds_unique hx ((hxv.comp hl.tendsto_atTop).congr'
    (Eventually.of_forall fun n => (hxe (l n)).symm))

theorem ae_limit_mul {ν : Measure ℝ} {F G : ℕ → Lp ℂ 2 ν} {f g : Lp ℂ 2 ν}
    {u : ℝ → ℂ} (hF : Tendsto F atTop (𝓝 f)) (hG : Tendsto G atTop (𝓝 g))
    (he : ∀ n, ∀ᵐ x ∂ν, G n x = u x * F n x) :
    ∀ᵐ x ∂ν, g x = u x * f x := by
  obtain ⟨l, hl, h⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  apply ae_limit (u := fun n x => u x * F (l n) x)
    (hG.comp hl.tendsto_atTop) (fun n => he (l n))
  filter_upwards [h] with x hx
  exact hx.const_mul _


theorem transform_add (hw : ∀ j, |W j| ≤ K) (z w : Space) :
    ∀ᵐ E ∂spectral hw, transform hw (z+w) E = transform hw z E + transform hw w E := by
  rw [map_add]
  exact Lp.coeFn_add _ _

theorem transform_scale (hw : ∀ j, |W j| ≤ K) (c : ℂ) (z : Space) :
    ∀ᵐ E ∂spectral hw, transform hw (c • z) E = c * transform hw z E := by
  rw [map_smul]
  exact Lp.coeFn_smul _ _

theorem transform_sum (hw : ∀ j, |W j| ≤ K) {ι : Type*} (S : Finset ι) (z : ι → Space) :
    ∀ᵐ E ∂spectral hw, transform hw (∑ j ∈ S, z j) E = ∑ j ∈ S, transform hw (z j) E := by
  rw [map_sum]
  exact Lp.coeFn_fun_finsetSum S _

theorem diagonal_site (hw : ∀ j, |W j| ≤ K) (j : ℕ) :
    ∀ᵐ E ∂spectral hw, transform hw (operator hw (site j)) E =
      (E:ℂ) * transform hw (site j) E := by
  cases j with
  | zero =>
    rw [(chain hw).first, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    filter_upwards [transform_add hw (site 1) ((W 0:ℂ) • site 0),
      transform_scale hw (W 0) (site 0), transform_site_ae hw 1,
      transform_site_ae hw 0] with E ha hb hc hd
    refine ha.trans ?_
    rw [hb, hc, hd]
    simp only [jac, eval_one, eval_sub, eval_X, eval_C]
    push_cast
    ring
  | succ j =>
    rw [(chain hw).next, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    filter_upwards [transform_add hw (site (j+2) + (W (j+1):ℂ) • site (j+1)) (site j),
      transform_add hw (site (j+2)) ((W (j+1):ℂ) • site (j+1)),
      transform_scale hw (W (j+1)) (site (j+1)), transform_site_ae hw (j+2),
      transform_site_ae hw (j+1), transform_site_ae hw j] with E ha hb hc hd he hf
    refine ha.trans ?_
    rw [hb, hc, hd, he, hf, jac, eval_sub, eval_mul, eval_sub, eval_X, eval_C]
    push_cast
    ring

theorem diagonal_single (hw : ∀ j, |W j| ≤ K) (j : ℕ) (c : ℂ) :
    ∀ᵐ E ∂spectral hw, transform hw (operator hw (lp.single 2 j c)) E =
      (E:ℂ) * transform hw (lp.single 2 j c) E := by
  have hi : (lp.single 2 j c : Space) = c • site j := by
    rw [site, ← lp.single_smul, smul_eq_mul, mul_one]
  rw [hi, map_smul]
  filter_upwards [transform_scale hw c (operator hw (site j)), diagonal_site hw j,
    transform_scale hw c (site j)] with E ha hb hc
  rw [ha, hb, hc, mul_left_comm]

theorem transform_operator (hw : ∀ j, |W j| ≤ K) (z : Space) :
    ∀ᵐ E ∂spectral hw, transform hw (operator hw z) E = (E:ℂ) * transform hw z E := by
  let u : ℕ → Space := fun j => lp.single 2 j (z j)
  let s : ℕ → Space := fun n => ∑ j ∈ Finset.range n, u j
  have hs : Tendsto s atTop (𝓝 z) := (lp.hasSum_single (by norm_num) z).tendsto_sum_nat
  apply ae_limit_mul (u := fun E => (E:ℂ))
    (((transform hw).continuous.tendsto z).comp hs)
    (((transform hw).continuous.tendsto _).comp (((operator hw).continuous.tendsto z).comp hs))
  intro n
  change ∀ᵐ E ∂spectral hw, transform hw (operator hw (∑ j ∈ Finset.range n, u j)) E =
    (E:ℂ) * transform hw (∑ j ∈ Finset.range n, u j) E
  rw [map_sum]
  filter_upwards [transform_sum hw (Finset.range n) (fun j => operator hw (u j)),
    transform_sum hw (Finset.range n) u, ae_all_iff.mpr (fun j => diagonal_single hw j (z j))]
    with E h1 h2 h3
  rw [h1, h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => h3 j

end LocalisationII.Lattice
