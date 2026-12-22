import Localisation_II_GraphUpper_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {W : ℝ → ℝ} {M R : ℝ} {z y : Line} {p q : Space}
  {A : Line →ₗ.[ℂ] Line} {U : ℝ → Line →L[ℂ] Line}

theorem swap_re {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x y : H) :
    (⟪x,y⟫_ℂ).re = (⟪y,x⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _

theorem sq_diff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x y : H) :
    ‖x-y‖^2 = ‖x‖^2 + ‖y‖^2 - 2 * (⟪x,y⟫_ℂ).re := by
  rw [← real_sq,inner_sub_left,inner_sub_right,inner_sub_right,Complex.sub_re,
    Complex.sub_re,Complex.sub_re,real_sq,real_sq,swap_re y x]
  ring

theorem side_trial {x y w r : Space} {a b c : ℂ} (h : Potential W M)
    (hz : WeakSide h x y p a b) (ht : First w r c) :
    2 * ((⟪w,y⟫_ℂ).re + M * (⟪w,x⟫_ℂ).re) ≤
      sideEnergy h w r + sideEnergy h x p + 2 * (b * conj c).re := by
  have hl := (sq_nonneg _).trans (side_floor h (w-x) (r-p))
  rw [sideEnergy,sq_diff,sq_diff,map_sub,inner_sub_left,inner_sub_right,inner_sub_right,
    Complex.sub_re,Complex.sub_re,Complex.sub_re,swap_re x (potential h w),← pot_symm h x w] at hl
  rw [hz.2 _ _ _ ht,Complex.add_re,Complex.add_re,sideEnergy,sideEnergy]
  linarith

theorem trial (hm : Measurable W) (hw : ∀ x, |W x| ≤ M) (hA : Realization W A)
    (hz : FormData z p q) (u : A.domain) :
    2 * ((⟪z,A u⟫_ℂ).re + M * (⟪z,(u:Line)⟫_ℂ).re) ≤ form hm hw z p q + cost M u (A u) := by
  obtain ⟨c,hp,hq⟩ := hz
  obtain ⟨r,s,a,b,hr,hs,he⟩ := action hm hw hA u
  have hn := side_trial _ hs hq
  rw [neg_mul,Complex.neg_re] at hn
  rw [he,form,form,inner_split,inner_split z (u:Line),Complex.add_re,Complex.add_re]
  linarith [side_trial _ hr hp,hn]

theorem recover_bound (hm : Measurable W) (hw : ∀ x, |W x| ≤ M)
    (ha : IsSelfAdjoint A) (hA : Realization W A)
    (hz : FormData z p q) (r : ℝ) (hr : 1 ≤ r) :
    ∃ u : A.domain, cost M u (A u) ≤ form hm hw z p q ∧
      ‖z-(u:Line)‖^2 ≤ form hm hw z p q / r := by
  have hl := lower_shift (show M+1 ≤ M+r by linarith) (coupled_lower hm hw hA)
  obtain ⟨T,hT⟩ := inverse_exists ha hl (by rwa [Complex.conj_ofReal])
  obtain ⟨u,hu,he⟩ := hT.1 ((r:ℂ) • z)
  rw [← hu] at he
  have h := trial hm hw hA hz u
  have hb : cost M u (A u) + 2*r*‖z-(u:Line)‖^2 ≤ form hm hw z p q := by
    unfold cost at h ⊢
    rw [sq_diff]
    simp only [he,inner_sub_right,inner_smul_right,Complex.sub_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,real_sq,swap_re (u:Line) z] at h ⊢
    linarith
  have hn : 0 ≤ cost M u (A u) := by
    unfold cost
    linarith [coupled_lower hm hw hA u]
  have hp : 0 ≤ r * ‖z-(u:Line)‖^2 := mul_nonneg (by linarith) (sq_nonneg _)
  refine ⟨u,by linarith,(le_div_iff₀ (by linarith : 0 < r)).mpr ?_⟩
  linarith

theorem form_approx (hm : Measurable W) (hw : ∀ x, |W x| ≤ M)
    (ha : IsSelfAdjoint A) (hA : Realization W A)
    (hz : FormData z p q) :
    ∃ u : ℕ → A.domain, Tendsto (fun n => (u n:Line)) atTop (𝓝 z) ∧
      ∀ n, cost M (u n) (A (u n)) ≤ form hm hw z p q := by
  choose u hu hv using fun n : ℕ =>
    recover_bound hm hw ha hA hz (n+1) (by simp)
  refine ⟨u,?_,hu⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hl := ((tendsto_const_nhds (x := form hm hw z p q)).div_atTop ht).sqrt
  rw [Real.sqrt_zero] at hl
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hl
  rw [dist_comm,dist_eq_norm]
  exact Real.le_sqrt_of_sq_le (hv n)

theorem clip_form (hm : Measurable W) (hw : ∀ x, |W x| ≤ M)
    (ha : IsSelfAdjoint A) (hA : Realization W A) (hu : Dynamics U) (hg : Generates A U)
    (hz : FormData z p q) (hR : 0 ≤ R) (t : ℝ) :
    ‖clipX hR (U t z)‖ ≤ ‖clipX hR z‖ + 2 * |t| * √(form hm hw z p q) := by
  obtain ⟨u,hl,he⟩ := form_approx hm hw ha hA hz
  have hc := (clipX hR).continuous
  refine le_of_tendsto_of_tendsto
    (hc.continuousAt.tendsto.comp ((U t).continuous.continuousAt.tendsto.comp hl)).norm
    ((hc.continuousAt.tendsto.comp hl).norm.add_const _) (Eventually.of_forall fun n => ?_)
  exact (clip_graph hm hw ha hA hu hg (u n) hR t).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (he n)) (by positivity)) _)

end LocalisationII.Separation
