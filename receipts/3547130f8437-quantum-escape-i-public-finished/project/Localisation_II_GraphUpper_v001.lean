import Localisation_II_DomainFlow_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {W : ℝ → ℝ} {M R : ℝ} {z y : Line} {p q : Space}
  {A : Line →ₗ.[ℂ] Line} {U : ℝ → Line →L[ℂ] Line}

section Generic
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : H →ₗ.[ℂ] H} {V : ℝ → H →L[ℂ] H}

omit [CompleteSpace H] in
theorem scalar_forget (F : H →L[ℂ] H) (x : H) :
    F.restrictScalars ℝ x = F x := rfl

theorem flow_graph (ha : IsSelfAdjoint B) (hu : Dynamics V) (hg : Generates B V)
    (u : B.domain) (t : ℝ) :
    (∃ v : B.domain, (v : H) = V t u ∧ B v = V t (B u)) ∧
    HasDerivAt (fun s => V s (u : H)) ((-Complex.I) • V t (B u)) t := by
  have hd := ((V t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hg u)
  simp only [Function.comp_def,scalar_forget,map_smul,← hu.add] at hd
  constructor
  · apply generator_graph ha hu hg
    simpa only [← hu.add,add_comm t] using hd
  have hs : HasDerivAt (fun s => s-t) 1 t := (hasDerivAt_id' t).sub_const t
  have ht := hd
  rw [← sub_self t] at ht
  simpa only [Function.comp_def,one_smul,add_comm t,sub_add_cancel] using ht.scomp (h := fun s => s-t) t hs

omit [CompleteSpace H] in
theorem flow_sq {f : ℝ → H} {y : H} {t : ℝ} (F : H →L[ℂ] H)
    (hd : HasDerivAt f (-Complex.I • y) t) :
    HasDerivAt (fun s => ‖F (f s)‖^2) (2 * (⟪F (f t),F y⟫_ℂ).im) t := by
  have hh := (F.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd
  have ht := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hh.inner ℂ hh)
  simp only [Function.comp_def,scalar_forget,map_smul,Complex.reCLM_apply,real_sq,
    Complex.add_re] at ht
  rw [show (⟪-Complex.I • F y,F (f t)⟫_ℂ).re = (⟪F (f t),-Complex.I • F y⟫_ℂ).re from
    inner_re_symm (𝕜 := ℂ) _ _,← two_mul,inner_smul_right,neg_mul,Complex.neg_re,
    Complex.I_mul_re,neg_neg] at ht
  exact ht
end Generic

theorem clip_sq_deriv (hm : Measurable W) (hw : ∀ x, |W x| ≤ M)
    (ha : IsSelfAdjoint A) (hA : Realization W A) (hu : Dynamics U) (hg : Generates A U)
    (u : A.domain) (hR : 0 ≤ R) (t : ℝ) :
    ∃ d : ℝ, HasDerivAt (fun s => ‖clipX hR (U s u)‖^2) d t ∧
      |d| ≤ 4 * ‖clipX hR (U t u)‖ * √(cost M u (A u)) := by
  obtain ⟨⟨v,hv,hv'⟩,hd⟩ := flow_graph ha hu hg u t
  refine ⟨_,flow_sq (clipX hR) hd,?_⟩
  have hf := flux hm hw hA v hR
  rw [hv,hv',cost,hu.isom,group_norm hu] at hf
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  unfold cost
  linarith

theorem sqrt_growth {f : ℝ → ℝ} {K : ℝ} (hn : ∀ t, 0 ≤ f t) (hk : 0 ≤ K)
    (hd : ∀ t, ∃ d : ℝ, HasDerivAt (fun s => f s ^ 2) d t ∧ |d| ≤ 4 * f t * K)
    (t : ℝ) : f t ≤ f 0 + 2 * |t| * K := by
  choose d hd hb using hd
  have aux (ε : ℝ) (he : 0 < ε) :
      √(f t ^ 2 + ε) ≤ √(f 0 ^ 2 + ε) + 2 * |t| * K := by
    have hh (s : ℝ) := ((hd s).add_const ε).sqrt (by dsimp; positivity)
    have hl (s : ℝ) (_ : s ∈ (univ : Set ℝ)) :
        ‖d s / (2 * √(f s ^ 2 + ε))‖ ≤ 2 * K := by
      rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < 2 * √(f s ^ 2 + ε)),
        div_le_iff₀ (by positivity)]
      have hf := Real.sqrt_le_sqrt (show f s ^ 2 ≤ f s ^ 2 + ε by linarith)
      rw [Real.sqrt_sq (hn s)] at hf
      nlinarith [hb s,mul_le_mul_of_nonneg_right hf hk]
    have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (hh s).hasDerivWithinAt) hl (mem_univ 0) (mem_univ t)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero] at h
    linarith [(le_abs_self _).trans h]
  have hlim (s : ℝ) :
      Tendsto (fun ε => √(f s ^ 2 + ε)) (𝓝[>] (0:ℝ)) (𝓝 (f s)) := by
    have auxlim : Tendsto (fun ε => √(f s ^ 2 + ε)) (𝓝[>] (0:ℝ)) (𝓝 (√(f s ^ 2 + 0))) :=
      ((tendsto_const_nhds (x := f s ^ 2)).add
        (show Tendsto (fun x => x) (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)).sqrt
    rw [add_zero,Real.sqrt_sq (hn s)] at auxlim
    exact auxlim
  exact le_of_tendsto_of_tendsto (hlim t) ((hlim 0).add_const _)
    (eventually_mem_nhdsWithin.mono aux)

theorem clip_graph (hm : Measurable W) (hw : ∀ x, |W x| ≤ M)
    (ha : IsSelfAdjoint A) (hA : Realization W A) (hu : Dynamics U) (hg : Generates A U)
    (u : A.domain) (hR : 0 ≤ R) (t : ℝ) :
    ‖clipX hR (U t u)‖ ≤ ‖clipX hR u‖ + 2 * |t| * √(cost M u (A u)) := by
  simpa only [hu.start] using sqrt_growth (f := fun s => ‖clipX hR (U s u)‖)
    (fun _ => norm_nonneg _) (Real.sqrt_nonneg _) (clip_sq_deriv hm hw ha hA hu hg u hR) t

end LocalisationII.Separation
