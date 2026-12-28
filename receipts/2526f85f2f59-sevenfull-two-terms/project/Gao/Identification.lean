import Gao.Parameter

/-!
# Identification with the classical Hurwitz zeta and digamma difference

A holomorphic continuation of the defining Dirichlet series is unique
away from the pole. No value at the pole itself is prescribed. We identify
the real family with the full complex difference and prove its two
one-sided endpoint limits using the analytic extension.
-/

open Set Filter
open scoped Topology

namespace Gao

/-- Classical characterization at a fixed positive parameter. -/
def IsHurwitzZeta (q : ℝ) (zeta : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ zeta ({1}ᶜ : Set ℂ) ∧
  ∀ s : ℂ, 1 < s.re → HasSum (fun n : ℕ => 1 / (n + q : ℂ) ^ s) (zeta s)

variable {q s : ℝ} {zeta : ℂ → ℂ}

theorem hurwitz_spec (hq : 0 < q) : IsHurwitzZeta q (hurwitz q) :=
  ⟨fun _ hz => (analyticAt_hurwitz q hz).differentiableAt.differentiableWithinAt,
   fun _ hs => hasSum_hurwitz_cpow hq hs⟩

private theorem punctured_plane : IsPreconnected ({1}ᶜ : Set ℂ) := by
  have he : ({1}ᶜ : Set ℂ) = (fun z : ℂ => Complex.exp z + 1) '' univ := by
    ext z
    constructor
    · intro hz
      have hn : z - 1 ≠ 0 := sub_ne_zero.mpr hz
      exact ⟨Complex.log (z - 1), mem_univ _, by simp only [Complex.exp_log hn, sub_add_cancel]⟩
    · rintro ⟨w, _, rfl⟩
      change Complex.exp w + 1 ≠ 1
      simp
  rw [he]
  exact isPreconnected_univ.image _ (Complex.continuous_exp.add continuous_const).continuousOn

/-- Uniqueness of the continuation. The connected domain is the entire
punctured complex plane, including the critical strip and the real axis. -/
theorem IsHurwitzZeta.eq_hurwitz (hz : IsHurwitzZeta q zeta) (hq : 0 < q)
    {z : ℂ} (hne : z ≠ 1) : zeta z = hurwitz q z := by
  have ho : IsOpen ({1}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
  have h₁ := hz.1.analyticOnNhd ho
  have h₂ := (hurwitz_spec hq).1.analyticOnNhd ho
  refine h₁.eqOn_of_preconnected_of_eventuallyEq h₂ punctured_plane
    (show (2:ℂ) ∈ ({1}ᶜ : Set ℂ) by norm_num) ?_ hne
  filter_upwards [Complex.continuous_re.continuousAt.eventually
    (eventually_gt_nhds (show (1:ℝ) < (2:ℂ).re by norm_num))] with w hw
  exact (hz.2 w hw).unique (hasSum_hurwitz_cpow hq hw)

/-- At real arguments the equality is in ℂ, before taking any real part. -/
theorem F_eq_complex (hq : 0 < q) (hs : s < 1) :
    (F q s : ℂ) = hurwitz q s - ((deriv Real.Gamma (1-s) / Real.Gamma (1-s) : ℝ) : ℂ) := by
  have hr : ((hurwitz q s).re : ℂ) = hurwitz q s := by
    exact Complex.ext rfl (hurwitz_real hq hs.ne).symm
  rw [F_eq q hs, Complex.ofReal_sub, hr]

theorem IsHurwitzZeta.F_eq (hz : IsHurwitzZeta q zeta) (hq : 0 < q)
    (hs : s ∈ Ioo (0:ℝ) 1) :
    (F q s : ℂ) = zeta s - ((deriv Real.Gamma (1-s) / Real.Gamma (1-s) : ℝ) : ℂ) := by
  rw [hz.eq_hurwitz hq (show (s:ℂ) ≠ 1 by exact_mod_cast hs.2.ne)]
  exact F_eq_complex hq hs.2

/-- The same logarithmic derivative expressed through the complex Gamma function. -/
theorem psi_ofReal (hs : 0 < s) :
    (psi s : ℂ) = deriv Complex.Gamma (s:ℂ) / Complex.Gamma (s:ℂ) := by
  have hd : DifferentiableAt ℂ Complex.Gamma (s:ℂ) := by
    apply Complex.differentiableAt_Gamma
    intro n
    exact_mod_cast (show s ≠ -(n:ℝ) from ((neg_nonpos.mpr n.cast_nonneg).trans_lt hs).ne')
  have he : ((deriv Real.Gamma s : ℝ) : ℂ) = deriv Complex.Gamma (s:ℂ) := by
    apply (analyticAt_Gamma_pos hs).differentiableAt.hasDerivAt.ofReal_comp.unique
    simpa only [Complex.Gamma_ofReal] using hd.hasDerivAt.comp_ofReal
  rw [psi, Complex.ofReal_div, he, Complex.Gamma_ofReal]

theorem IsHurwitzZeta.F_eq_complex_Gamma (hz : IsHurwitzZeta q zeta) (hq : 0 < q)
    (hs : s ∈ Ioo (0:ℝ) 1) :
    (F q s : ℂ) = zeta s - deriv Complex.Gamma (1 - (s:ℂ)) / Complex.Gamma (1 - (s:ℂ)) := by
  have he := psi_ofReal (sub_pos.mpr hs.2)
  rw [Complex.ofReal_sub, Complex.ofReal_one] at he
  rw [← he]
  exact hz.F_eq hq hs

/-- The continuous endpoint at zero for the original difference. -/
theorem IsHurwitzZeta.endpoint_zero (hz : IsHurwitzZeta q zeta) (hq : 0 < q) :
    Tendsto (fun s : ℝ => zeta s - ((deriv Real.Gamma (1-s) / Real.Gamma (1-s) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 ((Real.eulerMascheroniConstant + 1/2 - q : ℝ) : ℂ)) := by
  rw [← F_at_zero hq]
  refine ((analyticAt_F q (s := 0) (by norm_num)).continuousAt.continuousWithinAt
    (s := Ioi 0)).tendsto.ofReal.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with s hs using hz.F_eq hq hs

/-- At one, the individual summands have poles. The value is the limit
of the difference, independent of any totalized value assigned at one. -/
theorem IsHurwitzZeta.endpoint_one (hz : IsHurwitzZeta q zeta) (hq : 0 < q) :
    Tendsto (fun s : ℝ => zeta s - ((deriv Real.Gamma (1-s) / Real.Gamma (1-s) : ℝ) : ℂ))
      (𝓝[<] 1) (𝓝 ((Real.eulerMascheroniConstant - psi q : ℝ) : ℂ)) := by
  rw [← F_at_one hq]
  refine ((analyticAt_F q (s := 1) (by norm_num)).continuousAt.continuousWithinAt
    (s := Iio 1)).tendsto.ofReal.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with s hs using hz.F_eq hq hs

theorem hurwitz_endpoint_one (hq : 0 < q) :
    Tendsto (fun s : ℝ => hurwitz q s - ((deriv Real.Gamma (1-s) / Real.Gamma (1-s) : ℝ) : ℂ))
      (𝓝[<] 1) (𝓝 ((Real.eulerMascheroniConstant - psi q : ℝ) : ℂ)) :=
  (hurwitz_spec hq).endpoint_one hq

end Gao
