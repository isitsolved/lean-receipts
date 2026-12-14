import RootSeparation
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! §2. Convergent logarithmic energy on the open disk. -/
noncomputable section
open Polynomial
open scoped ComplexConjugate Classical
namespace Trinomial.FiniteApplication

def logEnergy (Z : Finset ℂ) (v : ℂ → ℂ) : ℝ :=
  ∑ x ∈ Z, ∑ y ∈ Z, -Real.log ‖1-v x*conj (v y)‖

theorem logEnergy_sum (Z : Finset ℂ) (v : ℂ → ℂ) (hv : ∀ x ∈ Z, ‖v x‖ < 1) :
    HasSum (fun j : ℕ => ‖∑ x ∈ Z, v x^j‖^2 / (j:ℝ)) (logEnergy Z v) := by
  have h : HasSum
      (fun j : ℕ => ∑ x ∈ Z, ∑ y ∈ Z, (v x*conj (v y))^j / (j:ℂ))
      (∑ x ∈ Z, ∑ y ∈ Z, -Complex.log (1-v x*conj (v y))) := by
    apply hasSum_sum
    intro x hx
    apply hasSum_sum
    intro y hy
    apply Complex.hasSum_taylorSeries_neg_log
    rw [norm_mul,Complex.norm_conj]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (hv x hx) (hv y hy).le
  have he (j : ℕ) : (∑ x ∈ Z, ∑ y ∈ Z, (v x*conj (v y))^j / (j:ℂ)) =
      ((‖∑ x ∈ Z, v x^j‖^2 / (j:ℝ):ℝ):ℂ) := by
    rw [Complex.ofReal_div,Complex.ofReal_natCast,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    simp only [mul_pow,← map_pow,← Finset.sum_div,← Finset.mul_sum,← Finset.sum_mul,map_sum]
  simp_rw [he] at h
  simpa only [Complex.ofReal_re,Complex.re_sum,Complex.neg_re,Complex.log_re,logEnergy]
    using Complex.hasSum_re h

lemma disk_separation {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖z-w‖ ≤ ‖1-z*conj w‖ := by
  have he : ‖1-z*conj w‖^2 - ‖z-w‖^2 = (1-‖z‖^2)*(1-‖w‖^2) := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    ring
  have hp := mul_nonneg (show 0 ≤ 1 - ‖z‖^2 by nlinarith [norm_nonneg z])
    (show 0 ≤ 1 - ‖w‖^2 by nlinarith [norm_nonneg w])
  nlinarith [norm_nonneg (1-z*conj w)]

lemma diagonal_cost {m : ℝ} (hm : 1 ≤ m) {z : ℂ} (hz : ‖z‖ ≤ Real.exp (-1/m)) :
    -Real.log ‖1-z*conj z‖ ≤ Real.log (2*m) := by
  have hpos : 0 < m := by linarith
  have hex : Real.exp (-1/m) ≤ m/(m+1) := by
    rw [neg_div, Real.exp_neg, inv_eq_one_div]
    apply (div_le_div_iff₀ (Real.exp_pos _) (by linarith : 0 < m+1)).mpr
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1/m)) hpos.le
    rw [mul_add,← mul_div_assoc,mul_one,div_self hpos.ne'] at h
    linarith
  have h1 := hz.trans hex
  have h2 := (le_div_iff₀ (by linarith : 0 < m+1)).mp h1
  have h3 : ‖z‖ ≤ 1 := h1.trans ((div_le_one (by linarith : 0 < m+1)).mpr (by linarith))
  have h4 := norm_sub_norm_le (1:ℂ) (z*conj z)
  rw [norm_one,norm_mul,Complex.norm_conj] at h4
  have h5 : (2*m)⁻¹ ≤ ‖1-z*conj z‖ := by
    calc
      _ ≤ (m+1)⁻¹ := by rw [inv_eq_one_div,inv_eq_one_div]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
      _ ≤ 1-‖z‖ := by rw [inv_eq_one_div,div_le_iff₀ (by linarith : 0 < m+1)];linarith
      _ ≤ _ := by nlinarith [norm_nonneg z]
  have h := Real.log_le_log (by positivity) h5
  rw [Real.log_inv] at h
  linarith

def shrink (m : ℝ) (w : ℂ → ℂ) (x : ℂ) := (Real.exp (-3/m):ℂ)*w x

lemma shrink_lt {m : ℝ} (hm : 1 ≤ m) {w : ℂ → ℂ} {x : ℂ}
    (hx : ‖shrink m w x‖ ≤ Real.exp (-1/m)) : ‖shrink m w x‖ < 1 :=
  hx.trans_lt (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by linarith)))

def gap (w : ℂ → ℂ) (x y : ℂ) := if x=y then (1:ℝ) else ‖w x-w y‖

lemma kernel_cost {m : ℝ} (hm : 1 ≤ m) (w : ℂ → ℂ) {x y : ℂ}
    (hx : ‖shrink m w x‖ ≤ Real.exp (-1/m)) (hy : ‖shrink m w y‖ ≤ Real.exp (-1/m))
    (hg : 0 < gap w x y) :
    -Real.log ‖1-shrink m w x*conj (shrink m w y)‖ ≤
    3/m - Real.log (gap w x y) + if x=y then Real.log (2*m) else 0 := by
  have hp : 0 < m := by linarith
  by_cases he : x=y
  · subst y
    simp only [gap,if_true,Real.log_one,sub_zero]
    exact (diagonal_cost hm hx).trans (le_add_of_nonneg_left (by positivity))
  simp only [gap,if_neg he,add_zero] at hg ⊢
  have he' := disk_separation (shrink_lt hm hx).le (shrink_lt hm hy).le
  have hd : ‖shrink m w x-shrink m w y‖ = Real.exp (-3/m)*‖w x-w y‖ := by
    rw [shrink,shrink,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  rw [hd] at he'
  have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) hg) he'
  rw [Real.log_mul (Real.exp_pos _).ne' hg.ne',Real.log_exp,neg_div] at hlog
  linarith

theorem energy_upper (Z : Finset ℂ) (w : ℂ → ℂ) {m : ℝ}
    (hm : 1 ≤ m) (hc : (Z.card:ℝ) = m)
    (hv : ∀ x ∈ Z, ‖shrink m w x‖ ≤ Real.exp (-1/m))
    (hprod : 1 ≤ ∏ x ∈ Z, ∏ y ∈ Z, gap w x y) :
    logEnergy Z (shrink m w) ≤ m*(3+Real.log (2*m)) := by
  have hp : 0 < m := by linarith
  have hg0 := Finset.prod_ne_zero_iff.mp (lt_of_lt_of_le zero_lt_one hprod).ne'
  have hg : ∀ x ∈ Z, ∀ y ∈ Z, 0 < gap w x y := by
    intro x hx y hy
    exact lt_of_le_of_ne (by unfold gap; split <;> positivity)
      (Ne.symm (Finset.prod_ne_zero_iff.mp (hg0 x hx) y hy))
  have hl := Real.log_nonneg hprod
  rw [Real.log_prod hg0] at hl
  have hlog : ∀ x ∈ Z, Real.log (∏ y ∈ Z, gap w x y) = ∑ y ∈ Z, Real.log (gap w x y) :=
    fun x hx => Real.log_prod fun y hy => (hg x hx y hy).ne'
  rw [Finset.sum_congr rfl hlog] at hl
  have he : logEnergy Z (shrink m w) ≤
      ∑ x ∈ Z, ((m*(3/m) - ∑ y ∈ Z, Real.log (gap w x y)) + Real.log (2*m)) := by
    apply Finset.sum_le_sum
    intro x hx
    refine (Finset.sum_le_sum fun y hy => kernel_cost hm w (hv x hx) (hv y hy) (hg x hx y hy)).trans ?_
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hc,
      Finset.sum_ite_eq,if_pos hx,le_refl]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul,hc,mul_div_cancel₀ _ hp.ne'] at he
  linarith

#print axioms logEnergy_sum
#print axioms energy_upper
end Trinomial.FiniteApplication
