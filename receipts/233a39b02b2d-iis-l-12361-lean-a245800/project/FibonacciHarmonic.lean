import Mathlib

namespace HarmonicGroups
open Real
open scoped goldenRatio

private def prior (n : ℕ) : ℝ := harmonic (n-1)
private theorem prior_step (m : ℕ) (hm : 1 ≤ m) : prior (m+1) = prior m + 1/(m:ℝ) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hm
  simp [prior, Nat.add_comm 1 i, harmonic_succ, one_div]

private theorem step_lower (x : ℝ) (hx : 1≤x) :
    log (x+1-1/4) - log (x-1/4) ≤ 1/x := by
  have h₁ : 0 < x-1/4 := by linarith
  have h₂ : 0 < x+1-1/4 := by linarith
  have h₀ : 0 < x := by linarith
  rw [← Real.log_div h₂.ne' h₁.ne', Real.log_le_iff_le_exp (div_pos h₂ h₁)]
  refine le_trans ?_ (Real.quadratic_le_exp_of_nonneg (show 0≤1/x by positivity))
  apply (div_le_iff₀ h₁).mpr
  field_simp
  nlinarith [sq_nonneg x]

private theorem step_upper (x : ℝ) (hx : 1<x) :
    1/x ≤ log x - log (x-1) := by
  have h₁ : 0 < x-1 := by linarith
  have h₀ : 0 < x := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos h₁ h₀)
  rw [Real.log_div h₁.ne' h₀.ne'] at h
  have he : (x-1)/x - 1 = -(1/x) := by field_simp;ring
  linarith

private theorem summed_lower {a b : ℕ} (ha : 1≤a) (hab : a≤b) :
    log ((b:ℝ)-1/4) - log ((a:ℝ)-1/4) ≤ prior b - prior a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [prior_step b (by omega),Nat.cast_succ]
    linarith [step_lower (b:ℝ) (by exact_mod_cast ha.trans hb)]

private theorem summed_upper {a b : ℕ} (ha : 2≤a) (hab : a≤b) :
    prior b - prior a ≤ log ((b:ℝ)-1) - log ((a:ℝ)-1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [prior_step b (by omega),Nat.cast_succ]
    have hx : (1:ℝ)<b := by exact_mod_cast (show 1<b by omega)
    rw [show (b:ℝ)+1-1=b by ring]
    linarith [step_upper (b:ℝ) hx]

private theorem phi_bounds : 1618/1000 < φ ∧ φ < 1619/1000 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hp := Real.sqrt_nonneg 5
  unfold Real.goldenRatio
  constructor <;> nlinarith

private theorem fib_error (k : ℕ) (hk : 4≤k) :
    |(Nat.fib (k+1) : ℝ) - φ * Nat.fib k| ≤ 3/20 := by
  rw [Real.fib_succ_sub_goldenRatio_mul_fib,abs_pow]
  have hu : |ψ| ≤ 619/1000 := by
    rw [abs_of_neg Real.goldenConj_neg]
    linarith [Real.goldenRatio_add_goldenConj,phi_bounds.2]
  have hle : |ψ| ≤ 1 := by linarith
  calc |ψ|^k ≤ |ψ|^4 := pow_le_pow_of_le_one (abs_nonneg _) hle hk
       _ ≤ (619/1000:ℝ)^4 := pow_le_pow_left₀ (abs_nonneg _) hu 4
       _ ≤ 3/20 := by norm_num

private theorem at_fib {a b : ℕ} (ha : 2≤a) (hab : a<b)
    (he : |(b:ℝ) - φ*a| ≤ 3/20) :
    log φ ≤ prior b - prior a ∧ prior (b-1) - prior a < log φ := by
  have e := abs_le.mp he
  have ha' : (2:ℝ)≤a := by exact_mod_cast ha
  have hb' : (a:ℝ)<b := by exact_mod_cast hab
  have p := phi_bounds
  have ha1 : 0 < (a:ℝ)-1 := by linarith
  have ha4 : 0 < (a:ℝ)-1/4 := by linarith
  have hb2 : 0 < (b:ℝ)-2 := by linarith
  have hb4 : 0 < (b:ℝ)-1/4 := by linarith
  constructor
  · apply le_trans _ (summed_lower (by omega : 1≤a) hab.le)
    rw [← Real.log_div hb4.ne' ha4.ne']
    apply Real.log_le_log Real.goldenRatio_pos
    apply (le_div_iff₀ ha4).mpr
    linarith
  · apply lt_of_le_of_lt (summed_upper ha (by omega : a≤b-1))
    rw [Nat.cast_sub (by omega : 1≤b), Nat.cast_one, sub_sub,
        show (1:ℝ)+1=2 by norm_num, ← Real.log_div hb2.ne' ha1.ne']
    apply Real.log_lt_log (div_pos hb2 ha1)
    apply (div_lt_iff₀ ha1).mpr
    linarith

/-- The exact inclusive and strict threshold inequalities at Fibonacci boundaries. -/
theorem golden_fib_threshold (k : ℕ) (hk : 2 ≤ k) :
    log φ ≤ (harmonic (Nat.fib (k+1)-1) : ℝ) - harmonic (Nat.fib k-1) ∧
    (harmonic (Nat.fib (k+1)-1-1) : ℝ) - harmonic (Nat.fib k-1) < log φ := by
  by_cases h : 4≤k
  · apply at_fib _ _ (fib_error k h)
    · exact (show 2≤Nat.fib 4 by decide).trans (Nat.fib_mono h)
    · exact Nat.fib_lt_fib_succ (by omega)
  · have hp : 0<log φ := Real.log_pos Real.one_lt_goldenRatio
    have hi : log φ ≤ 1/2 := by
      rw [Real.log_le_iff_le_exp Real.goldenRatio_pos]
      exact le_trans (by linarith [phi_bounds.2] : φ ≤ 1+(1/2:ℝ)+(1/2:ℝ)^2/2)
        (Real.quadratic_le_exp_of_nonneg (by norm_num))
    interval_cases k
    · change log φ ≤ (harmonic 1 : ℝ) - harmonic 0 ∧ (harmonic 0 : ℝ) - harmonic 0 < log φ
      norm_num [harmonic, Finset.sum_range_succ]
      exact ⟨by linarith, hp⟩
    · change log φ ≤ (harmonic 2 : ℝ) - harmonic 1 ∧ (harmonic 1 : ℝ) - harmonic 1 < log φ
      norm_num [harmonic, Finset.sum_range_succ]
      exact ⟨by linarith, hp⟩

#print axioms golden_fib_threshold
end HarmonicGroups
