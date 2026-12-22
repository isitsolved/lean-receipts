import Theory.EuclideanWordTorusGrossTaylor

/-!
# Divergence at every nonzero real argument

One diagram suffices. At order 2k pair a single row of k boxes with the
empty diagram and retain only the term containing k powers of the squared
size difference. Every discarded term is nonnegative.
-/
namespace Theory.EuclideanWord.Strings
noncomputable section
set_option autoImplicit false
open Filter Topology Finset

private theorem last_term_le {t : ℝ} (ht : 0 < t) (c e : ℝ) (k : ℕ) :
    (t * e ^ 2 / 2) ^ k / (k.factorial : ℝ) ≤ orderPoly t c e (2*k) := by
  unfold orderPoly
  have hmem : k ∈ range (2*k / 2 + 1) := by rw [mem_range]; omega
  have hnn : ∀ l ∈ range (2*k / 2 + 1),
      0 ≤ (-(t * c)) ^ (2*k - 2*l) / ((2*k - 2*l).factorial : ℝ) *
        ((t * e ^ 2 / 2) ^ l / (l.factorial : ℝ)) := by
    intro l _
    have h : 0 ≤ (-(t * c)) ^ (2*k - 2*l) := by
      rw [show 2*k - 2*l = (k-l) * 2 by omega, pow_mul]
      exact sq_nonneg _
    exact mul_nonneg (div_nonneg h (by positivity)) (by positivity)
  simpa only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    using Finset.single_le_sum hnn hmem

/-- A coefficient bound from the squared size imbalance alone. -/
theorem coefSU_lower {t : ℝ} (ht : 0 < t) (k : ℕ) :
    (Real.exp (-(t / 2)) * (t / 2) * k) ^ k ≤ coefSU (2*k) t := by
  have h := (summable_coefSU ht (2*k)).le_tsum (Finsupp.single 0 k, 0) (by
    intro d _
    exact mul_nonneg (Real.exp_pos _).le (le_trans (by positivity) (last_term_le ht _ _ k)))
  simp only [size_single, zero_add, mul_one, size_zero, add_zero, Nat.cast_zero, sub_zero] at h
  refine le_trans ?_ h
  have hpow : (t / 2 * (k : ℝ)) ^ k ≤ (t * (k : ℝ) ^ 2 / 2) ^ k / (k.factorial : ℝ) := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < k.factorial)).mpr
    have hk : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
    exact (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ (t / 2 * (k : ℝ)) ^ k)).trans_eq
      (by rw [← mul_pow]; congr 1; ring)
  rw [mul_assoc, mul_pow, ← Real.exp_nat_mul, show (k : ℝ) * -(t / 2) = -(t / 2 * k) by ring]
  exact mul_le_mul_of_nonneg_left (hpow.trans (last_term_le ht _ _ k)) (Real.exp_pos _).le

/-- The even expansion diverges for every nonzero real value of 1/N. -/
theorem expansion_diverges {t z : ℝ} (ht : 0 < t) (hz : z ≠ 0) :
    ¬ Summable (fun k : ℕ => coefSU (2*k) t * z ^ (2*k)) := by
  intro hs
  have hev := hs.tendsto_atTop_zero.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  have hp : 0 < Real.exp (-(t / 2)) * (t / 2) * z ^ 2 := by positivity
  obtain ⟨k, hk, hlo⟩ := (hev.and (tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1 / (Real.exp (-(t / 2)) * (t / 2) * z ^ 2))))).exists
  have h1 : 1 ≤ Real.exp (-(t / 2)) * (t / 2) * k * z ^ 2 := by
    rw [mul_right_comm]
    exact (div_le_iff₀' hp).mp hlo
  apply (not_le.mpr hk)
  calc
    1 ≤ (Real.exp (-(t / 2)) * (t / 2) * k * z ^ 2) ^ k := one_le_pow₀ h1
    _ ≤ coefSU (2*k) t * z ^ (2*k) := by
      rw [pow_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (coefSU_lower ht k) (by positivity)
end
end Theory.EuclideanWord.Strings
