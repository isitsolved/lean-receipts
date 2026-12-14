import TraceWindow

/-! A direct trace comparison for the transformed roots in §4.
The logarithmic annulus is a hypothesis. The argument also gives the
quantitative bound before the final strict inequality. -/
noncomputable section
open Real
open scoped ComplexConjugate
namespace Trinomial.FiniteApplication

lemma radial_identity {z : ℂ} (hz : z ≠ 0) :
    ‖z - conj z⁻¹‖ = |‖z‖ - ‖z‖⁻¹| := by
  have h := norm_pos_iff.mpr hz
  apply mul_right_cancel₀ h.ne'
  calc
    _ = ‖(z-conj z⁻¹) * conj z‖ := by rw [norm_mul,Complex.norm_conj]
    _ = ‖((‖z‖^2-1:ℝ):ℂ)‖ := by
      rw [sub_mul,Complex.mul_conj',← map_mul,inv_mul_cancel₀ hz,map_one]
      push_cast
      rfl
    _ = _ := by
      rw [Complex.norm_real,Real.norm_eq_abs]
      conv_rhs => rhs; rw [← abs_of_pos h]
      rw [← abs_mul,sub_mul,inv_mul_cancel₀ h.ne',sq]

lemma radial_exp {x : ℝ} (hx : |x| ≤ 1) :
    |exp x - exp (-x)| ≤ 4*|x| := by
  have ha := abs_le.mp (abs_exp_sub_one_le hx)
  have hb := abs_exp_sub_one_le (show |(-x)| ≤ 1 by rwa [abs_neg])
  rw [abs_neg] at hb
  have hc := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma radial_power {z : ℂ} {j : ℕ} {b : ℝ} (hz : z ≠ 0)
    (hb : |log ‖z‖| ≤ b) (hj : j*b ≤ 1) :
    ‖z^j - conj (z⁻¹^j)‖ ≤ 4*(j*b) := by
  rw [inv_pow,radial_identity (pow_ne_zero j hz),norm_pow]
  have he : exp ((j:ℝ)*log ‖z‖) = ‖z‖^j := by
    rw [exp_nat_mul,exp_log (norm_pos_iff.mpr hz)]
  have hl : |(j:ℝ)*log ‖z‖| ≤ j*b := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  rw [← he,← exp_neg]
  exact (radial_exp (hl.trans hj)).trans (mul_le_mul_of_nonneg_left hl (by norm_num))

lemma radial_bound {X : Multiset ℂ} {j : ℕ} {b : ℝ} (hj : j*b ≤ 1)
    (hn : ∀ x ∈ X, x ≠ 0) (hb : ∀ x ∈ X, |log ‖x‖| ≤ b) :
    ‖powerTrace X j - conj (inverseTrace X j)‖ ≤ X.card * (4*(j*b)) := by
  rw [powerTrace,inverseTrace,map_multiset_sum,Multiset.map_map,← Multiset.sum_map_sub]
  refine (norm_multiset_sum_le _).trans
    ((Multiset.sum_le_card_nsmul _ (4*(j*b)) ?_).trans ?_)
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hy
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hz
    exact radial_power (hn x hx) (hb x hx) hj
  · rw [Multiset.card_map,Multiset.card_map,nsmul_eq_mul]

theorem radial_gap {X : Multiset ℂ} {j : ℕ} {L M : ℝ}
    (hj : 1 ≤ j) (hjm : j ≤ X.card) (hm : 1 ≤ M) (hl : 100 * (X.card:ℝ) * M ≤ L)
    (hn : ∀ x ∈ X, x ≠ 0) (hb : ∀ x ∈ X, |log ‖x‖| ≤ 2*M/L)
    (hc : conj (inverseTrace X j) = inverseTrace X j) :
    ‖powerTrace X j - inverseTrace X j‖ < (j:ℝ) := by
  have hj0 : (0:ℝ) < j := by exact_mod_cast (show 0 < j from hj)
  have hjle : (j:ℝ) ≤ X.card := by exact_mod_cast hjm
  have hM : 0 < M := by linarith
  have hm0 : (0:ℝ) < X.card := hj0.trans_le hjle
  have hL : 0 < L := lt_of_lt_of_le (by positivity) hl
  have hj' : (j:ℝ)*(2*M/L) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ hL,one_mul]
    nlinarith [mul_le_mul_of_nonneg_right hjle hM.le]
  rw [← hc]
  refine (radial_bound hj' hn hb).trans_lt ?_
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ hL]
  calc
    _ = j * (8*X.card*M) := by ring
    _ < _ := mul_lt_mul_of_pos_left (by nlinarith) hj0

#print axioms radial_gap
end Trinomial.FiniteApplication
