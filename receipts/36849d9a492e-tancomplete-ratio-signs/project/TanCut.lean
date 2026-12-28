import TanW
noncomputable section
open Real Finset
namespace TanTail

lemma diff_series (u : ℕ → ℝ) {z U : ℝ} (h : HasSum (fun k => u k*z^k) U) :
    HasSum (fun k => (u (k+2) - 2*u (k+1) + u k)*z^(k+2))
      ((1-z)^2*U - u 0 + (2*u 0 - u 1)*z) := by
  have h1 := (hasSum_nat_add_iff' 1).2 h
  have h2 := (hasSum_nat_add_iff' 2).2 h
  convert (h2.sub (h1.mul_right (2*z))).add (h.mul_right (z^2)) using 1
  · ext k
    simp only [pow_add]
    ring
  · simp [sum_range_succ]
    ring

lemma cut_series (n : ℕ) (hn : 0<n) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 4) :
    HasSum (fun k => c n k * z^(k+2))
      ((2*(n:ℝ)+1) - (2*(n:ℝ)-1)*z + (1-z)^2*W n z - a n + B n *z) := by
  convert diff_series (fun k => d (n+k)) (W_series n hn hz hz') using 1
  · ext k
    simp only [c, d, a, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  · simp only [d, B, a, Nat.add_zero, Nat.cast_add, Nat.cast_one]
    ring

lemma cut_bound (n : ℕ) (hn : 0<n) :
    ∃ T : ℝ, HasSum (fun k => c n k * (1/rho n)^(k+2)) T ∧
      a n - B n * (1/rho n) + T ≤ 0 := by
  have hp : 0 < 1 / rho n := one_div_pos.mpr (rho_pos n hn)
  by_cases h : n = 1
  · subst n
    have h4 : 1 / rho 1 = 4 := by norm_num [rho]
    rw [h4]
    refine ⟨_, cut_series 1 hn (by norm_num) le_rfl, ?_⟩
    rw [W_one]
    push_cast
    linarith
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hn1 : (0:ℝ) < n-1 := by linarith
  have he : 1 / rho n = (n:ℝ)/(n-1) := by rw [rho, if_neg h, one_div, inv_div]
  have hz : 1 / rho n ≤ 2 := by rw [he]; exact (div_le_iff₀ hn1).mpr (by linarith)
  refine ⟨_, cut_series n hn hp.le (hz.trans (by norm_num)), ?_⟩
  have hw := W_le n hn hp.le hz
  have hd := delta_bound n hn
  have hw' : W n (1/rho n) ≤ (n:ℝ)-1 := by
    have hδ : 0 ≤ (2*(n:ℝ)+1)*delta n := mul_nonneg (by positivity) (delta_nonneg n)
    nlinarith only [mul_le_mul_of_nonneg_right hn' hδ, hw, hd, hn', hδ]
  have hk : (2*(n:ℝ)+1)-(2*(n:ℝ)-1)*(1/rho n)+(1-1/rho n)^2*(n-1) = 0 := by
    rw [he]
    field_simp
    ring
  linarith only [mul_le_mul_of_nonneg_left hw' (sq_nonneg (1-1/rho n)), hk]

def D (n : ℕ) (z : ℝ) := ∑' k : ℕ, a (n+k)*z^k

lemma D_series (n : ℕ) (hn : 0<n) {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) :
    HasSum (fun k => a (n+k)*z^k) (D n z) := by
  apply Summable.hasSum
  have h := w_geo (l := 1) (z := z) n (by simpa using hz) (by simpa using hz')
  apply (h.add (W_series n hn hz (by linarith))).summable.congr
  intro k
  simp only [a, d, one_pow]
  ring

lemma D_step (n : ℕ) (hn : 0<n) {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) :
    D n z = a n + z*D (n+1) z := by
  have h := D_series n hn hz hz'
  have h1 := D_series (n+1) (by omega) hz hz'
  rw [← h.tsum_eq, h.summable.tsum_eq_zero_add, ← h1.tsum_eq, ← tsum_mul_left]
  simp only [Nat.add_zero, pow_zero, mul_one]
  congr 1
  apply tsum_congr
  intro k
  rw [show n+(k+1)=n+1+k by omega, pow_succ]
  ring

lemma D_pos (n : ℕ) (hn : 0<n) {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) : 0 < D n z := by
  rw [D_step n hn hz hz']
  have : 0 ≤ D (n+1) z := tsum_nonneg fun _ => mul_nonneg (a_pos _).le (by positivity)
  exact add_pos_of_pos_of_nonneg (a_pos n) (by positivity)

end TanTail

