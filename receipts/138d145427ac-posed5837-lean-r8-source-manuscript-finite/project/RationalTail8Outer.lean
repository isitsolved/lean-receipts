import RationalTail8Newton
import RankPeriod8Bound

/-! §11. The outer error in Lemma 3 follows quantitatively from (15)
and (23). The exponent is H+4, independent of the higher difference order. -/
noncomputable section
open Polynomial Trinomial.PeriodTwelve Trinomial.PeriodTwelve.RankEight
namespace Trinomial.RationalTail

def outerCost (H T M : ℕ) (U c t : ℝ) :=
  4*U*(T:ℝ)^3 + c*((M:ℝ)*(128*Real.exp 1)^(H+4)*2^(H+4)+t)

lemma outer_nonneg (H T M : ℕ) {U c t : ℝ} (hU : 0 ≤ U) (hc : 0 < c) (ht : 0 ≤ t) :
    0 ≤ outerCost H T M U c t := by
  unfold outerCost
  positivity

lemma outer_a {T d k : ℕ} {U x : ℝ} (hd : 3 ≤ d) (hT : 0 < T) (hk : T < k)
    (hU : 0 ≤ U) (hx : |x| ≤ U*(1+(k:ℝ))^2) :
    |(k:ℝ)*x| ≤ 4*U*(T:ℝ)^3*((k:ℝ)/T)^d := by
  have ht : 0 < (T:ℝ) := by positivity
  have h1 : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  calc
    _ ≤ k*(U*(1+(k:ℝ))^2) := mul_le_mul_of_nonneg_left hx (by positivity)
    _ ≤ k*(U*(2*(k:ℝ))^2) := by gcongr;linarith
    _ = 4*U*(T:ℝ)^3*((k:ℝ)/T)^3 := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ ((one_le_div ht).mpr (by exact_mod_cast hk.le)) hd) (by positivity)

lemma outer_poly {d J T k : ℕ} {W c t x : ℝ} (hT : 0 < T) (hJ : T ≤ J) (hk : T < k)
    (hW : 0 ≤ W) (hc : 0 < c) (ht : 0 ≤ t) (hx : |x| ≤ W*(1+(k:ℝ)/J)^d) :
    |c*(x-t)| ≤ c*(W*2^d+t)*((k:ℝ)/T)^d := by
  have h1 : 1 ≤ (k:ℝ)/T := (one_le_div (by positivity)).mpr (by exact_mod_cast hk.le)
  have h2 : (k:ℝ)/J ≤ k/T :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hJ)
  rw [abs_mul,abs_of_pos hc,mul_assoc c]
  apply mul_le_mul_of_nonneg_left _ hc.le
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg ht,add_mul,mul_assoc W,← mul_pow]
  exact add_le_add (hx.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith) _) hW))
    (le_mul_of_one_le_right ht (one_le_pow₀ h1))

theorem outer {D : ℕ → ℤ} {Q : ℕ → ℤ[X]} {a : ℤ → ℝ} {H A J M T : ℕ}
    (h : Pieces D H A J M Q) {U c t : ℝ} (hU : 0 ≤ U) (hc : 0 < c) (ht : 0 ≤ t)
    (hT : 0 < T) (hJ : T ≤ J) (h15 : ∀ k : ℕ, |a k| ≤ U*(1+(k:ℝ))^2)
    (k : ℕ) (hk : T < k) :
    |(k:ℝ)*a k - c*cont (unpack (den (H+4)) Q) t k| ≤
      outerCost H T M U c t*((k:ℝ)/T)^(H+4) := by
  have hg := h.growth (k%12) (by omega) k
  rw [abs_of_nonneg (show 0 ≤ (k:ℝ) from Nat.cast_nonneg _)] at hg
  rw [cont,outerCost,add_mul]
  exact (abs_sub _ _).trans (add_le_add
    (outer_a (d:=H+4) (by omega) hT hk hU (h15 k))
    (outer_poly hT hJ hk (by positivity) hc ht hg))

#print axioms outer
end Trinomial.RationalTail
