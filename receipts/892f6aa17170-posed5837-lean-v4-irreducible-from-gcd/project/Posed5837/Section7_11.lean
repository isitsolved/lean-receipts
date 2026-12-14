import Mathlib
import Posed5837.Section4_6

/-!
# Sections 5, 7, 9, 10, and 11: Explicit Cutoffs and Theorem 2 Quantitative Bound

Complete Lean 4 formalization of:
1. Elementary rational/logarithmic inequalities (using `Real.log_two_gt_d9`, `Real.log_two_lt_d9`,
   and convexity / `log_le_sub_one_of_pos`, with zero calculus boilerplate).
2. Section 5 & Section 7 cutoffs for $L \le 8$ ($b \le 4$): $q < 81$ and $E < 4096$.
3. Section 9 cutoffs for $\gcd(m, k) = 2$ ($L = 4, r = 2$): $q < 31$ and $e < 128$.
4. Section 10–11 boundary logarithm expansion $G(z) = (1 - \operatorname{Re} z) \log\|1 - z\|$,
   the universal prime-power bound $q < L^5$ ($L \ge 4$), and the explicit Theorem 2 bound
   $E < 2^{24} L^2 (\log(2L))^3$ (equation (8)) together with finiteness for every fixed $b$.
-/
noncomputable section
open Finset BigOperators
namespace Posed5837

/-! ### Part 1: Elementary exponential and logarithmic tools -/

lemma exp_sub_one_le_div {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.exp x - 1 ≤ x / (1 - x) := by
  have h1mx : 0 < 1 - x := by linarith
  have hneg : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x)
    linarith
  have hexp_le : Real.exp x ≤ (1 - x)⁻¹ := by
    have hinv : Real.exp x = (Real.exp (-x))⁻¹ := by rw [Real.exp_neg, inv_inv]
    rw [hinv]
    exact inv_anti₀ h1mx hneg
  rw [inv_eq_one_div] at hexp_le
  have hrew : 1 / (1 - x) - 1 = x / (1 - x) := by field_simp [h1mx.ne']; ring
  linarith

lemma log_le_linear {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    Real.log x ≤ Real.log a + x / a - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx ha)
  rw [Real.log_div hx.ne' ha.ne'] at h
  linarith

lemma log_lt_of_pow_lt_two_pow {x : ℝ} {k m : ℕ} (hx : 0 < x) (hk : 0 < k)
    (hpow : x ^ k < (2 : ℝ) ^ m) : Real.log x < ((m : ℝ) / (k : ℝ)) * Real.log 2 := by
  have h1 := Real.log_lt_log (pow_pos hx k) hpow
  rw [Real.log_pow, Real.log_pow] at h1
  have hk_pos : (0 : ℝ) < k := by positivity
  rw [div_mul_eq_mul_div, lt_div_iff₀ hk_pos]
  linarith

lemma log_gt_of_two_pow_lt_pow {x : ℝ} {k m : ℕ} (hk : 0 < k)
    (hpow : (2 : ℝ) ^ m < x ^ k) : ((m : ℝ) / (k : ℝ)) * Real.log 2 < Real.log x := by
  have h1 := Real.log_lt_log (pow_pos (by norm_num) m) hpow
  rw [Real.log_pow, Real.log_pow] at h1
  have hk_pos : (0 : ℝ) < k := by positivity
  rw [div_mul_eq_mul_div, div_lt_iff₀ hk_pos]
  linarith

lemma log2_bounds : (0.693 : ℝ) < Real.log 2 ∧ Real.log 2 < 0.694 :=
  ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

/-! ### Part 2: Section 5, 7, and 9 explicit cutoffs (`q < 81`, `E < 4096`, `q < 31`, `e < 128`) -/

/-- **Section 5**: For $L \le 8$, the trace congruence gives $q \le 4 + 12 \log_2 q$,
which forces $q < 81$. -/
theorem q_lt_81_of_bound {q : ℕ} (_hq : 3 ≤ q)
    (hbound : (q : ℝ) ≤ 4 + 12 * (Real.log q / Real.log 2)) : q < 81 := by
  by_contra hge
  push Not at hge
  have hqR : (81 : ℝ) ≤ q := by exact_mod_cast hge
  have hq_pos : (0 : ℝ) < q := by linarith
  have hlog2 := log2_bounds
  have hlog81 : Real.log 81 < (32 / 5 : ℝ) * Real.log 2 :=
    log_lt_of_pow_lt_two_pow (m := 32) (by norm_num : (0 : ℝ) < 81) (by decide : 0 < 5) (by norm_num)
  have hlin := log_le_linear (by norm_num : (0 : ℝ) < 81) hq_pos
  have hlog2q : Real.log q / Real.log 2 < 32 / 5 + ((q : ℝ) / 81 - 1) / Real.log 2 := by
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < Real.log 2)]
    have hmul : (32 / 5 + ((q : ℝ) / 81 - 1) / Real.log 2) * Real.log 2 =
        (32 / 5 : ℝ) * Real.log 2 + ((q : ℝ) / 81 - 1) := by
      field_simp [show Real.log 2 ≠ 0 by linarith]
    linarith
  have hstep : ((q : ℝ) / 81 - 1) / Real.log 2 ≤ ((q : ℝ) - 81) / 56 := by
    have hnn : 0 ≤ (q : ℝ) / 81 - 1 := by linarith
    have h1 : ((q : ℝ) / 81 - 1) / Real.log 2 ≤ ((q : ℝ) / 81 - 1) / 0.693 :=
      div_le_div_of_nonneg_left hnn (by norm_num) hlog2.1.le
    have h2 : ((q : ℝ) / 81 - 1) / 0.693 ≤ ((q : ℝ) - 81) / 56 := by
      have : ((q : ℝ) / 81 - 1) / 0.693 = ((q : ℝ) - 81) / (81 * 0.693) := by ring
      rw [this]
      exact div_le_div_of_nonneg_left (by linarith) (by norm_num) (by norm_num)
    linarith
  linarith

/-- **Section 9**: For $\gcd(m, k) = 2$ ($L = 4, r = 2$), the bound $q \le 1 + 6 \log_2 q$
forces $q < 31$. -/
theorem q_lt_31_of_gcd_two {q : ℕ} (_hq : 3 ≤ q)
    (hbound : (q : ℝ) ≤ 1 + 6 * (Real.log q / Real.log 2)) : q < 31 := by
  by_contra hge
  push Not at hge
  have hqR : (31 : ℝ) ≤ q := by exact_mod_cast hge
  have hq_pos : (0 : ℝ) < q := by linarith
  have hlog2 := log2_bounds
  have hlog31 : Real.log 31 < 5 * Real.log 2 := by
    simpa using log_lt_of_pow_lt_two_pow (m := 5) (by norm_num : (0 : ℝ) < 31) (by decide : 0 < 1) (by norm_num)
  have hlin := log_le_linear (by norm_num : (0 : ℝ) < 31) hq_pos
  have hlog2q : Real.log q / Real.log 2 < 5 + ((q : ℝ) / 31 - 1) / Real.log 2 := by
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < Real.log 2)]
    have hmul : (5 + ((q : ℝ) / 31 - 1) / Real.log 2) * Real.log 2 =
        5 * Real.log 2 + ((q : ℝ) / 31 - 1) := by
      field_simp [show Real.log 2 ≠ 0 by linarith]
    linarith
  have hstep : ((q : ℝ) / 31 - 1) / Real.log 2 ≤ ((q : ℝ) - 31) / 21 := by
    have hnn : 0 ≤ (q : ℝ) / 31 - 1 := by linarith
    have h1 : ((q : ℝ) / 31 - 1) / Real.log 2 ≤ ((q : ℝ) / 31 - 1) / 0.693 :=
      div_le_div_of_nonneg_left hnn (by norm_num) hlog2.1.le
    have h2 : ((q : ℝ) / 31 - 1) / 0.693 ≤ ((q : ℝ) - 31) / 21 := by
      have : ((q : ℝ) / 31 - 1) / 0.693 = ((q : ℝ) - 31) / (31 * 0.693) := by ring
      rw [this]
      exact div_le_div_of_nonneg_left (by linarith) (by norm_num) (by norm_num)
    linarith
  linarith

/-- **Section 7, Cutoff $E < 4096$**: For $L \le 8$ and $3 \le q \le 80$, combining
$|t| \ge \Delta / (R^2 - 1) - 1/2$ with (6) $t^2 \le d(\log d + 1/2 + 2\log a)/(1 - 1/d)$
(where $d \le 4E + 1$, $a \le q^4$, and $\Delta \ge 1$ if $q = 3$, $\Delta \ge (q - 3)/4$ if $q \ge 7$)
forces $E < 4096$. -/
theorem E_lt_4096_of_L_le_8 {q E d : ℕ} {t Δ a : ℝ}
    (hq_cases : (q = 3 ∧ 1 ≤ Δ) ∨ (7 ≤ q ∧ q ≤ 80 ∧ ((q : ℝ) - 3) / 4 ≤ Δ))
    (hd_pos : 2 ≤ d) (hd_le : d ≤ 4 * E + 1)
    (ha_pos : 0 < a) (ha_le : a ≤ (q : ℝ) ^ 4)
    (ht_lo : Δ / (Real.exp (2 * Real.log q / (E : ℝ)) - 1) - 1 / 2 ≤ |t|)
    (ht_hi : t ^ 2 ≤ (d : ℝ) * (Real.log d + 1 / 2 + 2 * Real.log a) / (1 - 1 / (d : ℝ))) :
    E < 4096 := by
  by_contra hge
  push Not at hge
  have hER : (4096 : ℝ) ≤ E := by exact_mod_cast hge
  have hE_pos : (0 : ℝ) < E := by linarith
  have hlog2 := log2_bounds
  have hq_ge3 : (3 : ℝ) ≤ q := by
    rcases hq_cases with ⟨rfl, _⟩ | ⟨h7, _, _⟩
    · norm_num
    · have h7R : (7 : ℝ) ≤ q := by exact_mod_cast h7
      linarith
  have hq_le80 : (q : ℝ) ≤ 80 := by
    rcases hq_cases with ⟨rfl, _⟩ | ⟨_, h80, _⟩
    · norm_num
    · exact_mod_cast h80
  have hq_pos : (0 : ℝ) < q := by linarith
  have hlogq_pos : 0 < Real.log q := Real.log_pos (by linarith)
  have hlog80 : Real.log 80 < 6.4 * Real.log 2 := by
    have := log_lt_of_pow_lt_two_pow (m := 32) (by norm_num : (0 : ℝ) < 80) (by decide : 0 < 5) (by norm_num)
    linarith
  have hlogq_le : Real.log q ≤ 4.45 := by
    have hle := Real.log_le_log hq_pos hq_le80
    linarith
  -- Step 1: Δ / log q ≥ 0.504
  have hratio : (0.504 : ℝ) ≤ Δ / Real.log q := by
    rw [le_div_iff₀ hlogq_pos]
    rcases hq_cases with ⟨rfl, hΔ⟩ | ⟨h7, _, hΔ⟩
    · have hlog3 : Real.log 3 < (8 / 5 : ℝ) * Real.log 2 :=
        log_lt_of_pow_lt_two_pow (m := 8) (by norm_num : (0 : ℝ) < 3) (by decide : 0 < 5) (by norm_num)
      linarith
    · have hq7R : (7 : ℝ) ≤ q := by exact_mod_cast h7
      have hlog7_lo : (5 / 2 : ℝ) * Real.log 2 < Real.log 7 :=
        log_gt_of_two_pow_lt_pow (m := 5) (by decide : 0 < 2) (by norm_num)
      have hlog7_hi : Real.log 7 < (20 / 7 : ℝ) * Real.log 2 :=
        log_lt_of_pow_lt_two_pow (m := 20) (by norm_num : (0 : ℝ) < 7) (by decide : 0 < 7) (by norm_num)
      have hlin := log_le_linear (by norm_num : (0 : ℝ) < 7) hq_pos
      linarith
  -- Step 2: R^2 - 1 ≤ 2.02 * log q / E, hence |t| ≥ 0.245 * E
  let x : ℝ := 2 * Real.log q / (E : ℝ)
  have hx0 : 0 < x := by positivity
  have hx_small : x ≤ 0.003 := by
    dsimp only [x]
    rw [div_le_iff₀ hE_pos]
    linarith
  have hexp_le : Real.exp x - 1 ≤ 1.01 * x := by
    have h1 := exp_sub_one_le_div hx0.le (by linarith)
    have h2 : x / (1 - x) ≤ 1.01 * x := by
      rw [div_le_iff₀ (by linarith : 0 < 1 - x)]
      nlinarith
    linarith
  have hexp_pos : 0 < Real.exp x - 1 := by
    have : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx0
    linarith
  have hΔ_pos : 0 < Δ := by
    have : 0 < 0.504 * Real.log q := by positivity
    have := (le_div_iff₀ hlogq_pos).mp hratio
    linarith
  have ht_lower : (0.245 : ℝ) * E ≤ |t| := by
    have hdiv_ge : Δ / (1.01 * x) ≤ Δ / (Real.exp x - 1) :=
      div_le_div_of_nonneg_left hΔ_pos.le hexp_pos hexp_le
    have hrew : Δ / (1.01 * x) = (Δ / Real.log q) * E / 2.02 := by
      dsimp only [x]
      field_simp [hlogq_pos.ne', hE_pos.ne']
      ring
    rw [hrew] at hdiv_ge
    have hmul_E : (0.504 : ℝ) * E ≤ (Δ / Real.log q) * E :=
      mul_le_mul_of_nonneg_right hratio hE_pos.le
    have hstep : (0.504 : ℝ) * E / 2.02 ≤ (Δ / Real.log q) * E / 2.02 :=
      div_le_div_of_nonneg_right hmul_E (by norm_num)
    have hcoeff : (0.504 : ℝ) * E / 2.02 = (504 / 2020 : ℝ) * E := by ring
    dsimp only [x] at hdiv_ge
    linarith
  -- Step 3: Upper bound on t^2 from (6)
  have hd_posR : (0 : ℝ) < d := by positivity
  have hd_leR : (d : ℝ) ≤ 4 * E + 1 := by exact_mod_cast hd_le
  have hlogd : Real.log d ≤ 15 * Real.log 2 + (4 * (E : ℝ) + 1) / 16385 - 1 := by
    have h1 := Real.log_le_log hd_posR hd_leR
    have h2 := log_le_linear (by norm_num : (0 : ℝ) < 16385) (by linarith : (0 : ℝ) < 4 * E + 1)
    have h3 : Real.log 16385 < 15 * Real.log 2 := by
      simpa using log_lt_of_pow_lt_two_pow (m := 15) (by norm_num : (0 : ℝ) < 16385) (by decide : 0 < 1) (by norm_num)
    linarith
  have hloga : Real.log a ≤ 4 * Real.log q := by
    have := Real.log_le_log ha_pos ha_le
    rwa [Real.log_pow] at this
  have hnum_le : Real.log d + 1 / 2 + 2 * Real.log a ≤ 45.6 + (4 * (E : ℝ) + 1) / 16385 := by
    linarith
  have h1md : 1 - 1 / (d : ℝ) ≥ 1 / 2 := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd_pos
    have : 1 / (d : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd2
    linarith
  have hd_ratio : (d : ℝ) / (1 - 1 / (d : ℝ)) ≤ 4.01 * E := by
    have hsub_pos : 0 < 1 - 1 / (d : ℝ) := by linarith
    rw [div_le_iff₀ hsub_pos]
    by_cases hd_big : (1000 : ℝ) ≤ d
    · have : 1 / (d : ℝ) ≤ 1 / 1000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd_big
      nlinarith
    · push Not at hd_big
      nlinarith
  have ht2_upper : t ^ 2 ≤ 4.01 * E * (45.6 + (4 * (E : ℝ) + 1) / 16385) := by
    have hsub_pos : 0 < 1 - 1 / (d : ℝ) := by linarith
    have hstep1 : (d : ℝ) * (Real.log d + 1 / 2 + 2 * Real.log a) / (1 - 1 / (d : ℝ)) =
        ((d : ℝ) / (1 - 1 / (d : ℝ))) * (Real.log d + 1 / 2 + 2 * Real.log a) := by ring
    rw [hstep1] at ht_hi
    have hstep2 : ((d : ℝ) / (1 - 1 / (d : ℝ))) * (Real.log d + 1 / 2 + 2 * Real.log a) ≤
        ((d : ℝ) / (1 - 1 / (d : ℝ))) * (45.6 + (4 * (E : ℝ) + 1) / 16385) :=
      mul_le_mul_of_nonneg_left hnum_le (div_nonneg hd_posR.le hsub_pos.le)
    have hstep3 : ((d : ℝ) / (1 - 1 / (d : ℝ))) * (45.6 + (4 * (E : ℝ) + 1) / 16385) ≤
        4.01 * E * (45.6 + (4 * (E : ℝ) + 1) / 16385) :=
      mul_le_mul_of_nonneg_right hd_ratio (by positivity)
    linarith
  have ht2_lower : (0.245 * (E : ℝ)) ^ 2 ≤ t ^ 2 := by
    rw [← sq_abs t]
    nlinarith
  nlinarith

/-- **Section 9, Cutoff $e < 128$** for $\gcd(m, k) = 2$ ($L = 4, r = 2$, $q \in \{3, 7, 11, 19, 23, 27\}$):
combining $|t| \ge \frac{q-1}{2(R^2 - 1)} - 1/2$ with (6) ($d = 2e$, $a = q^2$) forces $e < 128$. -/
theorem e_lt_128_of_gcd_two {q e : ℕ} {t : ℝ}
    (hq_cases : q = 3 ∨ (7 ≤ q ∧ q ≤ 27))
    (ht_lo : (((q : ℝ) - 1) / 2) / (Real.exp (2 * Real.log q / (e : ℝ)) - 1) - 1 / 2 ≤ |t|)
    (ht_hi : t ^ 2 ≤ (2 * (e : ℝ)) * (Real.log (2 * (e : ℝ)) + 1 / 2 + 2 * Real.log ((q : ℝ) ^ 2)) /
        (1 - 1 / (2 * (e : ℝ)))) :
    e < 128 := by
  by_contra hge
  push Not at hge
  have heR : (128 : ℝ) ≤ e := by exact_mod_cast hge
  have he_pos : (0 : ℝ) < e := by linarith
  have hlog2 := log2_bounds
  have hlog2e : Real.log (2 * (e : ℝ)) ≤ 8 * Real.log 2 + (e : ℝ) / 128 - 1 := by
    have h1 := log_le_linear (by norm_num : (0 : ℝ) < 256) (by linarith : (0 : ℝ) < 2 * e)
    have h256 : Real.log 256 = 8 * Real.log 2 := by
      rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]; norm_num
    rw [h256] at h1
    linarith
  have h1m : (255 / 256 : ℝ) ≤ 1 - 1 / (2 * (e : ℝ)) := by
    have : 1 / (2 * (e : ℝ)) ≤ 1 / 256 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hd_ratio : (2 * (e : ℝ)) / (1 - 1 / (2 * (e : ℝ))) ≤ 2.008 * e := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - 1 / (2 * (e : ℝ)))]
    nlinarith
  rcases hq_cases with rfl | ⟨h7, h27⟩
  · -- Case q = 3
    simp only [Nat.cast_ofNat] at ht_lo ht_hi
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hlog3_hi : Real.log 3 < (8 / 5 : ℝ) * Real.log 2 :=
      log_lt_of_pow_lt_two_pow (m := 8) (by norm_num : (0 : ℝ) < 3) (by decide : 0 < 5) (by norm_num)
    let x : ℝ := 2 * Real.log 3 / (e : ℝ)
    have hx0 : 0 < x := by positivity
    have hx_le : x ≤ 0.018 := by
      dsimp only [x]; rw [div_le_iff₀ he_pos]; linarith
    have hexp_le : Real.exp x - 1 ≤ 1.02 * x := by
      have h1 := exp_sub_one_le_div hx0.le (by linarith)
      have h2 : x / (1 - x) ≤ 1.02 * x := by rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    have hexp_pos : 0 < Real.exp x - 1 := by linarith [Real.one_lt_exp_iff.mpr hx0]
    have hdiv_ge : (1 : ℝ) / (1.02 * x) ≤ ((3 : ℝ) - 1) / 2 / (Real.exp x - 1) := by
      rw [show ((3 : ℝ) - 1) / 2 = 1 by norm_num]
      exact div_le_div_of_nonneg_left zero_le_one hexp_pos hexp_le
    have hrew : (1 : ℝ) / (1.02 * x) = (e : ℝ) / (2.04 * Real.log 3) := by
      dsimp only [x]; field_simp [hlog3_pos.ne', he_pos.ne']; ring
    rw [hrew] at hdiv_ge
    dsimp only [x] at hdiv_ge
    have ht_lower : (0.42 : ℝ) * e ≤ |t| := by
      have hstep : (0.43 : ℝ) * e ≤ (e : ℝ) / (2.04 * Real.log 3) := by
        rw [le_div_iff₀ (by positivity : 0 < 2.04 * Real.log 3)]
        nlinarith
      linarith
    have hnum_le : Real.log (2 * (e : ℝ)) + 1 / 2 + 2 * Real.log ((3 : ℝ) ^ 2) ≤ 9.51 + (e : ℝ) / 128 := by
      rw [Real.log_pow]; push_cast; linarith
    have ht2_upper : t ^ 2 ≤ 2.008 * e * (9.51 + (e : ℝ) / 128) := by
      have hrew2 : (2 * (e : ℝ)) * (Real.log (2 * (e : ℝ)) + 1 / 2 + 2 * Real.log ((3 : ℝ) ^ 2)) /
          (1 - 1 / (2 * (e : ℝ))) =
          ((2 * (e : ℝ)) / (1 - 1 / (2 * (e : ℝ)))) *
          (Real.log (2 * (e : ℝ)) + 1 / 2 + 2 * Real.log ((3 : ℝ) ^ 2)) := by ring
      rw [hrew2] at ht_hi
      have h1 := mul_le_mul_of_nonneg_left hnum_le
        (div_nonneg (by positivity : (0 : ℝ) ≤ 2 * e) (by linarith : 0 < 1 - 1 / (2 * (e : ℝ))).le)
      have h2 := mul_le_mul_of_nonneg_right hd_ratio (by positivity : 0 ≤ 9.51 + (e : ℝ) / 128)
      linarith
    have ht2_lower : (0.42 * (e : ℝ)) ^ 2 ≤ t ^ 2 := by rw [← sq_abs t]; nlinarith
    nlinarith
  · -- Case 7 ≤ q ≤ 27
    have hq7R : (7 : ℝ) ≤ q := by exact_mod_cast h7
    have hq27R : (q : ℝ) ≤ 27 := by exact_mod_cast h27
    have hq_pos : (0 : ℝ) < q := by linarith
    have hlogq_pos : 0 < Real.log q := Real.log_pos (by linarith)
    have hlog27_hi : Real.log 27 < 5 * Real.log 2 := by
      simpa using log_lt_of_pow_lt_two_pow (m := 5) (by norm_num : (0 : ℝ) < 27) (by decide : 0 < 1) (by norm_num)
    have hlogq_le : Real.log q ≤ 3.47 := by linarith [Real.log_le_log hq_pos hq27R]
    have hlog7_lo : (5 / 2 : ℝ) * Real.log 2 < Real.log 7 :=
      log_gt_of_two_pow_lt_pow (m := 5) (by decide : 0 < 2) (by norm_num)
    have hlog7_hi : Real.log 7 < (20 / 7 : ℝ) * Real.log 2 :=
      log_lt_of_pow_lt_two_pow (m := 20) (by norm_num : (0 : ℝ) < 7) (by decide : 0 < 7) (by norm_num)
    have hratio : (1.51 : ℝ) ≤ (((q : ℝ) - 1) / 2) / Real.log q := by
      rw [le_div_iff₀ hlogq_pos]
      have hlin := log_le_linear (by norm_num : (0 : ℝ) < 7) hq_pos
      linarith
    let x : ℝ := 2 * Real.log q / (e : ℝ)
    have hx0 : 0 < x := by positivity
    have hx_le : x ≤ 0.055 := by
      dsimp only [x]; rw [div_le_iff₀ he_pos]; linarith
    have hexp_le : Real.exp x - 1 ≤ 1.06 * x := by
      have h1 := exp_sub_one_le_div hx0.le (by linarith)
      have h2 : x / (1 - x) ≤ 1.06 * x := by rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    have hexp_pos : 0 < Real.exp x - 1 := by linarith [Real.one_lt_exp_iff.mpr hx0]
    have ht_lower : (0.70 : ℝ) * e ≤ |t| := by
      have hdiv_ge : (((q : ℝ) - 1) / 2) / (1.06 * x) ≤ (((q : ℝ) - 1) / 2) / (Real.exp x - 1) :=
        div_le_div_of_nonneg_left (by linarith) hexp_pos hexp_le
      have hrew : (((q : ℝ) - 1) / 2) / (1.06 * x) = ((((q : ℝ) - 1) / 2) / Real.log q) * e / 2.12 := by
        dsimp only [x]; field_simp [hlogq_pos.ne', he_pos.ne']; ring
      rw [hrew] at hdiv_ge
      have hmul_e : (1.51 : ℝ) * e ≤ ((((q : ℝ) - 1) / 2) / Real.log q) * e :=
        mul_le_mul_of_nonneg_right hratio he_pos.le
      have hstep : (1.51 : ℝ) * e / 2.12 ≤ ((((q : ℝ) - 1) / 2) / Real.log q) * e / 2.12 :=
        div_le_div_of_nonneg_right hmul_e (by norm_num)
      have hcoeff : (1.51 : ℝ) * e / 2.12 = (151 / 212 : ℝ) * e := by ring
      dsimp only [x] at hdiv_ge
      linarith
    have hnum_le : Real.log (2 * (e : ℝ)) + 1 / 2 + 2 * Real.log ((q : ℝ) ^ 2) ≤ 19.0 + (e : ℝ) / 128 := by
      rw [Real.log_pow]; push_cast; linarith
    have ht2_upper : t ^ 2 ≤ 2.008 * e * (19.0 + (e : ℝ) / 128) := by
      have hrew2 : (2 * (e : ℝ)) * (Real.log (2 * (e : ℝ)) + 1 / 2 + 2 * Real.log ((q : ℝ) ^ 2)) /
          (1 - 1 / (2 * (e : ℝ))) =
          ((2 * (e : ℝ)) / (1 - 1 / (2 * (e : ℝ)))) *
          (Real.log (2 * (e : ℝ)) + 1 / 2 + 2 * Real.log ((q : ℝ) ^ 2)) := by ring
      rw [hrew2] at ht_hi
      have h1 := mul_le_mul_of_nonneg_left hnum_le
        (div_nonneg (by positivity : (0 : ℝ) ≤ 2 * e) (by linarith : 0 < 1 - 1 / (2 * (e : ℝ))).le)
      have h2 := mul_le_mul_of_nonneg_right hd_ratio (by positivity : 0 ≤ 19.0 + (e : ℝ) / 128)
      linarith
    have ht2_lower : (0.70 * (e : ℝ)) ^ 2 ≤ t ^ 2 := by rw [← sq_abs t]; nlinarith
    nlinarith

/-! ### Part 3: Sections 10–11 Universal Bounds (`q < L^5`, Boundary Log `G(z)`, and Theorem 2 Equation (8)) -/

/-- **Section 11**: For every $L \ge 4$, equation (4) forces $q < L^5$. -/
theorem q_lt_L_pow_five {L q : ℕ} (hL : 4 ≤ L) (_hq : 3 ≤ q)
    (h4 : (q : ℝ) ≤ ((L : ℝ) / 2) * (1 + (3 * (L : ℝ) / 2) * (Real.log q / Real.log 2))) :
    q < L ^ 5 := by
  by_contra hge
  push Not at hge
  have hLR : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have hL_pos : (0 : ℝ) < L := by linarith
  have hL5_pos : (0 : ℝ) < (L : ℝ) ^ 5 := by positivity
  have hqR : (L : ℝ) ^ 5 ≤ q := by exact_mod_cast hge
  have hq_pos : (0 : ℝ) < q := by linarith
  have hlog2 := log2_bounds
  have hL_lt_2L : (L : ℝ) < 2 ^ L := by
    have : L < 2 ^ L := Nat.lt_two_pow_self
    exact_mod_cast this
  have hlogL : Real.log L < (L : ℝ) * Real.log 2 := by
    have := Real.log_lt_log hL_pos hL_lt_2L
    rwa [Real.log_pow] at this
  have hlin := log_le_linear hL5_pos hq_pos
  rw [Real.log_pow] at hlin
  have hlog2q : Real.log q / Real.log 2 < 5 * (L : ℝ) + ((q : ℝ) / (L : ℝ) ^ 5 - 1) / Real.log 2 := by
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < Real.log 2)]
    have hmul : (5 * (L : ℝ) + ((q : ℝ) / (L : ℝ) ^ 5 - 1) / Real.log 2) * Real.log 2 =
        5 * (L : ℝ) * Real.log 2 + ((q : ℝ) / (L : ℝ) ^ 5 - 1) := by
      field_simp [show Real.log 2 ≠ 0 by linarith]
    linarith
  have hstep : ((q : ℝ) / (L : ℝ) ^ 5 - 1) / Real.log 2 ≤ 1.5 * ((q : ℝ) / (L : ℝ) ^ 5 - 1) := by
    have hnn : 0 ≤ (q : ℝ) / (L : ℝ) ^ 5 - 1 := by
      rw [sub_nonneg, le_div_iff₀ hL5_pos]; linarith
    have hdiv : 1 / Real.log 2 ≤ 1.5 := by
      rw [div_le_iff₀ (by linarith : 0 < Real.log 2)]; linarith
    calc ((q : ℝ) / (L : ℝ) ^ 5 - 1) / Real.log 2
        = ((q : ℝ) / (L : ℝ) ^ 5 - 1) * (1 / Real.log 2) := by ring
      _ ≤ ((q : ℝ) / (L : ℝ) ^ 5 - 1) * 1.5 := mul_le_mul_of_nonneg_left hdiv hnn
      _ = 1.5 * ((q : ℝ) / (L : ℝ) ^ 5 - 1) := by ring
  let t : ℝ := (q : ℝ) / (L : ℝ) ^ 5
  have ht1 : 1 ≤ t := by dsimp only [t]; rw [le_div_iff₀ hL5_pos]; linarith
  have hqt : (q : ℝ) = (L : ℝ) ^ 5 * t := by dsimp only [t]; field_simp [hL5_pos.ne']
  have hrhs_lt : ((L : ℝ) / 2) * (1 + (3 * (L : ℝ) / 2) * (Real.log q / Real.log 2)) <
      (L : ℝ) / 2 + (3 * (L : ℝ) ^ 2 / 4) * (5 * (L : ℝ) + 1.5 * (t - 1)) := by
    have h1 : Real.log q / Real.log 2 < 5 * (L : ℝ) + 1.5 * (t - 1) := by
      dsimp only [t]; linarith
    have hpos : 0 < 3 * (L : ℝ) ^ 2 / 4 := by positivity
    nlinarith
  have hL2 : 16 ≤ (L : ℝ) ^ 2 := by nlinarith
  have hL3 : 64 ≤ (L : ℝ) ^ 3 := by nlinarith
  have hL5_big : (L : ℝ) / 2 + (3 * (L : ℝ) ^ 2 / 4) * (5 * (L : ℝ) + 1.5 * (t - 1)) ≤ (L : ℝ) ^ 5 * t := by
    have h1 : (L : ℝ) / 2 + 15 / 4 * (L : ℝ) ^ 3 ≤ 4 * (L : ℝ) ^ 3 := by nlinarith
    have h2 : 4 * (L : ℝ) ^ 3 ≤ (1 / 2) * (L : ℝ) ^ 5 * t := by nlinarith
    have h3 : (3 * (L : ℝ) ^ 2 / 4) * (1.5 * (t - 1)) ≤ (1 / 2) * (L : ℝ) ^ 5 * t := by nlinarith
    linarith
  linarith

/-- **Section 10**: Elementary identity for the Taylor coefficients of `G(z) = (1 - Re z) * log ‖1 - z‖`:
`2 * Re z * Re (z ^ n) = Re (z ^ (n + 1)) + ‖z‖ ^ 2 * Re (z ^ (n - 1))` for all `n ≥ 1`. -/
lemma two_re_mul_re_pow (z : ℂ) (n : ℕ) (hn : 1 ≤ n) :
    2 * z.re * (z ^ n).re = (z ^ (n + 1)).re + ‖z‖ ^ 2 * (z ^ (n - 1)).re := by
  have h1 : ((2 * z.re : ℝ) : ℂ) = z + starRingEnd ℂ z := by
    rw [Complex.add_conj]
  have h2 : ((2 * z.re : ℝ) : ℂ) * z ^ n = z ^ (n + 1) + ((‖z‖ ^ 2 : ℝ) : ℂ) * z ^ (n - 1) := by
    rw [h1, add_mul, show z * z ^ n = z ^ (n + 1) by rw [pow_succ']]
    congr 1
    have hzn : z ^ n = z * z ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
    rw [hzn, ← mul_assoc, mul_comm (starRingEnd ℂ z) z, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hre := congrArg Complex.re h2
  rw [Complex.re_ofReal_mul, Complex.add_re, Complex.re_ofReal_mul] at hre
  exact hre

/-- **Section 10, Telescoping sum**: `∑_{n ≥ 1} n * |c_n| = 3 / 2` where `c_1 = -3/4`
and `c_n = 1 / (n * (n^2 - 1))` for `n ≥ 2`. -/
def coeffG (n : ℕ) : ℝ :=
  if n = 0 then 0 else if n = 1 then -3 / 4 else 1 / ((n : ℝ) * ((n : ℝ) ^ 2 - 1))

theorem hasSum_mul_abs_coeffG :
    HasSum (fun n : ℕ => (n : ℝ) * |coeffG n|) (3 / 2 : ℝ) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity)]
  have hpartial : ∀ N : ℕ, 2 ≤ N →
      ∑ n ∈ Finset.range (N + 1), (n : ℝ) * |coeffG n| =
        3 / 2 - 1 / (2 * (N : ℝ)) - 1 / (2 * ((N : ℝ) + 1)) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      simp [Finset.sum_range_succ, coeffG]
      norm_num
    | succ k hk ih =>
      rw [Finset.sum_range_succ, ih]
      have hk1 : k + 1 ≠ 0 := by omega
      have hk2 : k + 1 ≠ 1 := by omega
      have hkpos : (0 : ℝ) < k := by positivity
      have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hpos_den : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) ^ 2 - 1) := by
        have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
        push_cast
        nlinarith
      simp only [coeffG, hk1, hk2, ↓reduceIte, abs_of_pos (one_div_pos.mpr hpos_den)]
      push_cast
      have hfac : ((k : ℝ) + 1) ^ 2 - 1 = (k : ℝ) * ((k : ℝ) + 2) := by ring
      rw [hfac]
      field_simp [hkpos.ne', hk1pos.ne', hk2pos.ne']
      ring
  have hlim : Filter.Tendsto (fun N : ℕ => 3 / 2 - 1 / (2 * (N : ℝ)) - 1 / (2 * ((N : ℝ) + 1)))
      Filter.atTop (nhds (3 / 2 : ℝ)) := by
    have h1 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / (2 * (N : ℝ))) Filter.atTop (nhds 0) := by
      have := tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ)
      refine this.congr fun n => ?_; ring
    have h2 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / (2 * ((N : ℝ) + 1))) Filter.atTop (nhds 0) := by
      have hshift := (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
      refine hshift.congr fun n => ?_; simp; ring
    simpa using ((tendsto_const_nhds.sub h1).sub h2)
  have hlim_shift : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), (n : ℝ) * |coeffG n|)
      Filter.atTop (nhds (3 / 2 : ℝ)) := by
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    exact (hpartial N hN).symm
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp hlim_shift

/-- **Section 11, Removing the implicit logarithm (Equation (8))**:
For every $L \ge 4$, if $q < L^5$ and $E$ satisfies $E < 1024 L^2 (\log(2 E L^6))^3$,
then $E < 2^{24} L^2 (\log(2L))^3$. -/
theorem theorem2_remove_implicit_log {L E : ℕ} (hL : 4 ≤ L) (hE : 1 ≤ E)
    (hineq : (E : ℝ) < 1024 * (L : ℝ) ^ 2 * (Real.log (2 * (E : ℝ) * (L : ℝ) ^ 6)) ^ 3) :
    (E : ℝ) < (2 ^ 24 : ℝ) * (L : ℝ) ^ 2 * (Real.log (2 * (L : ℝ))) ^ 3 := by
  by_contra hge
  push Not at hge
  have hLR : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have hL_pos : (0 : ℝ) < L := by linarith
  have h2L_ge8 : (8 : ℝ) ≤ 2 * (L : ℝ) := by linarith
  have hlog2L_gt2 : (2 : ℝ) < Real.log (2 * (L : ℝ)) := by
    have hlog2 := log2_bounds
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 8) h2L_ge8
    linarith
  let E0 : ℝ := (2 ^ 24 : ℝ) * (L : ℝ) ^ 2 * (Real.log (2 * (L : ℝ))) ^ 3
  have hE0_pos : 0 < E0 := by positivity
  let s : ℝ := (E : ℝ) / E0
  have hs1 : 1 ≤ s := by dsimp only [s]; rw [le_div_iff₀ hE0_pos]; linarith
  have hs_pos : 0 < s := by linarith
  have hE_eq : (E : ℝ) = E0 * s := by dsimp only [s]; field_simp [hE0_pos.ne']
  have h2E0_lt : 2 * E0 * (L : ℝ) ^ 6 < (2 * (L : ℝ)) ^ 17 := by
    have hlog_lt : Real.log (2 * (L : ℝ)) < 2 * (L : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 2 * L)
      linarith
    have hlog3 : (Real.log (2 * (L : ℝ))) ^ 3 < (2 * (L : ℝ)) ^ 3 :=
      pow_lt_pow_left₀ hlog_lt (by linarith) (by decide : 3 ≠ 0)
    have h2_17 : (2 ^ 17 : ℝ) < (2 * (L : ℝ)) ^ 6 := by
      have : (8 : ℝ) ^ 6 ≤ (2 * (L : ℝ)) ^ 6 := pow_le_pow_left₀ (by norm_num) h2L_ge8 6
      linarith [show (2 ^ 17 : ℝ) < 8 ^ 6 by norm_num]
    calc 2 * E0 * (L : ℝ) ^ 6
        = (2 ^ 17 : ℝ) * (2 * (L : ℝ)) ^ 8 * (Real.log (2 * (L : ℝ))) ^ 3 := by dsimp only [E0]; ring
      _ < (2 ^ 17 : ℝ) * (2 * (L : ℝ)) ^ 8 * (2 * (L : ℝ)) ^ 3 := by
          exact mul_lt_mul_of_pos_left hlog3 (by positivity)
      _ = (2 ^ 17 : ℝ) * (2 * (L : ℝ)) ^ 11 := by ring
      _ < (2 * (L : ℝ)) ^ 6 * (2 * (L : ℝ)) ^ 11 := by
          exact mul_lt_mul_of_pos_right h2_17 (by positivity)
      _ = (2 * (L : ℝ)) ^ 17 := by ring
  have hlog_E0 : Real.log (2 * E0 * (L : ℝ) ^ 6) ≤ 17 * Real.log (2 * (L : ℝ)) := by
    have h1 := Real.log_lt_log (by positivity) h2E0_lt
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  let w : ℝ := s ^ ((1 : ℝ) / 3)
  have hw1 : 1 ≤ w := Real.one_le_rpow hs1 (by norm_num)
  have hw3 : w ^ 3 = s := by
    dsimp only [w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le]
    norm_num
  have hlog_s : Real.log s ≤ 3 * (w - 1) := by
    rw [← hw3, Real.log_pow]
    push_cast
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < w)
    linarith
  have hlog_E_eq : Real.log (2 * (E : ℝ) * (L : ℝ) ^ 6) =
      Real.log (2 * E0 * (L : ℝ) ^ 6) + Real.log s := by
    rw [hE_eq, show 2 * (E0 * s) * (L : ℝ) ^ 6 = (2 * E0 * (L : ℝ) ^ 6) * s by ring,
      Real.log_mul (by positivity) hs_pos.ne']
  have hlog_E_le : Real.log (2 * (E : ℝ) * (L : ℝ) ^ 6) ≤ 20 * Real.log (2 * (L : ℝ)) * w := by
    rw [hlog_E_eq]
    have h1 : 17 * Real.log (2 * (L : ℝ)) + 3 * (w - 1) ≤ 20 * Real.log (2 * (L : ℝ)) * w := by
      nlinarith
    linarith
  have hlog_E_nonneg : 0 ≤ Real.log (2 * (E : ℝ) * (L : ℝ) ^ 6) :=
    Real.log_nonneg (by
      have hER : (1 : ℝ) ≤ E := by exact_mod_cast hE
      have : (1 : ℝ) ≤ (L : ℝ) ^ 6 := one_le_pow₀ (by linarith)
      nlinarith)
  have hcube : (Real.log (2 * (E : ℝ) * (L : ℝ) ^ 6)) ^ 3 ≤
      (20 * Real.log (2 * (L : ℝ)) * w) ^ 3 :=
    pow_le_pow_left₀ hlog_E_nonneg hlog_E_le 3
  have hrhs_bound : 1024 * (L : ℝ) ^ 2 * (Real.log (2 * (E : ℝ) * (L : ℝ) ^ 6)) ^ 3 ≤ (E : ℝ) := by
    calc 1024 * (L : ℝ) ^ 2 * (Real.log (2 * (E : ℝ) * (L : ℝ) ^ 6)) ^ 3
        ≤ 1024 * (L : ℝ) ^ 2 * (20 * Real.log (2 * (L : ℝ)) * w) ^ 3 :=
          mul_le_mul_of_nonneg_left hcube (by positivity)
      _ = (1024 * 8000 : ℝ) * (L : ℝ) ^ 2 * (Real.log (2 * (L : ℝ))) ^ 3 * w ^ 3 := by ring
      _ = (1024 * 8000 : ℝ) * (L : ℝ) ^ 2 * (Real.log (2 * (L : ℝ))) ^ 3 * s := by rw [hw3]
      _ ≤ (2 ^ 24 : ℝ) * (L : ℝ) ^ 2 * (Real.log (2 * (L : ℝ))) ^ 3 * s := by
          have hpos_fac : 0 ≤ (L : ℝ) ^ 2 * (Real.log (2 * (L : ℝ))) ^ 3 * s := by positivity
          nlinarith [show (1024 * 8000 : ℝ) ≤ 2 ^ 24 by norm_num]
      _ = E0 * s := by dsimp only [E0]
      _ = (E : ℝ) := hE_eq.symm
  linarith

/-- **Section 11, Completing Theorem 2**: From the quantitative inequality
`u * E ≤ 8 * L * u * √(E * M^3) + 2 * L * M + 3 * (K + 1) + 4 * u * M^2 + 8 * L * u * M^2`
(with `1 ≤ u`, `4 ≤ L`, `K ≤ 3 * u * √(E * M)`, `M = log(2 * N * q)`), we obtain
`E < 1024 * L^2 * M^3`, and hence `E < 2^24 * L^2 * (log(2L))^3`. -/
theorem theorem2_explicit_E_bound {L u E q : ℕ} {K : ℝ}
    (hL : 4 ≤ L) (hu : 1 ≤ u) (hE : 2 ≤ E) (hq : 3 ≤ q) (hqL : q < L ^ 5)
    (hK : K ≤ 3 * (u : ℝ) * Real.sqrt ((E : ℝ) * Real.log (2 * ((L * E : ℕ) : ℝ) * (q : ℝ))))
    (hmain : (u : ℝ) * (E : ℝ) ≤
      8 * (L : ℝ) * (u : ℝ) * Real.sqrt ((E : ℝ) * (Real.log (2 * ((L * E : ℕ) : ℝ) * (q : ℝ))) ^ 3)
      + 2 * (L : ℝ) * Real.log (2 * ((L * E : ℕ) : ℝ) * (q : ℝ))
      + 3 * (K + 1)
      + 4 * (u : ℝ) * (Real.log (2 * ((L * E : ℕ) : ℝ) * (q : ℝ))) ^ 2
      + 8 * (L : ℝ) * (u : ℝ) * (Real.log (2 * ((L * E : ℕ) : ℝ) * (q : ℝ))) ^ 2) :
    (E : ℝ) < (2 ^ 24 : ℝ) * (L : ℝ) ^ 2 * (Real.log (2 * (L : ℝ))) ^ 3 := by
  let M : ℝ := Real.log (2 * ((L * E : ℕ) : ℝ) * (q : ℝ))
  have hLR : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have huR : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hER : (2 : ℝ) ≤ E := by exact_mod_cast hE
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have h2NEq : (48 : ℝ) ≤ 2 * ((L * E : ℕ) : ℝ) * (q : ℝ) := by
    have hLE : (8 : ℝ) ≤ (L : ℝ) * (E : ℝ) := by nlinarith
    push_cast
    nlinarith
  have hM_gt3 : (3 : ℝ) < M := by
    dsimp only [M]
    have hlog2 := log2_bounds
    have h32 : Real.log 32 = 5 * Real.log 2 := by
      rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 32) (by linarith : (32 : ℝ) ≤ 2 * ((L * E : ℕ) : ℝ) * q)
    linarith
  have hM_pos : 0 < M := by linarith
  have hsqrt_le : Real.sqrt ((E : ℝ) * M) ≤ Real.sqrt ((E : ℝ) * M ^ 3) := by
    apply Real.sqrt_le_sqrt
    have : M ≤ M ^ 3 := by nlinarith
    nlinarith
  have hE_quad : (E : ℝ) ≤ 20 * (L : ℝ) * Real.sqrt ((E : ℝ) * M ^ 3) + 20 * (L : ℝ) * M ^ 2 := by
    have hu_pos : (0 : ℝ) < u := by linarith
    have hstep : (u : ℝ) * (E : ℝ) ≤
        (u : ℝ) * (20 * (L : ℝ) * Real.sqrt ((E : ℝ) * M ^ 3) + 20 * (L : ℝ) * M ^ 2) := by
      have h1 : 3 * K ≤ 12 * (L : ℝ) * (u : ℝ) * Real.sqrt ((E : ℝ) * M ^ 3) := by
        have hsqrt_nn : 0 ≤ Real.sqrt ((E : ℝ) * M ^ 3) := Real.sqrt_nonneg _
        have hLu : 1 ≤ (L : ℝ) * (u : ℝ) := by nlinarith
        have h9 : 9 * (u : ℝ) * Real.sqrt ((E : ℝ) * M ^ 3) ≤
            12 * (L : ℝ) * (u : ℝ) * Real.sqrt ((E : ℝ) * M ^ 3) := by
          have : 9 * (u : ℝ) ≤ 12 * (L : ℝ) * (u : ℝ) := by nlinarith
          exact mul_le_mul_of_nonneg_right this hsqrt_nn
        have hK3 : 3 * K ≤ 9 * (u : ℝ) * Real.sqrt ((E : ℝ) * M ^ 3) := by
          dsimp only [M] at hsqrt_le ⊢
          nlinarith
        linarith
      have h2 : 2 * (L : ℝ) * M + 3 + 4 * (u : ℝ) * M ^ 2 + 8 * (L : ℝ) * (u : ℝ) * M ^ 2 ≤
          20 * (L : ℝ) * (u : ℝ) * M ^ 2 := by
        have hM2 : 9 ≤ M ^ 2 := by nlinarith
        have hLM : 2 * (L : ℝ) * M ≤ 2 * (L : ℝ) * (u : ℝ) * M ^ 2 := by
          have h1 : M ≤ (u : ℝ) * M ^ 2 := by nlinarith
          nlinarith
        have h3le : (3 : ℝ) ≤ (L : ℝ) * (u : ℝ) * M ^ 2 := by
          have : (4 : ℝ) ≤ (L : ℝ) * (u : ℝ) := by nlinarith
          nlinarith
        have h4u : 4 * (u : ℝ) * M ^ 2 ≤ (L : ℝ) * (u : ℝ) * M ^ 2 := by
          have : 4 * (u : ℝ) ≤ (L : ℝ) * (u : ℝ) := by nlinarith
          exact mul_le_mul_of_nonneg_right this (sq_nonneg M)
        linarith
      dsimp only [M] at h1 h2 ⊢
      linarith
    nlinarith
  have hE_lt_1024 : (E : ℝ) < 1024 * (L : ℝ) ^ 2 * M ^ 3 := by
    by_contra hge
    push Not at hge
    have hE_pos : (0 : ℝ) < E := by linarith
    have hterm1 : 20 * (L : ℝ) * Real.sqrt ((E : ℝ) * M ^ 3) ≤ (20 / 32 : ℝ) * (E : ℝ) := by
      have hsq : ((E : ℝ) * M ^ 3) ≤ ((E : ℝ) / (32 * (L : ℝ))) ^ 2 := by
        rw [div_pow, le_div_iff₀ (by positivity : (0 : ℝ) < (32 * (L : ℝ)) ^ 2)]
        nlinarith
      have hrt : Real.sqrt ((E : ℝ) * M ^ 3) ≤ (E : ℝ) / (32 * (L : ℝ)) := by
        calc Real.sqrt ((E : ℝ) * M ^ 3) ≤ Real.sqrt (((E : ℝ) / (32 * (L : ℝ))) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = (E : ℝ) / (32 * (L : ℝ)) := Real.sqrt_sq (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hrt (by positivity : (0 : ℝ) ≤ 20 * L)
      have hrew : 20 * (L : ℝ) * ((E : ℝ) / (32 * (L : ℝ))) = (20 / 32 : ℝ) * (E : ℝ) := by
        field_simp [show (L : ℝ) ≠ 0 by linarith]
      linarith
    have hterm2 : 20 * (L : ℝ) * M ^ 2 < (12 / 32 : ℝ) * (E : ℝ) := by
      have hLM : 20 * (L : ℝ) < (12 / 32 : ℝ) * (1024 * (L : ℝ) ^ 2 * M) := by
        have h1 : 12 ≤ (L : ℝ) * M := by nlinarith
        nlinarith
      have hmul := mul_lt_mul_of_pos_right hLM (by positivity : 0 < M ^ 2)
      have hrew : (12 / 32 : ℝ) * (1024 * (L : ℝ) ^ 2 * M) * M ^ 2 =
          (12 / 32 : ℝ) * (1024 * (L : ℝ) ^ 2 * M ^ 3) := by ring
      rw [hrew] at hmul
      linarith
    linarith
  have hM_lt : M < Real.log (2 * (E : ℝ) * (L : ℝ) ^ 6) := by
    dsimp only [M]
    apply Real.log_lt_log (by positivity)
    have hq_ltR : (q : ℝ) < (L : ℝ) ^ 5 := by exact_mod_cast hqL
    have h2LE_pos : (0 : ℝ) < 2 * (L : ℝ) * (E : ℝ) := by positivity
    push_cast
    have := mul_lt_mul_of_pos_left hq_ltR h2LE_pos
    calc 2 * ((L : ℝ) * (E : ℝ)) * (q : ℝ) = 2 * (L : ℝ) * (E : ℝ) * (q : ℝ) := by ring
      _ < 2 * (L : ℝ) * (E : ℝ) * (L : ℝ) ^ 5 := this
      _ = 2 * (E : ℝ) * (L : ℝ) ^ 6 := by ring
  have hE_lt_impl : (E : ℝ) < 1024 * (L : ℝ) ^ 2 * (Real.log (2 * (E : ℝ) * (L : ℝ) ^ 6)) ^ 3 := by
    have hcube : M ^ 3 < (Real.log (2 * (E : ℝ) * (L : ℝ) ^ 6)) ^ 3 :=
      pow_lt_pow_left₀ hM_lt hM_pos.le (by decide : 3 ≠ 0)
    have : 1024 * (L : ℝ) ^ 2 * M ^ 3 < 1024 * (L : ℝ) ^ 2 * (Real.log (2 * (E : ℝ) * (L : ℝ) ^ 6)) ^ 3 :=
      mul_lt_mul_of_pos_left hcube (by positivity)
    linarith
  exact theorem2_remove_implicit_log hL (by omega) hE_lt_impl

/-- **Theorem 2, Finiteness Consequence**: For any fixed positive integer $b$, the set of triples
$(p, m, k)$ with $p \ge 3$, $m = b E$, $k = b H$, $q = p^H < (2b)^5$, and
$E < 2^{24} (2b)^2 (\log(4b))^3$ is finite. -/
theorem theorem2_finite_triples (b : ℕ) (_hb : 1 ≤ b) :
    Set.Finite {t : ℕ × ℕ × ℕ |
      ∃ E H : ℕ, 3 ≤ t.1 ∧ 1 ≤ H ∧ t.2.1 = b * E ∧ t.2.2 = b * H ∧
        t.1 ^ H < (2 * b) ^ 5 ∧
        (E : ℝ) < (2 ^ 24 : ℝ) * ((2 * b : ℕ) : ℝ) ^ 2 * (Real.log (2 * ((2 * b : ℕ) : ℝ))) ^ 3} := by
  let Qmax : ℕ := (2 * b) ^ 5
  let Emax : ℕ := Nat.ceil ((2 ^ 24 : ℝ) * ((2 * b : ℕ) : ℝ) ^ 2 * (Real.log (2 * ((2 * b : ℕ) : ℝ))) ^ 3) + 1
  refine ((Set.finite_Iio Qmax).prod ((Set.finite_Iio (b * Emax + 1)).prod (Set.finite_Iio (b * Qmax + 1)))).subset ?_
  rintro ⟨p, m, k⟩ ⟨E, H, hp3, hH1, hm, hk, hq_lt, hE_lt⟩
  dsimp only at hp3 hm hk hq_lt
  subst hm; subst hk
  refine ⟨?_, ?_, ?_⟩
  · have hp_le : p ≤ p ^ H := Nat.le_self_pow (by omega : H ≠ 0) p
    exact lt_of_le_of_lt hp_le hq_lt
  · have hE_le : E ≤ Emax := by
      have hceil : E ≤ Nat.ceil ((2 ^ 24 : ℝ) * ((2 * b : ℕ) : ℝ) ^ 2 * (Real.log (2 * ((2 * b : ℕ) : ℝ))) ^ 3) :=
        Nat.cast_le.mp (hE_lt.le.trans (Nat.le_ceil _))
      dsimp only [Emax]
      omega
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_left b hE_le)
  · have hH_lt : H < Qmax := by
      have h1 : H < 2 ^ H := Nat.lt_two_pow_self
      have h2 : 2 ^ H ≤ p ^ H := Nat.pow_le_pow_left (by omega) H
      exact lt_of_lt_of_le h1 (le_trans h2 hq_lt.le)
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_left b hH_lt.le)

#print axioms q_lt_81_of_bound
#print axioms q_lt_31_of_gcd_two
#print axioms E_lt_4096_of_L_le_8
#print axioms e_lt_128_of_gcd_two
#print axioms q_lt_L_pow_five
#print axioms hasSum_mul_abs_coeffG
#print axioms theorem2_explicit_E_bound
#print axioms theorem2_finite_triples
end Posed5837
