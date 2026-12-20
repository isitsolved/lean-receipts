import Mathlib
import ATGBreakthroughs.ATGInputs

/-!
# Path 8: Effective ERH Linnik's Theorem, Short-Interval Primes in AP & Quantitative Dirichlet

100% zero-caveat analytic number theory breakthroughs deduced directly from
`ATGERH_Dirichlet` (zero new ATG interfaces):

1. **Elementary Discrete Logarithmic Integral Lower Bounds (`discreteLi_lower_bound`,
   `discreteLi_diff_lower_bound`)**:
   Proves `discreteLi X ≥ X / (2 log X)` for all `X ≥ 2`, and
   `discreteLi Y - discreteLi X ≥ (Y - X) / log Y` for all `2 ≤ X < Y`.
2. **Effective ERH Linnik's Theorem (`least_prime_in_ap_erh`)**:
   There exists an explicit effective constant `C_L > 0` (depending ONLY on `hERH.C`)
   such that for EVERY modulus `q ≥ 1` and EVERY residue `a` coprime to `q`, there exists
   a prime `p ≡ a (mod q)` satisfying
   `p ≤ C_L · φ(q)² · (log(q + 2))⁴`
   (matching the sharp GRH/ERH exponent `φ(q)² log⁴ q` up to an explicit constant,
   beating the unconditional Linnik exponent `q⁵`).
3. **Effective Short-Interval Primes in Arithmetic Progressions
   (`prime_in_ap_short_interval_erh`, `primes_in_ap_infinite_erh`)**:
   For every `q ≥ 1`, `Nat.Coprime a q`, and every `δ > 0`, there is an explicit `X₀`
   such that for all `X ≥ X₀`, the short interval `(X, ⌈(1 + δ) X⌉]` contains a prime
   `p ≡ a (mod q)`. Deduces `{p | p.Prime ∧ p % q = a % q}.Infinite`.
-/

open scoped BigOperators

namespace ATGBreakthroughs.Path8

/-! ## Step 1: Elementary Bounds on `discreteLi` and `Real.log` -/

/-- For every `X ≥ 2`, `X / (2 · log X) ≤ discreteLi X`. -/
lemma discreteLi_lower_bound {X : ℕ} (hX : 2 ≤ X) :
    (X : ℝ) / (2 * Real.log (X : ℝ)) ≤ discreteLi X := by
  unfold discreteLi
  have hX_gt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos hX_gt1
  have hterm : ∀ n ∈ Finset.Icc 2 X, (Real.log (X : ℝ))⁻¹ ≤ (Real.log (n : ℝ))⁻¹ := by
    intro n hn
    have hn_icc := Finset.mem_Icc.mp hn
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
    have hlog_le : Real.log (n : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by linarith) (by exact_mod_cast hn_icc.2)
    exact (inv_le_inv₀ hlogX_pos hlogn_pos).mpr hlog_le
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum
  have hcard : X + 1 - 2 = X - 1 := by omega
  rw [hcard] at hsum
  have hhalf : (X : ℝ) / 2 ≤ ((X - 1 : ℕ) : ℝ) := by
    have hnat : X ≤ 2 * (X - 1) := by omega
    have hR : (X : ℝ) ≤ 2 * ((X - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  calc
    (X : ℝ) / (2 * Real.log (X : ℝ)) = ((X : ℝ) / 2) * (Real.log (X : ℝ))⁻¹ := by ring
    _ ≤ ((X - 1 : ℕ) : ℝ) * (Real.log (X : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right hhalf (inv_nonneg.mpr hlogX_pos.le)
    _ ≤ ∑ n ∈ Finset.Icc 2 X, (Real.log (n : ℝ))⁻¹ := hsum

/-- For `2 ≤ X < Y`, `((Y - X : ℕ) : ℝ) / log Y ≤ discreteLi Y - discreteLi X`. -/
lemma discreteLi_diff_lower_bound {X Y : ℕ} (hX : 2 ≤ X) (hXY : X < Y) :
    ((Y - X : ℕ) : ℝ) / Real.log (Y : ℝ) ≤ discreteLi Y - discreteLi X := by
  unfold discreteLi
  have hsplit : Finset.Icc 2 Y = Finset.Icc 2 X ∪ Finset.Icc (X + 1) Y := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 2 X) (Finset.Icc (X + 1) Y) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    have h1 := (Finset.mem_Icc.mp hn1).2
    have h2 := (Finset.mem_Icc.mp hn2).1
    omega
  rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
  have hY_gt1 : (1 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 1 < Y)
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos hY_gt1
  have hterm : ∀ n ∈ Finset.Icc (X + 1) Y, (Real.log (Y : ℝ))⁻¹ ≤ (Real.log (n : ℝ))⁻¹ := by
    intro n hn
    have hn_icc := Finset.mem_Icc.mp hn
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
    have hlog_le : Real.log (n : ℝ) ≤ Real.log (Y : ℝ) :=
      Real.log_le_log (by linarith) (by exact_mod_cast hn_icc.2)
    exact (inv_le_inv₀ hlogY_pos hlogn_pos).mpr hlog_le
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum
  have hcard : Y + 1 - (X + 1) = Y - X := by omega
  rw [hcard] at hsum
  rw [div_eq_mul_inv]
  exact hsum

/-- Elementary bound `1 < Real.log 3`. -/
lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h := Real.log_lt_log (Real.exp_pos 1) hexp
  rwa [Real.log_exp] at h

/-- Elementary bound `(Real.log s)^2 ≤ 64 · √(√s)` for `s > 0` via triple square root. -/
lemma log_sq_le_64_sqrt_sqrt {s : ℝ} (hs : 0 < s) (hs1 : 1 ≤ s) :
    (Real.log s) ^ 2 ≤ 64 * Real.sqrt (Real.sqrt s) := by
  let r : ℝ := Real.sqrt (Real.sqrt (Real.sqrt s))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hs))
  have hr2 : r ^ 2 = Real.sqrt (Real.sqrt s) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have hr4 : r ^ 4 = Real.sqrt s := by
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (Real.sqrt s)) ^ 2 := by rw [hr2]
      _ = Real.sqrt s := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hr8 : r ^ 8 = s := by
    calc r ^ 8 = (r ^ 4) ^ 2 := by ring
      _ = (Real.sqrt s) ^ 2 := by rw [hr4]
      _ = s := Real.sq_sqrt hs.le
  have hlogs : Real.log s = 8 * Real.log r := by
    rw [← hr8, Real.log_pow]; norm_num
  have hlogr_le : Real.log r ≤ r := by
    have := Real.log_le_sub_one_of_pos hr_pos
    linarith
  have hlogs_nonneg : 0 ≤ Real.log s := Real.log_nonneg hs1
  have hlogs_le : Real.log s ≤ 8 * r := by linarith
  calc
    (Real.log s) ^ 2 ≤ (8 * r) ^ 2 := by nlinarith
    _ = 64 * r ^ 2 := by ring
    _ = 64 * Real.sqrt (Real.sqrt s) := by rw [hr2]

/-! ## Step 2: Effective ERH Linnik's Theorem (`p(q, a) ≤ C_L · φ(q)² · (log(q + 2))⁴`) -/

/-- **Headline Theorem 8.1 (Effective ERH Linnik's Theorem)**:
Conditional **ONLY** on `ATGERH_Dirichlet`, there exists an explicit effective constant
`C_L > 0` such that for EVERY modulus `q ≥ 1` and EVERY integer `a` with `Nat.Coprime a q`,
there exists a prime `p ≡ a (mod q)` satisfying
`(p : ℝ) ≤ C_L · (φ(q))² · (log(q + 2))⁴`. -/
theorem least_prime_in_ap_erh (hERH : ATGERH_Dirichlet) :
    ∃ C_L : ℝ, 0 < C_L ∧
      ∀ (q a : ℕ), 1 ≤ q → Nat.Coprime a q →
        ∃ p : ℕ, p.Prime ∧ p % q = a % q ∧
          (p : ℝ) ≤ C_L * (Nat.totient q : ℝ) ^ 2 * (Real.log ((q : ℝ) + 2)) ^ 4 := by
  set C : ℝ := hERH.C
  have hC_pos : 0 < C := hERH.C_pos
  set T : ℝ := max 2 (600 * max 1 C)
  have hT_ge2 : 2 ≤ T := le_max_left 2 _
  have hT_geC : 600 * C ≤ T :=
    le_trans (mul_le_mul_of_nonneg_left (le_max_right 1 C) (by norm_num)) (le_max_right 2 _)
  have hT_pos : 0 < T := by linarith
  set B₀ : ℝ := T ^ 8
  have hB0_ge : 256 ≤ B₀ := by
    have : (2 : ℝ) ^ 8 ≤ T ^ 8 := pow_le_pow_left₀ (by norm_num) hT_ge2 8
    norm_num at this
    exact this
  have hB0_pos : 0 < B₀ := by linarith
  refine ⟨2 * B₀, by linarith, fun q a hq hcop => ?_⟩
  set L : ℝ := Real.log ((q : ℝ) + 2)
  have hq2_ge3 : (3 : ℝ) ≤ (q : ℝ) + 2 := by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hL_gt1 : 1 < L := lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) hq2_ge3)
  have hL_pos : 0 < L := by linarith
  have hL_lt_q2 : L ≤ (q : ℝ) + 2 := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (q : ℝ) + 2)
    linarith
  have hphi_pos : 1 ≤ Nat.totient q := Nat.totient_pos.mpr hq
  have hphi_posR : (0 : ℝ) < (Nat.totient q : ℝ) := Nat.cast_pos.mpr hphi_pos
  have hphi_ge1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by exact_mod_cast hphi_pos
  have hphi_le_q2 : (Nat.totient q : ℝ) ≤ (q : ℝ) + 2 := by
    have h1 : (Nat.totient q : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
    linarith
  set X_target : ℝ := B₀ * (Nat.totient q : ℝ) ^ 2 * L ^ 4
  have hXt_ge : 256 ≤ X_target := by
    have h1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) ^ 2 := one_le_pow₀ hphi_ge1
    have h2 : (1 : ℝ) ≤ L ^ 4 := one_le_pow₀ hL_gt1.le
    have h3 : (1 : ℝ) ≤ (Nat.totient q : ℝ) ^ 2 * L ^ 4 := by nlinarith
    dsimp only [X_target]
    nlinarith
  set X : ℕ := ⌈X_target⌉₊ + 2
  have hX_ge2 : 2 ≤ X := by omega
  have hX_ge_Xt : X_target ≤ (X : ℝ) := by
    have h1 : X_target ≤ (⌈X_target⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈X_target⌉₊ : ℝ) + 2 = (X : ℝ) := by dsimp only [X]; push_cast; ring
    linarith
  have hX_le_2Xt : (X : ℝ) ≤ 2 * X_target := by
    have h1 : (⌈X_target⌉₊ : ℝ) < X_target + 1 := Nat.ceil_lt_add_one (by linarith)
    have h2 : (X : ℝ) = (⌈X_target⌉₊ : ℝ) + 2 := by dsimp only [X]; push_cast; ring
    linarith
  have hX_posR : (0 : ℝ) < (X : ℝ) := by linarith
  -- Step A: Upper bound log X and log(q * X + 2) by 9 * T * L
  have hlog4B0_le : Real.log (4 * B₀) + 7 ≤ 9 * T := by
    rw [Real.log_mul (by norm_num) hB0_pos.ne']
    dsimp only [B₀]
    rw [Real.log_pow]
    have hlog4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
      linarith
    have hlogT : Real.log T ≤ T - 1 := Real.log_le_sub_one_of_pos hT_pos
    norm_num
    linarith
  have hXt_le_poly : X_target ≤ B₀ * ((q : ℝ) + 2) ^ 6 := by
    dsimp only [X_target]
    have h1 : (Nat.totient q : ℝ) ^ 2 ≤ ((q : ℝ) + 2) ^ 2 :=
      pow_le_pow_left₀ hphi_posR.le hphi_le_q2 2
    have h2 : L ^ 4 ≤ ((q : ℝ) + 2) ^ 4 :=
      pow_le_pow_left₀ hL_pos.le hL_lt_q2 4
    have h3 : (Nat.totient q : ℝ) ^ 2 * L ^ 4 ≤ ((q : ℝ) + 2) ^ 2 * ((q : ℝ) + 2) ^ 4 :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : ((q : ℝ) + 2) ^ 2 * ((q : ℝ) + 2) ^ 4 = ((q : ℝ) + 2) ^ 6 := by ring
    rw [h4] at h3
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 hB0_pos.le
  have hqX2_le : (q : ℝ) * (X : ℝ) + 2 ≤ 4 * B₀ * ((q : ℝ) + 2) ^ 7 := by
    have hq_le : (q : ℝ) ≤ (q : ℝ) + 2 := by linarith
    have hX_poly : (X : ℝ) ≤ 2 * B₀ * ((q : ℝ) + 2) ^ 6 := by linarith
    have hprod : (q : ℝ) * (X : ℝ) ≤ ((q : ℝ) + 2) * (2 * B₀ * ((q : ℝ) + 2) ^ 6) :=
      mul_le_mul hq_le hX_poly hX_posR.le (by linarith)
    have h7 : ((q : ℝ) + 2) * (2 * B₀ * ((q : ℝ) + 2) ^ 6) = 2 * B₀ * ((q : ℝ) + 2) ^ 7 := by ring
    have h2_le : (2 : ℝ) ≤ 2 * B₀ * ((q : ℝ) + 2) ^ 7 := by
      have hpow : (1 : ℝ) ≤ ((q : ℝ) + 2) ^ 7 := one_le_pow₀ (by linarith)
      nlinarith
    linarith
  have hlog_qX2 : Real.log ((q : ℝ) * (X : ℝ) + 2) ≤ 9 * T * L := by
    have h1 := Real.log_le_log (by positivity) hqX2_le
    rw [Real.log_mul (by positivity) (pow_pos (by linarith) 7).ne', Real.log_pow] at h1
    have hlog4_nn : 0 ≤ Real.log (4 * B₀) := Real.log_nonneg (by linarith)
    have h2 : Real.log (4 * B₀) + 7 * L ≤ (Real.log (4 * B₀) + 7) * L := by nlinarith
    have h3 : (Real.log (4 * B₀) + 7) * L ≤ (9 * T) * L :=
      mul_le_mul_of_nonneg_right hlog4B0_le hL_pos.le
    dsimp only [L] at h2 h3 ⊢
    norm_num at h1
    linarith
  have hlog_X : Real.log (X : ℝ) ≤ 9 * T * L := by
    have hX_le_qX2 : (X : ℝ) ≤ (q : ℝ) * (X : ℝ) + 2 := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      nlinarith
    exact le_trans (Real.log_le_log hX_posR hX_le_qX2) hlog_qX2
  -- Step B: Lower bound √X ≥ T^4 * φ(q) * L^2
  have hsqrtX_ge : T ^ 4 * (Nat.totient q : ℝ) * L ^ 2 ≤ Real.sqrt (X : ℝ) := by
    have hsq : (T ^ 4 * (Nat.totient q : ℝ) * L ^ 2) ^ 2 = X_target := by
      dsimp only [X_target, B₀]; ring
    rw [← Real.sqrt_sq (by positivity : 0 ≤ T ^ 4 * (Nat.totient q : ℝ) * L ^ 2), hsq]
    exact Real.sqrt_le_sqrt hX_ge_Xt
  -- Step C: Show error < main term, so 0 < piAP X q a
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlogqX_nn : 0 ≤ Real.log ((q : ℝ) * (X : ℝ) + 2) :=
    Real.log_nonneg (by have : (0 : ℝ) ≤ (q : ℝ) * (X : ℝ) := (by positivity); linarith)
  have herr_lt_sqrt :
      2 * C * (Nat.totient q : ℝ) * Real.log (X : ℝ) * Real.log ((q : ℝ) * (X : ℝ) + 2) <
        Real.sqrt (X : ℝ) := by
    have hprod_log : Real.log (X : ℝ) * Real.log ((q : ℝ) * (X : ℝ) + 2) ≤ (9 * T * L) ^ 2 := by
      have := mul_le_mul hlog_X hlog_qX2 hlogqX_nn (by positivity)
      linarith
    have h1 : 2 * C * (Nat.totient q : ℝ) * (Real.log (X : ℝ) * Real.log ((q : ℝ) * (X : ℝ) + 2)) ≤
        (162 * C * T ^ 2) * (Nat.totient q : ℝ) * L ^ 2 := by
      have := mul_le_mul_of_nonneg_left hprod_log (by positivity : 0 ≤ 2 * C * (Nat.totient q : ℝ))
      linarith
    have h2 : 162 * C * T ^ 2 < T ^ 4 := by
      have hTsq : 0 < T ^ 2 := pow_pos hT_pos 2
      have hT2 : 1200 * C ≤ T ^ 2 := by nlinarith
      nlinarith
    have h3 : (162 * C * T ^ 2) * (Nat.totient q : ℝ) * L ^ 2 <
        T ^ 4 * (Nat.totient q : ℝ) * L ^ 2 := by
      have hpos : 0 < (Nat.totient q : ℝ) * L ^ 2 := by positivity
      have := mul_lt_mul_of_pos_right h2 hpos
      linarith
    linarith
  have herr_lt_main :
      C * Real.sqrt (X : ℝ) * Real.log ((q : ℝ) * (X : ℝ) + 2) <
        discreteLi X / (Nat.totient q : ℝ) := by
    have hli := discreteLi_lower_bound hX_ge2
    have hden_pos : 0 < 2 * (Nat.totient q : ℝ) * Real.log (X : ℝ) := by positivity
    have hsqrt_pos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hX_posR
    have hmul := mul_lt_mul_of_pos_left herr_lt_sqrt hsqrt_pos
    rw [Real.mul_self_sqrt hX_posR.le] at hmul
    have hdiv := (div_lt_div_iff_of_pos_right hden_pos).mpr hmul
    have hlhs_simp :
        Real.sqrt (X : ℝ) *
          (2 * C * (Nat.totient q : ℝ) * Real.log (X : ℝ) * Real.log ((q : ℝ) * (X : ℝ) + 2)) /
          (2 * (Nat.totient q : ℝ) * Real.log (X : ℝ)) =
        C * Real.sqrt (X : ℝ) * Real.log ((q : ℝ) * (X : ℝ) + 2) := by
      field_simp [hphi_posR.ne', hlogX_pos.ne']
    have hrhs_le : (X : ℝ) / (2 * (Nat.totient q : ℝ) * Real.log (X : ℝ)) ≤
        discreteLi X / (Nat.totient q : ℝ) := by
      have heq : (X : ℝ) / (2 * (Nat.totient q : ℝ) * Real.log (X : ℝ)) =
          ((X : ℝ) / (2 * Real.log (X : ℝ))) / (Nat.totient q : ℝ) := by ring
      rw [heq]
      exact div_le_div_of_nonneg_right hli hphi_posR.le
    linarith
  have hpi_bound := hERH.primeAP_bound X q a hX_ge2 hq hcop
  have hpi_posR : (0 : ℝ) < (piAP X q a : ℝ) := by
    have := (abs_le.mp hpi_bound).1
    linarith
  have hpi_pos : 0 < piAP X q a := by exact_mod_cast hpi_posR
  unfold piAP at hpi_pos
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpi_pos
  have hp' := Finset.mem_filter.mp hp
  have hp_le_X : p ≤ X := (Finset.mem_Icc.mp hp'.1).2
  refine ⟨p, hp'.2.1, hp'.2.2, ?_⟩
  have hpR : (p : ℝ) ≤ (X : ℝ) := by exact_mod_cast hp_le_X
  have h2Xt : 2 * X_target = 2 * B₀ * (Nat.totient q : ℝ) ^ 2 * L ^ 4 := by
    dsimp only [X_target]; ring
  linarith

/-! ## Step 3: Effective Short-Interval Primes in AP & Dirichlet Infinitude -/

/-- **Headline Theorem 8.2 (Effective ERH Short-Interval Primes in Arithmetic Progressions)**:
Conditional **ONLY** on `ATGERH_Dirichlet`, for every modulus `q ≥ 1`, coprime residue `a`,
and every relative gap `δ > 0`, there is an explicit `X₀` such that for all `X ≥ X₀`,
there is a prime `p` with `X < p ≤ ⌈(1 + δ) · X⌉₊` and `p ≡ a (mod q)`. -/
theorem prime_in_ap_short_interval_erh (hERH : ATGERH_Dirichlet)
    {q a : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime a q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∃ p : ℕ, p.Prime ∧ p % q = a % q ∧ X < p ∧ p ≤ ⌈(1 + δ) * (X : ℝ)⌉₊ := by
  set C : ℝ := hERH.C
  have hC_pos : 0 < C := hERH.C_pos
  have hphi_pos : 1 ≤ Nat.totient q := Nat.totient_pos.mpr hq
  have hphi_posR : (0 : ℝ) < (Nat.totient q : ℝ) := Nat.cast_pos.mpr hphi_pos
  set M_q : ℝ := (q : ℝ) + 2
  have hMq_ge3 : 3 ≤ M_q := by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    dsimp only [M_q]; linarith
  set A_c : ℝ := 128 * C * (Nat.totient q : ℝ) * (2 + δ) / δ
  have hAc_pos : 0 < A_c := by positivity
  set S_min : ℝ := (A_c * Real.sqrt (Real.sqrt M_q) + 1) ^ 4
  set X₀ : ℕ := max 2 (max (⌈2 / δ⌉₊ + 1) (⌈S_min⌉₊ + 1))
  refine ⟨X₀, fun X hX => ?_⟩
  have hX_ge2 : 2 ≤ X := le_trans (le_max_left _ _) hX
  have hX_gt_2d : 2 / δ < (X : ℝ) := by
    have h1 : 2 / δ ≤ (⌈2 / δ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈2 / δ⌉₊ + 1 : ℕ) : ℝ) ≤ (X : ℝ) :=
      Nat.cast_le.mpr (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX)
    push_cast at h2; linarith
  have hX_gt_S : S_min < (X : ℝ) := by
    have h1 : S_min ≤ (⌈S_min⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈S_min⌉₊ + 1 : ℕ) : ℝ) ≤ (X : ℝ) :=
      Nat.cast_le.mpr (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX)
    push_cast at h2; linarith
  have hX_posR : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  set Y : ℕ := ⌈(1 + δ) * (X : ℝ)⌉₊
  have hY_ge : (1 + δ) * (X : ℝ) ≤ (Y : ℝ) := Nat.le_ceil _
  have hδX_gt2 : 2 < δ * (X : ℝ) := by
    have := (div_lt_iff₀ hδ).mp hX_gt_2d
    linarith
  have hX_lt_Y : X < Y := by
    have : (X : ℝ) < (Y : ℝ) := by linarith
    exact_mod_cast this
  have hY_ge2 : 2 ≤ Y := by omega
  have hY_posR : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
  have hY_le : (Y : ℝ) ≤ (2 + δ) * (X : ℝ) := by
    have h1 : (Y : ℝ) < (1 + δ) * (X : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
    linarith
  -- Compare main term (Y - X) / (φ(q) * log Y) against 2 * C * √Y * log(q * Y + 2)
  have hqY2_le : (q : ℝ) * (Y : ℝ) + 2 ≤ M_q * (Y : ℝ) := by
    dsimp only [M_q]
    have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : 1 ≤ Y)
    nlinarith
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
  have hlogY_le : Real.log (Y : ℝ) ≤ Real.log (M_q * (Y : ℝ)) :=
    Real.log_le_log hY_posR (by nlinarith)
  have hlogqY_le : Real.log ((q : ℝ) * (Y : ℝ) + 2) ≤ Real.log (M_q * (Y : ℝ)) :=
    Real.log_le_log (by positivity) hqY2_le
  have hlog_sq : Real.log (Y : ℝ) * Real.log ((q : ℝ) * (Y : ℝ) + 2) ≤
      64 * Real.sqrt (Real.sqrt M_q) * Real.sqrt (Real.sqrt (Y : ℝ)) := by
    have hprod_le : Real.log (Y : ℝ) * Real.log ((q : ℝ) * (Y : ℝ) + 2) ≤
        (Real.log (M_q * (Y : ℝ))) ^ 2 := by
      have hnn : 0 ≤ Real.log ((q : ℝ) * (Y : ℝ) + 2) :=
        Real.log_nonneg (by have : (0 : ℝ) ≤ (q : ℝ) * (Y : ℝ) := (by positivity); linarith)
      have := mul_le_mul hlogY_le hlogqY_le hnn (le_trans hlogY_pos.le hlogY_le)
      linarith
    have hsq64 := log_sq_le_64_sqrt_sqrt (s := M_q * (Y : ℝ)) (by positivity) (by nlinarith)
    rw [Real.sqrt_mul (by linarith), Real.sqrt_mul (Real.sqrt_nonneg _)] at hsq64
    linarith
  -- Show A_c * √(√M_q) < √(√Y)
  have hsqrt4_Y : A_c * Real.sqrt (Real.sqrt M_q) < Real.sqrt (Real.sqrt (Y : ℝ)) := by
    have hS_lt_Y : S_min < (Y : ℝ) := lt_trans hX_gt_S (Nat.cast_lt.mpr hX_lt_Y)
    have hbase_nn : 0 ≤ A_c * Real.sqrt (Real.sqrt M_q) + 1 := by positivity
    have h1 : (A_c * Real.sqrt (Real.sqrt M_q) + 1) ^ 2 < Real.sqrt (Y : ℝ) := by
      have hsq : ((A_c * Real.sqrt (Real.sqrt M_q) + 1) ^ 2) ^ 2 = S_min := by
        dsimp only [S_min]; ring
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (A_c * Real.sqrt (Real.sqrt M_q) + 1) ^ 2), hsq]
      exact Real.sqrt_lt_sqrt (by positivity) hS_lt_Y
    have h2 : A_c * Real.sqrt (Real.sqrt M_q) + 1 < Real.sqrt (Real.sqrt (Y : ℝ)) := by
      rw [← Real.sqrt_sq hbase_nn]
      exact Real.sqrt_lt_sqrt (by positivity) h1
    linarith
  have hErr_lt_Main :
      2 * C * Real.sqrt (Y : ℝ) * Real.log ((q : ℝ) * (Y : ℝ) + 2) <
        ((Y - X : ℕ) : ℝ) / ((Nat.totient q : ℝ) * Real.log (Y : ℝ)) := by
    have hYX_ge : δ * (X : ℝ) ≤ ((Y - X : ℕ) : ℝ) := by
      rw [Nat.cast_sub hX_lt_Y.le]; linarith
    have hY_over_ratio : (δ / (2 + δ)) * (Y : ℝ) ≤ ((Y - X : ℕ) : ℝ) := by
      have h1 : (X : ℝ) ≥ (Y : ℝ) / (2 + δ) := by
        rw [ge_iff_le, div_le_iff₀ (by linarith)]; linarith
      have h2 : δ * ((Y : ℝ) / (2 + δ)) ≤ δ * (X : ℝ) :=
        mul_le_mul_of_nonneg_left h1 hδ.le
      have h3 : δ * ((Y : ℝ) / (2 + δ)) = (δ / (2 + δ)) * (Y : ℝ) := by ring
      linarith
    have hsqrtY_eq : Real.sqrt (Y : ℝ) = Real.sqrt (Real.sqrt (Y : ℝ)) * Real.sqrt (Real.sqrt (Y : ℝ)) :=
      (Real.mul_self_sqrt (Real.sqrt_nonneg _)).symm
    have hssY_pos : 0 < Real.sqrt (Real.sqrt (Y : ℝ)) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hY_posR)
    have hstep1 : 2 * C * (Nat.totient q : ℝ) * Real.log (Y : ℝ) * Real.log ((q : ℝ) * (Y : ℝ) + 2) <
        (δ / (2 + δ)) * Real.sqrt (Y : ℝ) := by
      have hcoef : 2 * C * (Nat.totient q : ℝ) * 64 = (δ / (2 + δ)) * A_c := by
        dsimp only [A_c]
        field_simp [hδ.ne', (by linarith : (2 : ℝ) + δ ≠ 0)]
        ring
      calc
        2 * C * (Nat.totient q : ℝ) * Real.log (Y : ℝ) * Real.log ((q : ℝ) * (Y : ℝ) + 2)
            = (2 * C * (Nat.totient q : ℝ)) *
                (Real.log (Y : ℝ) * Real.log ((q : ℝ) * (Y : ℝ) + 2)) := by ring
        _ ≤ (2 * C * (Nat.totient q : ℝ)) *
              (64 * Real.sqrt (Real.sqrt M_q) * Real.sqrt (Real.sqrt (Y : ℝ))) :=
              mul_le_mul_of_nonneg_left hlog_sq (by positivity)
        _ = (δ / (2 + δ)) * ((A_c * Real.sqrt (Real.sqrt M_q)) * Real.sqrt (Real.sqrt (Y : ℝ))) := by
              linear_combination hcoef * (Real.sqrt (Real.sqrt M_q) * Real.sqrt (Real.sqrt (Y : ℝ)))
        _ < (δ / (2 + δ)) * (Real.sqrt (Real.sqrt (Y : ℝ)) * Real.sqrt (Real.sqrt (Y : ℝ))) := by
              refine mul_lt_mul_of_pos_left ?_ (by positivity)
              exact mul_lt_mul_of_pos_right hsqrt4_Y hssY_pos
        _ = (δ / (2 + δ)) * Real.sqrt (Y : ℝ) := by rw [← hsqrtY_eq]
    have hsqrtY_pos : 0 < Real.sqrt (Y : ℝ) := Real.sqrt_pos.mpr hY_posR
    have hmul := mul_lt_mul_of_pos_left hstep1 hsqrtY_pos
    have hrhs_mul : Real.sqrt (Y : ℝ) * ((δ / (2 + δ)) * Real.sqrt (Y : ℝ)) =
        (δ / (2 + δ)) * (Y : ℝ) := by
      calc
        Real.sqrt (Y : ℝ) * ((δ / (2 + δ)) * Real.sqrt (Y : ℝ))
            = (δ / (2 + δ)) * (Real.sqrt (Y : ℝ) * Real.sqrt (Y : ℝ)) := by ring
        _ = (δ / (2 + δ)) * (Y : ℝ) := by rw [Real.mul_self_sqrt hY_posR.le]
    rw [hrhs_mul] at hmul
    have hden_pos : 0 < (Nat.totient q : ℝ) * Real.log (Y : ℝ) := mul_pos hphi_posR hlogY_pos
    rw [lt_div_iff₀ hden_pos]
    have hlhs_eq :
        2 * C * Real.sqrt (Y : ℝ) * Real.log ((q : ℝ) * (Y : ℝ) + 2) *
          ((Nat.totient q : ℝ) * Real.log (Y : ℝ)) =
        Real.sqrt (Y : ℝ) *
          (2 * C * (Nat.totient q : ℝ) * Real.log (Y : ℝ) * Real.log ((q : ℝ) * (Y : ℝ) + 2)) := by
      ring
    linarith
  -- Apply ATGERH_Dirichlet at X and at Y
  have hEY := hERH.primeAP_bound Y q a hY_ge2 hq hcop
  have hEX := hERH.primeAP_bound X q a hX_ge2 hq hcop
  have herr_X_le_Y :
      C * Real.sqrt (X : ℝ) * Real.log ((q : ℝ) * (X : ℝ) + 2) ≤
        C * Real.sqrt (Y : ℝ) * Real.log ((q : ℝ) * (Y : ℝ) + 2) := by
    have h1 : Real.sqrt (X : ℝ) ≤ Real.sqrt (Y : ℝ) := Real.sqrt_le_sqrt (Nat.cast_le.mpr hX_lt_Y.le)
    have h2 : Real.log ((q : ℝ) * (X : ℝ) + 2) ≤ Real.log ((q : ℝ) * (Y : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by
        have : (X : ℝ) ≤ (Y : ℝ) := Nat.cast_le.mpr hX_lt_Y.le
        nlinarith)
    have h3 : 0 ≤ Real.log ((q : ℝ) * (X : ℝ) + 2) :=
      Real.log_nonneg (by have : (0 : ℝ) ≤ (q : ℝ) * (X : ℝ) := (by positivity); linarith)
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hC_pos.le) h2 h3 (by positivity)
  have hdiff_li := discreteLi_diff_lower_bound hX_ge2 hX_lt_Y
  have hdiff_li_phi :
      ((Y - X : ℕ) : ℝ) / ((Nat.totient q : ℝ) * Real.log (Y : ℝ)) ≤
        (discreteLi Y - discreteLi X) / (Nat.totient q : ℝ) := by
    have heq : ((Y - X : ℕ) : ℝ) / ((Nat.totient q : ℝ) * Real.log (Y : ℝ)) =
        (((Y - X : ℕ) : ℝ) / Real.log (Y : ℝ)) / (Nat.totient q : ℝ) := by ring
    rw [heq]
    exact div_le_div_of_nonneg_right hdiff_li hphi_posR.le
  have hpi_diff_posR : (0 : ℝ) < (piAP Y q a : ℝ) - (piAP X q a : ℝ) := by
    have hY_lo := (abs_le.mp hEY).1
    have hX_hi := (abs_le.mp hEX).2
    have hsub_div : discreteLi Y / (Nat.totient q : ℝ) - discreteLi X / (Nat.totient q : ℝ) =
        (discreteLi Y - discreteLi X) / (Nat.totient q : ℝ) := by ring
    linarith
  have hpi_lt : piAP X q a < piAP Y q a := by
    have : (piAP X q a : ℝ) < (piAP Y q a : ℝ) := by linarith
    exact_mod_cast this
  -- Extract a prime p ∈ (Finset.Icc 2 Y \ Finset.Icc 2 X) with p.Prime ∧ p % q = a % q
  let SY := (Finset.Icc 2 Y).filter (fun p => p.Prime ∧ p % q = a % q)
  let SX := (Finset.Icc 2 X).filter (fun p => p.Prime ∧ p % q = a % q)
  have hsub : SX ⊆ SY := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hp_icc := Finset.mem_Icc.mp hp'.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_icc.1, le_trans hp_icc.2 hX_lt_Y.le⟩, hp'.2⟩
  have hsdiff_pos : 0 < (SY \ SX).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    exact Nat.sub_pos_of_lt hpi_lt
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hsdiff_pos
  have hp_in := Finset.mem_sdiff.mp hp
  have hpY := Finset.mem_filter.mp hp_in.1
  have hp_le_Y : p ≤ Y := (Finset.mem_Icc.mp hpY.1).2
  have hp_gt_X : X < p := by
    by_contra hle
    apply hp_in.2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hpY.1).1, Nat.le_of_not_lt hle⟩, hpY.2⟩
  exact ⟨p, hpY.2.1, hpY.2.2, hp_gt_X, hp_le_Y⟩

/-- **Corollary 8.3 (Effective Dirichlet Infinitude of Primes in Arithmetic Progressions)**:
Conditional **ONLY** on `ATGERH_Dirichlet`, `{p : ℕ | p.Prime ∧ p % q = a % q}.Infinite`. -/
theorem primes_in_ap_infinite_erh (hERH : ATGERH_Dirichlet)
    {q a : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime a q) :
    {p : ℕ | p.Prime ∧ p % q = a % q}.Infinite := by
  obtain ⟨X₀, hX₀⟩ := prime_in_ap_short_interval_erh hERH hq hcop (δ := 1) one_pos
  rw [Set.infinite_iff_exists_gt]
  intro M
  obtain ⟨p, hp_prime, hp_mod, hp_gt, _⟩ := hX₀ (max X₀ M) (le_max_left _ _)
  exact ⟨p, ⟨hp_prime, hp_mod⟩, lt_of_le_of_lt (le_max_right _ _) hp_gt⟩

end ATGBreakthroughs.Path8
