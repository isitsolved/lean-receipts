import Mathlib
import ATGBreakthroughs.ATGInputs

/-!
# Path 7: Factorial–Power & Factorial–Polynomial Collisions + Effective Fermat–Catalan

100% zero-caveat effective finiteness breakthroughs deduced directly from `ATGTheoremA`
and `ATGTheoremB_Proj` (zero new ATG interfaces):

1. **Super-Exponential vs. Primorial Gap (`radical_factorial_le_four_pow`,
   `factorial_ge_half_pow`, `log_factorial_beats_linear`)**:
   Combines Mathlib's `primorial_le_four_pow` (`radical (n!) = n# ≤ 4^n`) with the
   elementary half-product lower bound `(n / 2)^(n / 2) ≤ n!` to prove that `log(n!)`
   beats every linear function `A · n + B` effectively.
2. **Erdős / Overholt Powerful Factorial Shifts & Generalized Brocard–Ramanujan (`ATGTheoremA`)**:
   - `factorial_shift_powerful_finite`: for every `A ≠ 0`, `{n | IsPowerful (n! + A).natAbs}.Finite`.
   - `brocard_ramanujan_generalized_finite`: for every `A ≠ 0`,
     `{(n, y, m) | 2 ≤ m ∧ 2 ≤ |y| ∧ n! + A = y^m}.Finite`.
   - `brocard_ramanujan_finite`: `{(n, y) | n! + 1 = y^2}.Finite`.
3. **Rational Luca (2002) / Erdős–Obláth Factorial–Polynomial Collisions (`ATGTheoremB_Proj`)**:
   - `poly_eq_factorial_rational_finite`: for every `ℚ`-squarefree `f ∈ ℤ[X]` of degree
     `d ≥ 2` and every `B ∈ ℚ \ {0}`, `{(n, x) : ℕ × ℚ | f(x) = B · n!}.Finite`.
   - `erdos_selfridge_factorial_finite`: `{(n, x) : ℕ × ℚ | ∏_{j=0}^{k-1} (x + j) = n!}.Finite`.
4. **Effective Fermat–Catalan Conjecture (`ATGTheoremA`)**:
   - `hurwitz_41_42_gap`: sharp Hurwitz upper bound `1/p + 1/q + 1/r ≤ 41/42` whenever
     `p, q, r ≥ 2` and `1/p + 1/q + 1/r < 1`.
   - `fermat_catalan_effective_bound` & `fermat_catalan_finite`: `Set.Finite` over all
     six variables `(A, B, C, p, q, r) ∈ ℕ⁶` with `A^p + B^q = C^r`, `Coprime A B`,
     `A, B, C, p, q, r ≥ 2`, and `1/p + 1/q + 1/r < 1`.
-/

open scoped BigOperators
open Polynomial

namespace ATGBreakthroughs.Path7

/-! ## Step 1: Primorial Radical Bound & Superlinear Factorial Growth -/

/-- `radical (n!) ≤ 4^n` via `primorial_le_four_pow`. -/
lemma radical_factorial_le_four_pow (n : ℕ) : radical n.factorial ≤ 4 ^ n := by
  have hsub : n.factorial.primeFactors ⊆ (Finset.range (n + 1)).filter Nat.Prime := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hle : p ≤ n := (hprime.dvd_factorial).mp hdvd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime⟩
  have hrad_le_prim : radical n.factorial ≤ primorial n := by
    unfold radical primorial
    have hdvd := Finset.prod_dvd_prod_of_subset _ _ id hsub
    exact Nat.le_of_dvd (primorial_pos n) (by simpa [id] using hdvd)
  exact le_trans hrad_le_prim (primorial_le_four_pow n)

lemma prod_Icc_one_eq_factorial (n : ℕ) : (Finset.Icc 1 n).prod id = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hsplit, Finset.prod_insert hnot, ih, Nat.factorial_succ]
    rfl

/-- Elementary half-product lower bound `(n / 2)^(n / 2) ≤ n!`. -/
lemma factorial_ge_half_pow (n : ℕ) : (n / 2) ^ (n / 2) ≤ n.factorial := by
  by_cases hn : n < 2
  · have h0 : n / 2 = 0 := by omega
    rw [h0, pow_zero]
    exact Nat.factorial_pos n
  · have hsub : Finset.Icc (n / 2 + 1) n ⊆ Finset.Icc 1 n := by
      intro k hk
      have hk' := Finset.mem_Icc.mp hk
      exact Finset.mem_Icc.mpr ⟨by omega, hk'.2⟩
    have hcard : n / 2 ≤ (Finset.Icc (n / 2 + 1) n).card := by
      rw [Nat.card_Icc]
      omega
    have hhalf_ge1 : 1 ≤ n / 2 := by omega
    calc
      (n / 2) ^ (n / 2) ≤ (n / 2) ^ (Finset.Icc (n / 2 + 1) n).card :=
        Nat.pow_le_pow_right hhalf_ge1 hcard
      _ = (Finset.Icc (n / 2 + 1) n).prod (fun _ => n / 2) := (Finset.prod_const _).symm
      _ ≤ (Finset.Icc (n / 2 + 1) n).prod id := by
            refine Finset.prod_le_prod fun k hk => ?_
            have hk' := Finset.mem_Icc.mp hk
            dsimp only [id]
            omega
      _ ≤ (Finset.Icc 1 n).prod id := by
            have hdvd : (Finset.Icc (n / 2 + 1) n).prod id ∣ (Finset.Icc 1 n).prod id :=
              Finset.prod_dvd_prod_of_subset _ _ _ hsub
            exact Nat.le_of_dvd (by rw [prod_Icc_one_eq_factorial]; exact Nat.factorial_pos n) hdvd
      _ = n.factorial := prod_Icc_one_eq_factorial n

/-- **Effective Superlinear-vs-Linear Dominance**:
For any `A B : ℝ`, there is an explicit `N₀ : ℕ` such that for all `n > N₀`,
`A · n + B < log(n!)`. -/
lemma log_factorial_beats_linear (A B : ℝ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ < n → A * (n : ℝ) + B < Real.log (n.factorial : ℝ) := by
  let M : ℕ := max 4 (⌈Real.exp (3 * max 0 A + 3)⌉₊ + 1)
  let N₀ : ℕ := max (2 * M) (⌈max 0 B⌉₊ + 1)
  refine ⟨N₀, fun n hn => ?_⟩
  have hn_2M : 2 * M < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hn_B : ⌈max 0 B⌉₊ + 1 < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hM_ge4 : 4 ≤ M := le_max_left 4 _
  have hhalf_ge_M : M ≤ n / 2 := by omega
  have hhalf_pos : 0 < n / 2 := by omega
  have hhalf_posR : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr hhalf_pos
  have hM_gt_exp : Real.exp (3 * max 0 A + 3) < (M : ℝ) := by
    have h1 : Real.exp (3 * max 0 A + 3) ≤ (⌈Real.exp (3 * max 0 A + 3)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈Real.exp (3 * max 0 A + 3)⌉₊ + 1 : ℕ) : ℝ) ≤ (M : ℝ) :=
      Nat.cast_le.mpr (le_max_right 4 _)
    push_cast at h2
    linarith
  have hlog_half : 3 * max 0 A + 3 ≤ Real.log ((n / 2 : ℕ) : ℝ) := by
    have hle : Real.exp (3 * max 0 A + 3) ≤ ((n / 2 : ℕ) : ℝ) :=
      le_trans hM_gt_exp.le (by exact_mod_cast hhalf_ge_M)
    have hlog := Real.log_le_log (Real.exp_pos _) hle
    rwa [Real.log_exp] at hlog
  have hlog_fac : ((n / 2 : ℕ) : ℝ) * Real.log ((n / 2 : ℕ) : ℝ) ≤ Real.log (n.factorial : ℝ) := by
    have hR : (((n / 2 : ℕ) : ℝ) ^ (n / 2)) ≤ (n.factorial : ℝ) := by
      exact_mod_cast factorial_ge_half_pow n
    have h := Real.log_le_log (pow_pos hhalf_posR (n / 2)) hR
    rwa [Real.log_pow] at h
  have hthird : (n : ℝ) / 3 ≤ ((n / 2 : ℕ) : ℝ) := by
    have hnat : n ≤ 3 * (n / 2) := by omega
    have hR : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hB_lt_n : B < (n : ℝ) := by
    have h1 : max 0 B ≤ (⌈max 0 B⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈max 0 B⌉₊ + 1 : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hn_B
    push_cast at h2
    linarith [le_max_right 0 B]
  have hmul : ((n : ℝ) / 3) * (3 * max 0 A + 3) ≤ ((n / 2 : ℕ) : ℝ) * Real.log ((n / 2 : ℕ) : ℝ) := by
    have hpos3 : 0 ≤ 3 * max 0 A + 3 := by linarith [le_max_left 0 A]
    exact mul_le_mul hthird hlog_half hpos3 hhalf_posR.le
  have hAn : A * (n : ℝ) ≤ max 0 A * (n : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_right 0 A) (Nat.cast_nonneg n)
  linarith

/-! ## Step 2: Erdős / Overholt Powerful Factorial Shifts & Generalized Brocard–Ramanujan -/

/-- Auxiliary: `n ≤ n!` for all `n : ℕ`. -/
lemma self_le_factorial (n : ℕ) : n ≤ n.factorial := by
  cases n with
  | zero => simp
  | succ m => exact Nat.self_le_factorial (m + 1)

/-- **Headline Theorem 7.1 (Effective Finiteness of Powerful Factorial Shifts `n! + A`)**:
Conditional **ONLY** on `ATGTheoremA`, for every nonzero integer `A ≠ 0`, there is an
explicit effective `N_eff` such that `(n! + A).natAbs` is NOT powerful for any `n > N_eff`,
hence `{n : ℕ | IsPowerful ((n.factorial : ℤ) + A).natAbs}.Finite`. -/
theorem factorial_shift_powerful_effective_bound (hA : ATGTheoremA) {A : ℤ} (hA0 : A ≠ 0) :
    ∃ N_eff : ℕ, ∀ n : ℕ, N_eff < n → ¬ IsPowerful ((n.factorial : ℤ) + A).natAbs := by
  set k : ℕ := A.natAbs
  have hk_pos : 1 ≤ k := Int.natAbs_pos.mpr hA0
  have hK_pos : 0 < hA.K (1 / 4) := hA.K_pos (1 / 4) (by norm_num)
  have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  set Slope : ℝ := (10 / 3 : ℝ) * Real.log 4
  set Const : ℝ := (8 / 3 : ℝ) * (Real.log (max 1 (hA.K (1 / 4))) + (9 / 4 : ℝ) * Real.log (k : ℝ))
  obtain ⟨N₀, hN₀⟩ := log_factorial_beats_linear Slope Const
  refine ⟨max N₀ k, fun n hn hpow => ?_⟩
  have hn_gt_N0 : N₀ < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hn_gt_k : k < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hk_lt_fac : k < n.factorial := lt_of_lt_of_le hn_gt_k (self_le_factorial n)
  set z : ℕ := ((n.factorial : ℤ) + A).natAbs
  have hz_pos : 0 < z := hpow.1
  have hlogK_le : Real.log (hA.K (1 / 4)) ≤ Real.log (max 1 (hA.K (1 / 4))) :=
    Real.log_le_log hK_pos (le_max_right 1 _)
  have hlog_fac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hz_posR : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr hz_pos
  have hrad_fac : radical n.factorial ≤ 4 ^ n := radical_factorial_le_four_pow n
  have hrad_z_sq : (radical z) ^ 2 ≤ z := radical_sq_le_of_powerful hpow
  have hrad_z_pos : (0 : ℝ) < (radical z : ℝ) := Nat.cast_pos.mpr (radical_pos _)
  have hlog_rad_z : Real.log (radical z : ℝ) ≤ (1 / 2 : ℝ) * Real.log (z : ℝ) := by
    have hR : ((radical z : ℝ) ^ 2) ≤ (z : ℝ) := by exact_mod_cast hrad_z_sq
    have h := Real.log_le_log (pow_pos hrad_z_pos 2) hR
    rw [Real.log_pow] at h
    norm_num at h
    linarith
  have hlog_rad_fac : Real.log (radical n.factorial : ℝ) ≤ (n : ℝ) * Real.log 4 := by
    have hR : (radical n.factorial : ℝ) ≤ (4 : ℝ) ^ n := by exact_mod_cast hrad_fac
    have h := Real.log_le_log (Nat.cast_pos.mpr (radical_pos _)) hR
    rwa [Real.log_pow] at h
  -- Both sign cases A > 0 (n! + k = z) and A < 0 (z + k = n!) yield log(n!) ≤ Slope * n + Const
  have hlog_fac_upper : Real.log (n.factorial : ℝ) ≤ Slope * (n : ℝ) + Const := by
    by_cases hpos : 0 < A
    · have hsum_nat : n.factorial + k = z := by
        have hAeq : (k : ℤ) = A := Int.natAbs_of_nonneg hpos.le
        have hzeq : (z : ℤ) = (n.factorial : ℤ) + A :=
          Int.natAbs_of_nonneg (by omega)
        omega
      let g := Nat.gcd n.factorial k
      have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero (fun h0 => by
        have := (Nat.gcd_eq_zero_iff.mp h0).2; omega)
      have hg_le_k : g ≤ k := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
      have hg_fac : g ∣ n.factorial := Nat.gcd_dvd_left _ _
      have hg_k : g ∣ k := Nat.gcd_dvd_right _ _
      have hg_z : g ∣ z := hsum_nat ▸ Nat.dvd_add hg_fac hg_k
      let a' := n.factorial / g
      let b' := k / g
      let c' := z / g
      have ha'_pos : 0 < a' := Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos n) hg_fac) hg_pos
      have hb'_pos : 0 < b' := Nat.div_pos (Nat.le_of_dvd (by omega) hg_k) hg_pos
      have hsum' : a' + b' = c' := by
        dsimp only [a', b', c']; rw [← Nat.add_div_of_dvd_right hg_fac, hsum_nat]
      have hcop' : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd hg_pos
      have habc := hA.bound (1 / 4) (by norm_num) a' b' c' ha'_pos hb'_pos hsum' hcop'
      have hrad_abc : radical (a' * b' * c') ≤ radical n.factorial * k * radical z := by
        have h1 : radical a' ≤ radical n.factorial := by
          unfold radical
          exact Nat.le_of_dvd (radical_pos _) (Finset.prod_dvd_prod_of_subset _ _ _
            (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hg_fac) (Nat.factorial_pos n).ne'))
        have h2 : radical b' ≤ k := le_trans (radical_le_self hb'_pos) (Nat.div_le_self k g)
        have h3 : radical c' ≤ radical z := by
          unfold radical
          exact Nat.le_of_dvd (radical_pos _) (Finset.prod_dvd_prod_of_subset _ _ _
            (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hg_z) hz_pos.ne'))
        calc
          radical (a' * b' * c') ≤ radical (a' * b') * radical c' := radical_mul_le _ _
          _ ≤ (radical a' * radical b') * radical c' := Nat.mul_le_mul_right _ (radical_mul_le _ _)
          _ ≤ radical n.factorial * k * radical z :=
                Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      have hc'_posR : (0 : ℝ) < (c' : ℝ) := Nat.cast_pos.mpr (by omega)
      have hg_posR : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos
      have hrad_abc_pos : (0 : ℝ) < (radical (a' * b' * c') : ℝ) := Nat.cast_pos.mpr (radical_pos _)
      have hz_eq : (z : ℝ) = (g : ℝ) * (c' : ℝ) := by
        have : g * c' = z := Nat.mul_div_cancel' hg_z
        exact_mod_cast this.symm
      have hlogc' := Real.log_le_log hc'_posR habc
      rw [Real.log_mul hK_pos.ne' (Real.rpow_pos_of_pos hrad_abc_pos _).ne',
        Real.log_rpow hrad_abc_pos] at hlogc'
      have hlog_rad_abc : Real.log (radical (a' * b' * c') : ℝ) ≤
          Real.log (radical n.factorial : ℝ) + Real.log (k : ℝ) + Real.log (radical z : ℝ) := by
        have hR : (radical (a' * b' * c') : ℝ) ≤
            (radical n.factorial : ℝ) * (k : ℝ) * (radical z : ℝ) := by exact_mod_cast hrad_abc
        have hrf_pos : (0 : ℝ) < (radical n.factorial : ℝ) := Nat.cast_pos.mpr (radical_pos _)
        have h := Real.log_le_log hrad_abc_pos hR
        rw [Real.log_mul (mul_pos hrf_pos hk_posR).ne' hrad_z_pos.ne',
          Real.log_mul hrf_pos.ne' hk_posR.ne'] at h
        exact h
      have hlog_z : Real.log (z : ℝ) = Real.log (g : ℝ) + Real.log (c' : ℝ) := by
        rw [hz_eq, Real.log_mul hg_posR.ne' hc'_posR.ne']
      have hlog_g : Real.log (g : ℝ) ≤ Real.log (k : ℝ) :=
        Real.log_le_log hg_posR (by exact_mod_cast hg_le_k)
      have hfac_le_z : Real.log (n.factorial : ℝ) ≤ Real.log (z : ℝ) :=
        Real.log_le_log hlog_fac_pos (by exact_mod_cast (by omega : n.factorial ≤ z))
      dsimp only [Slope, Const]
      linarith
    · have hneg : A < 0 := lt_of_le_of_ne (not_lt.mp hpos) hA0
      have hsum_nat : z + k = n.factorial := by
        have hAeq : -(k : ℤ) = A := by omega
        have hzeq : (z : ℤ) = (n.factorial : ℤ) + A :=
          Int.natAbs_of_nonneg (by omega)
        omega
      let g := Nat.gcd z k
      have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero (fun h0 => by
        have := (Nat.gcd_eq_zero_iff.mp h0).2; omega)
      have hg_le_k : g ≤ k := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
      have hg_z : g ∣ z := Nat.gcd_dvd_left _ _
      have hg_k : g ∣ k := Nat.gcd_dvd_right _ _
      have hg_fac : g ∣ n.factorial := hsum_nat ▸ Nat.dvd_add hg_z hg_k
      let a' := z / g
      let b' := k / g
      let c' := n.factorial / g
      have ha'_pos : 0 < a' := Nat.div_pos (Nat.le_of_dvd hz_pos hg_z) hg_pos
      have hb'_pos : 0 < b' := Nat.div_pos (Nat.le_of_dvd (by omega) hg_k) hg_pos
      have hsum' : a' + b' = c' := by
        dsimp only [a', b', c']; rw [← Nat.add_div_of_dvd_right hg_z, hsum_nat]
      have hcop' : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd hg_pos
      have habc := hA.bound (1 / 4) (by norm_num) a' b' c' ha'_pos hb'_pos hsum' hcop'
      have hrad_abc : radical (a' * b' * c') ≤ radical z * k * radical n.factorial := by
        have h1 : radical a' ≤ radical z := by
          unfold radical
          exact Nat.le_of_dvd (radical_pos _) (Finset.prod_dvd_prod_of_subset _ _ _
            (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hg_z) hz_pos.ne'))
        have h2 : radical b' ≤ k := le_trans (radical_le_self hb'_pos) (Nat.div_le_self k g)
        have h3 : radical c' ≤ radical n.factorial := by
          unfold radical
          exact Nat.le_of_dvd (radical_pos _) (Finset.prod_dvd_prod_of_subset _ _ _
            (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hg_fac) (Nat.factorial_pos n).ne'))
        calc
          radical (a' * b' * c') ≤ radical (a' * b') * radical c' := radical_mul_le _ _
          _ ≤ (radical a' * radical b') * radical c' := Nat.mul_le_mul_right _ (radical_mul_le _ _)
          _ ≤ radical z * k * radical n.factorial :=
                Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      have hc'_posR : (0 : ℝ) < (c' : ℝ) := Nat.cast_pos.mpr (by omega)
      have hg_posR : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos
      have hrad_abc_pos : (0 : ℝ) < (radical (a' * b' * c') : ℝ) := Nat.cast_pos.mpr (radical_pos _)
      have hfac_eq : (n.factorial : ℝ) = (g : ℝ) * (c' : ℝ) := by
        have : g * c' = n.factorial := Nat.mul_div_cancel' hg_fac
        exact_mod_cast this.symm
      have hlogc' := Real.log_le_log hc'_posR habc
      rw [Real.log_mul hK_pos.ne' (Real.rpow_pos_of_pos hrad_abc_pos _).ne',
        Real.log_rpow hrad_abc_pos] at hlogc'
      have hlog_rad_abc : Real.log (radical (a' * b' * c') : ℝ) ≤
          Real.log (radical z : ℝ) + Real.log (k : ℝ) + Real.log (radical n.factorial : ℝ) := by
        have hR : (radical (a' * b' * c') : ℝ) ≤
            (radical z : ℝ) * (k : ℝ) * (radical n.factorial : ℝ) := by exact_mod_cast hrad_abc
        have hrf_pos : (0 : ℝ) < (radical n.factorial : ℝ) := Nat.cast_pos.mpr (radical_pos _)
        have h := Real.log_le_log hrad_abc_pos hR
        rw [Real.log_mul (mul_pos hrad_z_pos hk_posR).ne' hrf_pos.ne',
          Real.log_mul hrad_z_pos.ne' hk_posR.ne'] at h
        exact h
      have hlog_fac_eq : Real.log (n.factorial : ℝ) = Real.log (g : ℝ) + Real.log (c' : ℝ) := by
        rw [hfac_eq, Real.log_mul hg_posR.ne' hc'_posR.ne']
      have hlog_g : Real.log (g : ℝ) ≤ Real.log (k : ℝ) :=
        Real.log_le_log hg_posR (by exact_mod_cast hg_le_k)
      have hz_le_fac : Real.log (z : ℝ) ≤ Real.log (n.factorial : ℝ) :=
        Real.log_le_log hz_posR (by exact_mod_cast (by omega : z ≤ n.factorial))
      dsimp only [Slope, Const]
      linarith
  have hbeat := hN₀ n hn_gt_N0
  linarith

/-- **Corollary 7.2 (Erdős / Guy B23 Powerful Factorial Shifts `Set.Finite`)**. -/
theorem factorial_shift_powerful_finite (hA : ATGTheoremA) {A : ℤ} (hA0 : A ≠ 0) :
    {n : ℕ | IsPowerful ((n.factorial : ℤ) + A).natAbs}.Finite := by
  obtain ⟨N_eff, hN⟩ := factorial_shift_powerful_effective_bound hA hA0
  refine (Set.finite_le_nat N_eff).subset fun n hn => ?_
  by_contra hgt
  exact hN n (Nat.lt_of_not_ge hgt) hn

/-- **Corollary 7.3 (Generalized Brocard–Ramanujan `n! + A = y^m`, `m ≥ 2` Varying)**:
Conditional **ONLY** on `ATGTheoremA`, for every nonzero integer `A ≠ 0`, the set of ALL
triples `(n, y, m) ∈ ℕ × ℤ × ℕ` with `m ≥ 2`, `|y| ≥ 2`, and `n! + A = y^m` is **finite**. -/
theorem brocard_ramanujan_generalized_finite (hA : ATGTheoremA) {A : ℤ} (hA0 : A ≠ 0) :
    {t : ℕ × ℤ × ℕ |
      2 ≤ t.2.2 ∧ 2 ≤ t.2.1.natAbs ∧ (t.1.factorial : ℤ) + A = t.2.1 ^ t.2.2}.Finite := by
  obtain ⟨N_eff, hN⟩ := factorial_shift_powerful_effective_bound hA hA0
  set M : ℕ := N_eff.factorial + A.natAbs
  have hsub : {t : ℕ × ℤ × ℕ |
      2 ≤ t.2.2 ∧ 2 ≤ t.2.1.natAbs ∧ (t.1.factorial : ℤ) + A = t.2.1 ^ t.2.2} ⊆
      ↑((Finset.Icc 0 N_eff) ×ˢ ((Finset.Icc (-(M : ℤ)) (M : ℤ)) ×ˢ (Finset.Icc 2 M))) := by
    rintro ⟨n, y, m⟩ ⟨hm, hy, heq⟩
    dsimp only at hm hy heq
    have hpow : IsPowerful ((n.factorial : ℤ) + A).natAbs := by
      have habs : ((n.factorial : ℤ) + A).natAbs = y.natAbs ^ m := by
        rw [heq, Int.natAbs_pow]
      rw [habs]
      refine ⟨by positivity, fun p hp hdvd => ?_⟩
      have hpy : p ∣ y.natAbs := hp.dvd_of_dvd_pow hdvd
      exact dvd_trans (pow_dvd_pow_of_dvd hpy 2) (pow_dvd_pow y.natAbs hm)
    have hn_le : n ≤ N_eff := by
      by_contra hgt
      exact hN n (Nat.lt_of_not_ge hgt) hpow
    have hym_le : y.natAbs ^ m ≤ M := by
      have habs : y.natAbs ^ m = ((n.factorial : ℤ) + A).natAbs := by
        rw [heq, Int.natAbs_pow]
      rw [habs]
      have htri := Int.natAbs_add_le (n.factorial : ℤ) A
      have hfac_le : n.factorial ≤ N_eff.factorial := Nat.factorial_le hn_le
      have hnat_eq : (n.factorial : ℤ).natAbs = n.factorial := Int.natAbs_natCast _
      omega
    have hy_le : y.natAbs ≤ M := le_trans (Nat.le_self_pow (by omega) y.natAbs) hym_le
    have hm_le : m ≤ M := le_trans Nat.lt_two_pow_self.le
      (le_trans (Nat.pow_le_pow_left hy m) hym_le)
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc]
    exact ⟨⟨Nat.zero_le _, hn_le⟩, ⟨by omega, by omega⟩, ⟨hm, hm_le⟩⟩
  exact (Finset.finite_toSet _).subset hsub

/-- **Corollary 7.4 (Classical Brocard–Ramanujan Problem `n! + 1 = y²`)**:
Conditional **ONLY** on `ATGTheoremA`, `{t : ℕ × ℤ | (t.1.factorial : ℤ) + 1 = t.2 ^ 2}.Finite`. -/
theorem brocard_ramanujan_finite (hA : ATGTheoremA) :
    {t : ℕ × ℤ | (t.1.factorial : ℤ) + 1 = t.2 ^ 2}.Finite := by
  let emb : ℕ × ℤ → ℕ × ℤ × ℕ := fun t => (t.1, t.2, 2)
  have hinj : Function.Injective emb := by
    intro a b h
    simp only [emb, Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.1
  have hsub : emb '' {t : ℕ × ℤ | (t.1.factorial : ℤ) + 1 = t.2 ^ 2} ⊆
      {t : ℕ × ℤ × ℕ |
        2 ≤ t.2.2 ∧ 2 ≤ t.2.1.natAbs ∧ (t.1.factorial : ℤ) + 1 = t.2.1 ^ t.2.2} := by
    rintro _ ⟨⟨n, y⟩, heq, rfl⟩
    change (n.factorial : ℤ) + 1 = y ^ 2 at heq
    dsimp only [emb]
    refine ⟨le_rfl, ?_, heq⟩
    change 2 ≤ y.natAbs
    have hfacZ : (1 : ℤ) ≤ (n.factorial : ℤ) := by exact_mod_cast Nat.factorial_pos n
    have hy2 : 2 ≤ y.natAbs ^ 2 := by
      have h1 : (y ^ 2).natAbs = y.natAbs ^ 2 := Int.natAbs_pow y 2
      have hpos : (2 : ℤ) ≤ y ^ 2 := by linarith
      omega
    by_contra hlt
    have hy1 : y.natAbs ≤ 1 := by omega
    have : y.natAbs ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left hy1 2
    omega
  exact Set.Finite.of_finite_image
    ((brocard_ramanujan_generalized_finite hA (by norm_num : (1 : ℤ) ≠ 0)).subset hsub)
    hinj.injOn

/-! ## Step 3: Rational Luca (2002) / Erdős–Obláth Factorial–Polynomial Collisions -/

/-- Rational evaluation in terms of `evalHomog`:
`eval (a / b) (f.map ℚ) = (evalHomog f a b : ℚ) / (b : ℚ)^d`. -/
lemma eval_map_eq_evalHomog_div (f : Polynomial ℤ) (a : ℤ) (b : ℕ) (hb : b ≠ 0) :
    Polynomial.eval ((a : ℚ) / (b : ℚ)) (f.map (Int.castRingHom ℚ)) =
      (evalHomog f a (b : ℤ) : ℚ) / (b : ℚ) ^ f.natDegree := by
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  rw [Polynomial.eval_eq_sum_range, Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
    evalHomog]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Polynomial.coeff_map, Int.coe_castRingHom, div_pow]
  have hpow : (b : ℚ) ^ f.natDegree = (b : ℚ) ^ i * (b : ℚ) ^ (f.natDegree - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi_le]
  rw [hpow]
  field_simp [hbQ]

/-- Denominator divisibility: `b ∣ evalHomog f a b - f.leadingCoeff * a^d`. -/
lemma denom_dvd_evalHomog_sub_lc (f : Polynomial ℤ) (a : ℤ) (b : ℕ) :
    (b : ℤ) ∣ evalHomog f a (b : ℤ) - f.leadingCoeff * a ^ f.natDegree := by
  unfold evalHomog
  rw [Finset.sum_range_succ, Polynomial.leadingCoeff]
  simp only [Nat.sub_self, pow_zero, mul_one, add_sub_cancel_right]
  refine Finset.dvd_sum fun i hi => ?_
  have hi_lt : i < f.natDegree := Finset.mem_range.mp hi
  have hsub_pos : 1 ≤ f.natDegree - i := by omega
  have hb_dvd : (b : ℤ) ∣ (b : ℤ) ^ (f.natDegree - i) :=
    dvd_pow_self (b : ℤ) (by omega)
  exact dvd_mul_of_dvd_right hb_dvd _

/-- Coefficient height upper bound on `|evalHomog f a b|`. -/
lemma evalHomog_natAbs_le (f : Polynomial ℤ) (a : ℤ) (b : ℕ) :
    (evalHomog f a (b : ℤ)).natAbs ≤
      (f.natDegree + 1) * polyMaxCoeff f * (max a.natAbs b) ^ f.natDegree := by
  unfold evalHomog
  set M := max a.natAbs b
  calc
    (∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * a ^ i * (b : ℤ) ^ (f.natDegree - i)).natAbs
        ≤ ∑ i ∈ Finset.range (f.natDegree + 1),
            (f.coeff i * a ^ i * (b : ℤ) ^ (f.natDegree - i)).natAbs :=
          finset_natAbs_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range (f.natDegree + 1), polyMaxCoeff f * M ^ f.natDegree := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi_le : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast]
          have hc : (f.coeff i).natAbs ≤ polyMaxCoeff f := by
            by_cases h0 : f.coeff i = 0
            · simp [h0]
            · exact Finset.le_sup (f := fun j => (f.coeff j).natAbs)
                (Polynomial.mem_support_iff.mpr h0)
          have haM : a.natAbs ^ i ≤ M ^ i := Nat.pow_le_pow_left (le_max_left _ _) i
          have hbM : b ^ (f.natDegree - i) ≤ M ^ (f.natDegree - i) :=
            Nat.pow_le_pow_left (le_max_right _ _) _
          calc
            (f.coeff i).natAbs * a.natAbs ^ i * b ^ (f.natDegree - i)
                ≤ polyMaxCoeff f * M ^ i * M ^ (f.natDegree - i) :=
                  Nat.mul_le_mul (Nat.mul_le_mul hc haM) hbM
            _ = polyMaxCoeff f * (M ^ i * M ^ (f.natDegree - i)) := by ring
            _ = polyMaxCoeff f * M ^ f.natDegree := by rw [← pow_add, Nat.add_sub_cancel' hi_le]
    _ = (f.natDegree + 1) * polyMaxCoeff f * M ^ f.natDegree := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

/-- **Headline Theorem 7.5 (Rational Luca 2002 / Erdős–Obláth Factorial–Polynomial Collisions)**:
Conditional **ONLY** on `ATGTheoremB_Proj`, for EVERY `ℚ`-squarefree integer polynomial
`f ∈ ℤ[X]` of degree `d ≥ 2` and EVERY nonzero rational `B ∈ ℚ \ {0}`, the set of ALL
rational solutions `(n, x) ∈ ℕ × ℚ` to `f(x) = B · n!` is **finite** (`Set.Finite`). -/
theorem poly_eq_factorial_rational_finite (hB : ATGTheoremB_Proj)
    {f : Polynomial ℤ} (hd : 2 ≤ f.natDegree)
    (hsq : Squarefree (f.map (Int.castRingHom ℚ)))
    {B : ℚ} (hB0 : B ≠ 0) :
    {t : ℕ × ℚ | Polynomial.eval t.2 (f.map (Int.castRingHom ℚ)) = B * (t.1.factorial : ℚ)}.Finite := by
  set d := f.natDegree
  have hf_ne : f ≠ 0 := by intro h0; subst h0; simp [d] at hd
  have hlc_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  have hlc_pos : 1 ≤ f.leadingCoeff.natAbs := Int.natAbs_pos.mpr hlc_ne
  have hmax_pos : 1 ≤ polyMaxCoeff f := by
    have : f.leadingCoeff.natAbs ≤ polyMaxCoeff f :=
      Finset.le_sup (f := fun j => (f.coeff j).natAbs)
        (Polynomial.mem_support_iff.mpr hlc_ne)
    omega
  have hBnum_ne : B.num ≠ 0 := Rat.num_ne_zero.mpr hB0
  have hBnum_pos : 1 ≤ B.num.natAbs := Int.natAbs_pos.mpr hBnum_ne
  have hBden_pos : 1 ≤ B.den := B.pos
  set D_max : ℕ := B.den * f.leadingCoeff.natAbs
  have hDmax_pos : 1 ≤ D_max := Nat.mul_pos hBden_pos hlc_pos
  set C_f : ℝ := hB.C d (1 / 2) * (1 + polyCoeffHeight f)
  set K_coeff : ℝ := Real.log (((d + 1) * polyMaxCoeff f : ℕ) : ℝ)
  set K_const : ℝ := Real.log (D_max : ℝ) + Real.log (B.num.natAbs : ℝ) + C_f
  set Slope : ℝ := (2 * (d : ℝ)) * Real.log 4
  set Const : ℝ := 2 * (d : ℝ) * K_const + K_coeff + Real.log (B.den : ℝ)
  obtain ⟨N₀, hN₀⟩ := log_factorial_beats_linear Slope Const
  set M : ℕ := max 1 ⌈Real.exp (2 * ((N₀ : ℝ) * Real.log 4 + K_const))⌉₊
  -- Inject (n, x) ↦ (n, x.num, x.den) into a finite box
  let emb : ℕ × ℚ → ℕ × ℤ × ℕ := fun t => (t.1, t.2.num, t.2.den)
  have hinj : Function.Injective emb := by
    intro t₁ t₂ h
    simp only [emb, Prod.mk.injEq] at h
    exact Prod.ext h.1 (Rat.ext h.2.1 h.2.2)
  have hsub : emb '' {t : ℕ × ℚ |
      Polynomial.eval t.2 (f.map (Int.castRingHom ℚ)) = B * (t.1.factorial : ℚ)} ⊆
      ↑((Finset.Icc 0 N₀) ×ˢ ((Finset.Icc (-(M : ℤ)) (M : ℤ)) ×ˢ (Finset.Icc 1 M))) := by
    rintro _ ⟨⟨n, x⟩, heq, rfl⟩
    change Polynomial.eval x (f.map (Int.castRingHom ℚ)) = B * (n.factorial : ℚ) at heq
    dsimp only [emb]
    set a : ℤ := x.num
    set b : ℕ := x.den
    have hb_pos : 1 ≤ b := x.pos
    have hcop : Nat.Coprime a.natAbs b := x.reduced
    have hx_eq : x = (a : ℚ) / (b : ℚ) := (Rat.num_div_den x).symm
    have hB_eq : B = (B.num : ℚ) / (B.den : ℚ) := (Rat.num_div_den B).symm
    rw [hx_eq, eval_map_eq_evalHomog_div f a b (by omega), hB_eq] at heq
    -- Clear denominators in ℤ: B.den * evalHomog f a b = b^d * B.num * n!
    have hZ_eq : (B.den : ℤ) * evalHomog f a (b : ℤ) =
        (b : ℤ) ^ d * B.num * (n.factorial : ℤ) := by
      have hbQ : (b : ℚ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega))
      have hBdQ : (B.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hQ : ((B.den : ℤ) * evalHomog f a (b : ℤ) : ℚ) =
          ((b : ℤ) ^ d * B.num * (n.factorial : ℤ) : ℚ) := by
        have hcross : (evalHomog f a (b : ℤ) : ℚ) * (B.den : ℚ) =
            (B.num : ℚ) * (n.factorial : ℚ) * (b : ℚ) ^ d := by
          have := congrArg (fun q => q * ((b : ℚ) ^ d * (B.den : ℚ))) heq
          field_simp [hbQ, hBdQ] at this
          linarith
        push_cast
        linarith
      exact_mod_cast hQ
    have hnat_eq : B.den * (evalHomog f a (b : ℤ)).natAbs =
        b ^ d * B.num.natAbs * n.factorial := by
      have h := congrArg Int.natAbs hZ_eq
      simpa [Int.natAbs_mul, Int.natAbs_pow] using h
    -- Step 1: b ∣ D_max = B.den * |lc f|, hence b ≤ D_max
    have hb_dvd_D : b ∣ D_max := by
      have hb_dvd_mul : (b : ℤ) ∣ (B.den : ℤ) * evalHomog f a (b : ℤ) := by
        rw [hZ_eq]
        have h1 : (b : ℤ) ∣ (b : ℤ) ^ d := dvd_pow_self (b : ℤ) (by omega)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _
      have hb_dvd_sub := dvd_mul_of_dvd_right (denom_dvd_evalHomog_sub_lc f a b) (B.den : ℤ)
      have hb_dvd_lc_a : (b : ℤ) ∣ (B.den : ℤ) * f.leadingCoeff * a ^ d := by
        have hdiff : (B.den : ℤ) * f.leadingCoeff * a ^ d =
            (B.den : ℤ) * evalHomog f a (b : ℤ) -
              (B.den : ℤ) * (evalHomog f a (b : ℤ) - f.leadingCoeff * a ^ d) := by ring
        rw [hdiff]
        exact dvd_sub hb_dvd_mul hb_dvd_sub
      have hnat_dvd : b ∣ D_max * a.natAbs ^ d := by
        have := Int.natAbs_dvd_natAbs.mpr hb_dvd_lc_a
        simpa [D_max, Int.natAbs_mul, Int.natAbs_pow] using this
      have hcop_pow : Nat.Coprime b (a.natAbs ^ d) := hcop.symm.pow_right d
      exact hcop_pow.dvd_of_dvd_mul_right hnat_dvd
    have hb_le_D : b ≤ D_max := Nat.le_of_dvd hDmax_pos hb_dvd_D
    -- Step 2: evalHomog f a b ≠ 0 and ATGTheoremB_Proj at η = 1/2
    have hF_ne : evalHomog f a (b : ℤ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hZ_eq
      have hrhs_ne : (b : ℤ) ^ d * B.num * (n.factorial : ℤ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (pow_ne_zero d (by omega)) hBnum_ne)
          (Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne')
      exact hrhs_ne hZ_eq.symm
    have hF_pos : 0 < (evalHomog f a (b : ℤ)).natAbs := Int.natAbs_pos.mpr hF_ne
    have hB_proj := hB.bound d hd (1 / 2) (by norm_num) f rfl hsq a b hb_pos hcop hF_ne
    -- Bound radical(b * |evalHomog|) ≤ D_max * |B.num| * 4^n
    have hrad_le : radical (b * (evalHomog f a (b : ℤ)).natAbs) ≤
        D_max * B.num.natAbs * 4 ^ n := by
      have hdvd_F : (evalHomog f a (b : ℤ)).natAbs ∣ b ^ d * B.num.natAbs * n.factorial :=
        ⟨B.den, by linarith⟩
      have hrad_F : radical (evalHomog f a (b : ℤ)).natAbs ≤
          b * B.num.natAbs * radical n.factorial := by
        have hmono : radical (evalHomog f a (b : ℤ)).natAbs ≤
            radical (b ^ d * B.num.natAbs * n.factorial) := by
          unfold radical
          have hpos_rhs : 0 < b ^ d * B.num.natAbs * n.factorial :=
            Nat.mul_pos (Nat.mul_pos (pow_pos hb_pos d) hBnum_pos) (Nat.factorial_pos n)
          exact Nat.le_of_dvd (radical_pos _) (Finset.prod_dvd_prod_of_subset _ _ _
            (Nat.primeFactors_mono hdvd_F hpos_rhs.ne'))
        have hrad_bd : radical (b ^ d) ≤ b := by
          unfold radical
          rw [Nat.primeFactors_pow b (by omega)]
          exact radical_le_self hb_pos
        calc
          radical (evalHomog f a (b : ℤ)).natAbs
              ≤ radical (b ^ d * B.num.natAbs * n.factorial) := hmono
          _ ≤ radical (b ^ d * B.num.natAbs) * radical n.factorial := radical_mul_le _ _
          _ ≤ (radical (b ^ d) * radical B.num.natAbs) * radical n.factorial :=
                Nat.mul_le_mul_right _ (radical_mul_le _ _)
          _ ≤ b * B.num.natAbs * radical n.factorial :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul hrad_bd (radical_le_self hBnum_pos))
      have hdvd_bF : b * (evalHomog f a (b : ℤ)).natAbs ∣
          b ^ (d + 1) * B.num.natAbs * n.factorial := by
        refine ⟨B.den, ?_⟩
        calc
          b ^ (d + 1) * B.num.natAbs * n.factorial
              = b * (b ^ d * B.num.natAbs * n.factorial) := by rw [pow_succ]; ring
          _ = b * (B.den * (evalHomog f a (b : ℤ)).natAbs) := by rw [hnat_eq]
          _ = b * (evalHomog f a (b : ℤ)).natAbs * B.den := by ring
      have hpos_rhs : 0 < b ^ (d + 1) * B.num.natAbs * n.factorial :=
        Nat.mul_pos (Nat.mul_pos (pow_pos hb_pos (d + 1)) hBnum_pos) (Nat.factorial_pos n)
      have hmono : radical (b * (evalHomog f a (b : ℤ)).natAbs) ≤
          radical (b ^ (d + 1) * B.num.natAbs * n.factorial) := by
        unfold radical
        exact Nat.le_of_dvd (radical_pos _) (Finset.prod_dvd_prod_of_subset _ _ _
          (Nat.primeFactors_mono hdvd_bF hpos_rhs.ne'))
      have hrad_bd1 : radical (b ^ (d + 1)) ≤ b := by
        unfold radical
        rw [Nat.primeFactors_pow b (by omega)]
        exact radical_le_self hb_pos
      calc
        radical (b * (evalHomog f a (b : ℤ)).natAbs)
            ≤ radical (b ^ (d + 1) * B.num.natAbs * n.factorial) := hmono
        _ ≤ radical (b ^ (d + 1) * B.num.natAbs) * radical n.factorial := radical_mul_le _ _
        _ ≤ (radical (b ^ (d + 1)) * radical B.num.natAbs) * radical n.factorial :=
              Nat.mul_le_mul_right _ (radical_mul_le _ _)
        _ ≤ D_max * B.num.natAbs * 4 ^ n :=
              Nat.mul_le_mul (Nat.mul_le_mul (le_trans hrad_bd1 hb_le_D)
                (radical_le_self hBnum_pos)) (radical_factorial_le_four_pow n)
    have hlog_rad : Real.log (radical (b * (evalHomog f a (b : ℤ)).natAbs) : ℝ) ≤
        (n : ℝ) * Real.log 4 + Real.log (D_max : ℝ) + Real.log (B.num.natAbs : ℝ) := by
      have hR : (radical (b * (evalHomog f a (b : ℤ)).natAbs) : ℝ) ≤
          (D_max : ℝ) * (B.num.natAbs : ℝ) * (4 : ℝ) ^ n := by exact_mod_cast hrad_le
      have hD_posR : (0 : ℝ) < (D_max : ℝ) := Nat.cast_pos.mpr hDmax_pos
      have hBn_posR : (0 : ℝ) < (B.num.natAbs : ℝ) := Nat.cast_pos.mpr hBnum_pos
      have h := Real.log_le_log (Nat.cast_pos.mpr (radical_pos _)) hR
      rw [Real.log_mul (mul_pos hD_posR hBn_posR).ne' (pow_pos (by norm_num : (0 : ℝ) < 4) n).ne',
        Real.log_mul hD_posR.ne' hBn_posR.ne', Real.log_pow] at h
      linarith
    have hmax_ge1 : (1 : ℝ) ≤ max (a.natAbs : ℝ) (b : ℝ) :=
      le_trans (by exact_mod_cast hb_pos) (le_max_right _ _)
    have hlog_max_nonneg : 0 ≤ Real.log (max (a.natAbs : ℝ) (b : ℝ)) :=
      Real.log_nonneg hmax_ge1
    have hd_sub_ge : (1 / 2 : ℝ) ≤ (d : ℝ) - 1 - 1 / 2 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hhalf_max_le : (1 / 2 : ℝ) * Real.log (max (a.natAbs : ℝ) (b : ℝ)) ≤
        (n : ℝ) * Real.log 4 + K_const := by
      have h1 : (1 / 2 : ℝ) * Real.log (max (a.natAbs : ℝ) (b : ℝ)) ≤
          ((d : ℝ) - 1 - 1 / 2) * Real.log (max (a.natAbs : ℝ) (b : ℝ)) :=
        mul_le_mul_of_nonneg_right hd_sub_ge hlog_max_nonneg
      dsimp only [K_const, C_f]
      linarith
    -- Step 3: Compare log(n!) with d * log(max(|a|, b)) to bound n ≤ N₀
    have hfac_le_F : n.factorial ≤ B.den * (evalHomog f a (b : ℤ)).natAbs := by
      rw [hnat_eq]
      have h1 : 1 ≤ b ^ d * B.num.natAbs := Nat.mul_pos (pow_pos hb_pos d) hBnum_pos
      calc
        n.factorial = 1 * n.factorial := (one_mul _).symm
        _ ≤ (b ^ d * B.num.natAbs) * n.factorial := Nat.mul_le_mul_right _ h1
    have hlog_fac_le : Real.log (n.factorial : ℝ) ≤
        Real.log (B.den : ℝ) + K_coeff + (d : ℝ) * Real.log (max (a.natAbs : ℝ) (b : ℝ)) := by
      have hF_bd := evalHomog_natAbs_le f a b
      have hnat_bd : n.factorial ≤
          B.den * ((d + 1) * polyMaxCoeff f) * (max a.natAbs b) ^ d := by
        calc
          n.factorial ≤ B.den * (evalHomog f a (b : ℤ)).natAbs := hfac_le_F
          _ ≤ B.den * ((d + 1) * polyMaxCoeff f * (max a.natAbs b) ^ d) :=
                Nat.mul_le_mul_left _ hF_bd
          _ = B.den * ((d + 1) * polyMaxCoeff f) * (max a.natAbs b) ^ d := by ring
      have hR : (n.factorial : ℝ) ≤
          (B.den : ℝ) * (((d + 1) * polyMaxCoeff f : ℕ) : ℝ) *
            (max (a.natAbs : ℝ) (b : ℝ)) ^ d := by
        have h1 : (n.factorial : ℝ) ≤
            (B.den : ℝ) * (((d + 1) * polyMaxCoeff f : ℕ) : ℝ) * ((max a.natAbs b : ℕ) : ℝ) ^ d := by
          exact_mod_cast hnat_bd
        simpa [Nat.cast_max] using h1
      have hBd_posR : (0 : ℝ) < (B.den : ℝ) := Nat.cast_pos.mpr hBden_pos
      have hKc_posR : (0 : ℝ) < (((d + 1) * polyMaxCoeff f : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (by omega) hmax_pos)
      have h := Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos n)) hR
      rw [Real.log_mul (mul_pos hBd_posR hKc_posR).ne' (pow_pos (by linarith) d).ne',
        Real.log_mul hBd_posR.ne' hKc_posR.ne', Real.log_pow] at h
      dsimp only [K_coeff]
      linarith
    have hn_le : n ≤ N₀ := by
      by_contra hgt
      have hbeat := hN₀ n (Nat.lt_of_not_ge hgt)
      have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hscaled : (d : ℝ) * Real.log (max (a.natAbs : ℝ) (b : ℝ)) ≤
          2 * (d : ℝ) * ((n : ℝ) * Real.log 4 + K_const) := by
        have := mul_le_mul_of_nonneg_left hhalf_max_le (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ))
        linarith
      dsimp only [Slope, Const] at hbeat
      linarith
    -- Step 4: Bound max(|a|, b) ≤ M using n ≤ N₀
    have hlog_max_le : Real.log (max (a.natAbs : ℝ) (b : ℝ)) ≤
        2 * ((N₀ : ℝ) * Real.log 4 + K_const) := by
      have hnR : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hn_le
      have hlog4_pos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have := mul_le_mul_of_nonneg_right hnR hlog4_pos
      linarith
    have hmax_le_M : max (a.natAbs : ℝ) (b : ℝ) ≤ (M : ℝ) := by
      have hexp := Real.exp_le_exp.mpr hlog_max_le
      rw [Real.exp_log (by linarith)] at hexp
      have h1 : Real.exp (2 * ((N₀ : ℝ) * Real.log 4 + K_const)) ≤
          (⌈Real.exp (2 * ((N₀ : ℝ) * Real.log 4 + K_const))⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈Real.exp (2 * ((N₀ : ℝ) * Real.log 4 + K_const))⌉₊ : ℝ) ≤ (M : ℝ) :=
        Nat.cast_le.mpr (le_max_right 1 _)
      linarith
    have ha_le : a.natAbs ≤ M := by exact_mod_cast le_trans (le_max_left _ _) hmax_le_M
    have hb_le : b ≤ M := by exact_mod_cast le_trans (le_max_right _ _) hmax_le_M
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc]
    exact ⟨⟨Nat.zero_le _, hn_le⟩, ⟨by omega, by omega⟩, ⟨hb_pos, hb_le⟩⟩
  exact Set.Finite.of_finite_image ((Finset.finite_toSet _).subset hsub) hinj.injOn

/-- **Corollary 7.6 (Rational Erdős–Selfridge Factorial Collisions)**:
For every `k ≥ 2`, `{(n, x) : ℕ × ℚ | ∏_{j=0}^{k-1} (x + j) = n!}.Finite`. -/
theorem erdos_selfridge_factorial_finite (hB : ATGTheoremB_Proj) {k : ℕ} (hk : 2 ≤ k) :
    {t : ℕ × ℚ | ∏ j ∈ Finset.range k, (t.2 + (j : ℚ)) = (t.1.factorial : ℚ)}.Finite := by
  let f : Polynomial ℤ := ∏ j ∈ Finset.range k, (X + C (j : ℤ))
  have hf_deg : f.natDegree = k := by
    have hmon : ∀ j ∈ Finset.range k, (X + C (j : ℤ) : Polynomial ℤ).Monic := fun j _ =>
      Polynomial.monic_X_add_C (j : ℤ)
    rw [Polynomial.natDegree_prod_of_monic _ _ hmon]
    have hdeg1 : ∀ j ∈ Finset.range k, (X + C (j : ℤ) : Polynomial ℤ).natDegree = 1 := fun j _ =>
      Polynomial.natDegree_X_add_C (j : ℤ)
    rw [Finset.sum_congr rfl hdeg1]
    simp
  have hmap_f : f.map (Int.castRingHom ℚ) = ∏ j ∈ Finset.range k, (X + C (j : ℚ)) := by
    simp [f, Polynomial.map_prod]
  have hsq : Squarefree (f.map (Int.castRingHom ℚ)) := by
    rw [hmap_f]
    have haux : ∀ s : Finset ℕ, Squarefree (∏ j ∈ s, (X + C (j : ℚ))) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j t hjt ih =>
        rw [Finset.prod_insert hjt]
        have hlin_sq : Squarefree (X + C (j : ℚ) : Polynomial ℚ) :=
          (Polynomial.irreducible_of_degree_eq_one (by rw [Polynomial.degree_X_add_C])).squarefree
        have hcop_prod : IsCoprime (X + C (j : ℚ) : Polynomial ℚ)
            (∏ i ∈ t, (X + C (i : ℚ))) := by
          refine IsCoprime.prod_right fun i hi => ?_
          have hne : (j : ℚ) ≠ (i : ℚ) := by
            intro heq
            have hnat : j = i := Nat.cast_injective heq
            exact hjt (hnat ▸ hi)
          have hdiff : ((j : ℚ) - (i : ℚ)) ≠ 0 := sub_ne_zero.mpr hne
          refine ⟨C ((j : ℚ) - (i : ℚ))⁻¹, -C ((j : ℚ) - (i : ℚ))⁻¹, ?_⟩
          have : C ((j : ℚ) - (i : ℚ))⁻¹ * (X + C (j : ℚ)) +
              (-C ((j : ℚ) - (i : ℚ))⁻¹) * (X + C (i : ℚ)) =
              C (((j : ℚ) - (i : ℚ))⁻¹ * ((j : ℚ) - (i : ℚ))) := by
            simp only [map_mul, map_sub]
            ring
          rw [this, inv_mul_cancel₀ hdiff, map_one]
        exact squarefree_mul_iff.mpr ⟨hcop_prod.isRelPrime, hlin_sq, ih⟩
    exact haux (Finset.range k)
  have hfin := poly_eq_factorial_rational_finite hB (f := f) (by omega) hsq (B := 1) one_ne_zero
  refine hfin.subset ?_
  rintro ⟨n, x⟩ heq
  change ∏ j ∈ Finset.range k, (x + (j : ℚ)) = (n.factorial : ℚ) at heq
  change Polynomial.eval x (f.map (Int.castRingHom ℚ)) = 1 * (n.factorial : ℚ)
  rw [hmap_f, Polynomial.eval_prod]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, one_mul]
  exact heq

/-! ## Step 4: Effective Fermat–Catalan Conjecture (`ATGTheoremA`) -/

/-- **Lemma 7.7 (Sharp Hurwitz `41/42` Gap)**:
For all integers `p, q, r ≥ 2`, if `1/p + 1/q + 1/r < 1` then `1/p + 1/q + 1/r ≤ 41/42`. -/
theorem hurwitz_41_42_gap {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hlt : (1 : ℝ) / (p : ℝ) + 1 / (q : ℝ) + 1 / (r : ℝ) < 1) :
    (1 : ℝ) / (p : ℝ) + 1 / (q : ℝ) + 1 / (r : ℝ) ≤ 41 / 42 := by
  -- WLOG reduce to sorted triples a ≤ b ≤ c
  have hsorted : ∀ {a b c : ℕ}, 2 ≤ a → a ≤ b → b ≤ c →
      (1 : ℝ) / (a : ℝ) + 1 / (b : ℝ) + 1 / (c : ℝ) < 1 →
      (1 : ℝ) / (a : ℝ) + 1 / (b : ℝ) + 1 / (c : ℝ) ≤ 41 / 42 := by
    intro a b c ha hab hbc hlt'
    by_cases ha4 : 4 ≤ a
    · have h1 : (1 : ℝ) / (a : ℝ) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast ha4)
      have h2 : (1 : ℝ) / (b : ℝ) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (le_trans ha4 hab))
      have h3 : (1 : ℝ) / (c : ℝ) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (le_trans ha4 (le_trans hab hbc)))
      linarith
    · have ha23 : a = 2 ∨ a = 3 := by omega
      rcases ha23 with rfl | rfl
      · -- a = 2
        by_cases hb5 : 5 ≤ b
        · have h2 : (1 : ℝ) / (b : ℝ) ≤ 1 / 5 :=
            one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hb5)
          have h3 : (1 : ℝ) / (c : ℝ) ≤ 1 / 5 :=
            one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (le_trans hb5 hbc))
          simp only [Nat.cast_ofNat] at *
          linarith
        · have hb234 : b = 2 ∨ b = 3 ∨ b = 4 := by omega
          rcases hb234 with rfl | rfl | rfl
          · exfalso
            have hcpos : (0 : ℝ) < 1 / (c : ℝ) := by positivity
            simp only [Nat.cast_ofNat] at hlt'
            linarith
          · -- a = 2, b = 3 => c ≥ 7
            have hc7 : 7 ≤ c := by
              by_contra hlt7
              have hc_le6 : (c : ℝ) ≤ 6 := by exact_mod_cast (by omega : c ≤ 6)
              have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
              have h1 : (1 : ℝ) / 6 ≤ 1 / (c : ℝ) := one_div_le_one_div_of_le hc_pos hc_le6
              simp only [Nat.cast_ofNat] at hlt'
              linarith
            have h3 : (1 : ℝ) / (c : ℝ) ≤ 1 / 7 :=
              one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hc7)
            simp only [Nat.cast_ofNat]
            linarith
          · -- a = 2, b = 4 => c ≥ 5
            have hc5 : 5 ≤ c := by
              by_contra hlt5
              have hc_le4 : (c : ℝ) ≤ 4 := by exact_mod_cast (by omega : c ≤ 4)
              have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
              have h1 : (1 : ℝ) / 4 ≤ 1 / (c : ℝ) := one_div_le_one_div_of_le hc_pos hc_le4
              simp only [Nat.cast_ofNat] at hlt'
              linarith
            have h3 : (1 : ℝ) / (c : ℝ) ≤ 1 / 5 :=
              one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hc5)
            simp only [Nat.cast_ofNat]
            linarith
      · -- a = 3 => b ≥ 3
        by_cases hb4 : 4 ≤ b
        · have h2 : (1 : ℝ) / (b : ℝ) ≤ 1 / 4 :=
            one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hb4)
          have h3 : (1 : ℝ) / (c : ℝ) ≤ 1 / 4 :=
            one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (le_trans hb4 hbc))
          simp only [Nat.cast_ofNat]
          linarith
        · have hb3 : b = 3 := by omega
          subst hb3
          have hc4 : 4 ≤ c := by
            by_contra hlt4
            have hc3 : c = 3 := by omega
            subst hc3; norm_num at hlt'
          have h3 : (1 : ℝ) / (c : ℝ) ≤ 1 / 4 :=
            one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hc4)
          simp only [Nat.cast_ofNat]
          linarith
  -- Sort (p, q, r) into 6 cases
  rcases le_total p q with hpq | hqp
  · rcases le_total q r with hqr | hrq
    · exact hsorted hp hpq hqr hlt
    · rcases le_total p r with hpr | hrp
      · have := hsorted hp hpr hrq (by linarith); linarith
      · have := hsorted hr hrp hpq (by linarith); linarith
  · rcases le_total p r with hpr | hrp
    · have := hsorted hq hqp hpr (by linarith); linarith
    · rcases le_total q r with hqr | hrq
      · have := hsorted hq hqr hrp (by linarith); linarith
      · have := hsorted hr hrq hqp (by linarith); linarith

/-- **Headline Theorem 7.8 (Effective Fermat–Catalan Power Bound)**:
Conditional **ONLY** on `ATGTheoremA`, every coprime solution to `A^p + B^q = C^r`
with `A, B, C, p, q, r ≥ 2` and `1/p + 1/q + 1/r < 1` satisfies
`C^r ≤ (max 1 (hA.K (1/84)))^84`. -/
theorem fermat_catalan_effective_bound (hA : ATGTheoremA)
    {A B C p q r : ℕ} (hA2 : 2 ≤ A) (hB2 : 2 ≤ B) (hC2 : 2 ≤ C)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hcop : Nat.Coprime A B)
    (hhurw : (1 : ℝ) / (p : ℝ) + 1 / (q : ℝ) + 1 / (r : ℝ) < 1)
    (heq : A ^ p + B ^ q = C ^ r) :
    ((C ^ r : ℕ) : ℝ) ≤ (max 1 (hA.K (1 / 84))) ^ (84 : ℕ) := by
  have hAp_pos : 0 < A ^ p := pow_pos (by omega) p
  have hBq_pos : 0 < B ^ q := pow_pos (by omega) q
  have hCr_pos : 0 < C ^ r := pow_pos (by omega) r
  have hcop_pow : Nat.Coprime (A ^ p) (B ^ q) := hcop.pow p q
  have habc := hA.bound (1 / 84) (by norm_num) (A ^ p) (B ^ q) (C ^ r) hAp_pos hBq_pos heq hcop_pow
  have hK_pos : 0 < hA.K (1 / 84) := hA.K_pos (1 / 84) (by norm_num)
  have hrad_le : radical (A ^ p * B ^ q * C ^ r) ≤ A * B * C := by
    have hA_rad : radical (A ^ p) ≤ A := by
      unfold radical; rw [Nat.primeFactors_pow A (by omega)]; exact radical_le_self (by omega)
    have hB_rad : radical (B ^ q) ≤ B := by
      unfold radical; rw [Nat.primeFactors_pow B (by omega)]; exact radical_le_self (by omega)
    have hC_rad : radical (C ^ r) ≤ C := by
      unfold radical; rw [Nat.primeFactors_pow C (by omega)]; exact radical_le_self (by omega)
    calc
      radical (A ^ p * B ^ q * C ^ r) ≤ radical (A ^ p * B ^ q) * radical (C ^ r) :=
        radical_mul_le _ _
      _ ≤ (radical (A ^ p) * radical (B ^ q)) * radical (C ^ r) :=
        Nat.mul_le_mul_right _ (radical_mul_le _ _)
      _ ≤ A * B * C := Nat.mul_le_mul (Nat.mul_le_mul hA_rad hB_rad) hC_rad
  have hCr_posR : (0 : ℝ) < ((C ^ r : ℕ) : ℝ) := Nat.cast_pos.mpr hCr_pos
  have hrad_posR : (0 : ℝ) < (radical (A ^ p * B ^ q * C ^ r) : ℝ) :=
    Nat.cast_pos.mpr (radical_pos _)
  have hlog_abc := Real.log_le_log hCr_posR habc
  rw [Real.log_mul hK_pos.ne' (Real.rpow_pos_of_pos hrad_posR _).ne',
    Real.log_rpow hrad_posR] at hlog_abc
  have hlog_rad : Real.log (radical (A ^ p * B ^ q * C ^ r) : ℝ) ≤
      Real.log (A : ℝ) + Real.log (B : ℝ) + Real.log (C : ℝ) := by
    have hR : (radical (A ^ p * B ^ q * C ^ r) : ℝ) ≤ (A : ℝ) * (B : ℝ) * (C : ℝ) := by
      exact_mod_cast hrad_le
    have hA_posR : (0 : ℝ) < (A : ℝ) := by positivity
    have hB_posR : (0 : ℝ) < (B : ℝ) := by positivity
    have hC_posR : (0 : ℝ) < (C : ℝ) := by positivity
    have h := Real.log_le_log hrad_posR hR
    rw [Real.log_mul (mul_pos hA_posR hB_posR).ne' hC_posR.ne',
      Real.log_mul hA_posR.ne' hB_posR.ne'] at h
    exact h
  have hlogA : Real.log (A : ℝ) ≤ Real.log ((C ^ r : ℕ) : ℝ) / (p : ℝ) := by
    have h1 := Real.log_le_log (Nat.cast_pos.mpr hAp_pos)
      (by exact_mod_cast (by omega : A ^ p ≤ C ^ r) : ((A ^ p : ℕ) : ℝ) ≤ ((C ^ r : ℕ) : ℝ))
    rw [Nat.cast_pow, Real.log_pow] at h1
    exact (le_div_iff₀' (Nat.cast_pos.mpr (by omega : 0 < p))).mpr h1
  have hlogB : Real.log (B : ℝ) ≤ Real.log ((C ^ r : ℕ) : ℝ) / (q : ℝ) := by
    have h1 := Real.log_le_log (Nat.cast_pos.mpr hBq_pos)
      (by exact_mod_cast (by omega : B ^ q ≤ C ^ r) : ((B ^ q : ℕ) : ℝ) ≤ ((C ^ r : ℕ) : ℝ))
    rw [Nat.cast_pow, Real.log_pow] at h1
    exact (le_div_iff₀' (Nat.cast_pos.mpr (by omega : 0 < q))).mpr h1
  have hlogC : Real.log (C : ℝ) = Real.log ((C ^ r : ℕ) : ℝ) / (r : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hrR]
  have hgap := hurwitz_41_42_gap hp hq hr hhurw
  have hlogCr_nonneg : 0 ≤ Real.log ((C ^ r : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hCr_pos)
  have hsum_ABC : Real.log (A : ℝ) + Real.log (B : ℝ) + Real.log (C : ℝ) ≤
      (41 / 42 : ℝ) * Real.log ((C ^ r : ℕ) : ℝ) := by
    have h1 : Real.log (A : ℝ) + Real.log (B : ℝ) + Real.log (C : ℝ) ≤
        ((1 : ℝ) / (p : ℝ) + 1 / (q : ℝ) + 1 / (r : ℝ)) * Real.log ((C ^ r : ℕ) : ℝ) := by
      have : ((1 : ℝ) / (p : ℝ) + 1 / (q : ℝ) + 1 / (r : ℝ)) * Real.log ((C ^ r : ℕ) : ℝ) =
          Real.log ((C ^ r : ℕ) : ℝ) / (p : ℝ) + Real.log ((C ^ r : ℕ) : ℝ) / (q : ℝ) +
          Real.log ((C ^ r : ℕ) : ℝ) / (r : ℝ) := by ring
      linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_right hgap hlogCr_nonneg)
  have hlogK_le : Real.log (hA.K (1 / 84)) ≤ Real.log (max 1 (hA.K (1 / 84))) :=
    Real.log_le_log hK_pos (le_max_right 1 _)
  -- Surplus: 1 - (85/84)*(41/42) = 43/3528 ≥ 1/84
  have hlog_bound : Real.log ((C ^ r : ℕ) : ℝ) ≤ 84 * Real.log (max 1 (hA.K (1 / 84))) := by
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_bound
  rw [Real.exp_log hCr_posR] at hexp
  have hrhs_eq : Real.exp (84 * Real.log (max 1 (hA.K (1 / 84)))) =
      (max 1 (hA.K (1 / 84))) ^ (84 : ℕ) := by
    have hpos : 0 < max 1 (hA.K (1 / 84)) := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    rw [← Real.exp_log (pow_pos hpos 84), Real.log_pow]
    norm_num
  rwa [hrhs_eq] at hexp

/-- **Headline Theorem 7.9 (Effective Fermat–Catalan Finiteness over All Six Variables)**:
Conditional **ONLY** on `ATGTheoremA`, the set of ALL coprime 6-tuples `(A, B, C, p, q, r)`
with `A, B, C, p, q, r ≥ 2`, `1/p + 1/q + 1/r < 1`, and `A^p + B^q = C^r` is **finite**. -/
theorem fermat_catalan_finite (hA : ATGTheoremA) :
    {t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ |
      let (A, B, C, p, q, r) := t
      2 ≤ A ∧ 2 ≤ B ∧ 2 ≤ C ∧ 2 ≤ p ∧ 2 ≤ q ∧ 2 ≤ r ∧
      Nat.Coprime A B ∧
      (1 : ℝ) / (p : ℝ) + 1 / (q : ℝ) + 1 / (r : ℝ) < 1 ∧
      A ^ p + B ^ q = C ^ r}.Finite := by
  set M : ℕ := ⌈(max 1 (hA.K (1 / 84))) ^ (84 : ℕ)⌉₊
  let box := Finset.Icc 2 M
  have hsub : {t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ |
      let (A, B, C, p, q, r) := t
      2 ≤ A ∧ 2 ≤ B ∧ 2 ≤ C ∧ 2 ≤ p ∧ 2 ≤ q ∧ 2 ≤ r ∧
      Nat.Coprime A B ∧
      (1 : ℝ) / (p : ℝ) + 1 / (q : ℝ) + 1 / (r : ℝ) < 1 ∧
      A ^ p + B ^ q = C ^ r} ⊆
      ↑(box ×ˢ (box ×ˢ (box ×ˢ (box ×ˢ (box ×ˢ box))))) := by
    rintro ⟨A, B, C, p, q, r⟩ ⟨hA2, hB2, hC2, hp, hq, hr, hcop, hhurw, heq⟩
    have hbd := fermat_catalan_effective_bound hA hA2 hB2 hC2 hp hq hr hcop hhurw heq
    have hCr_le : C ^ r ≤ M := by
      have h1 : ((C ^ r : ℕ) : ℝ) ≤ (M : ℝ) := le_trans hbd (Nat.le_ceil _)
      exact_mod_cast h1
    have hAp_le : A ^ p ≤ M := by omega
    have hBq_le : B ^ q ≤ M := by omega
    have hA_le : A ≤ M := le_trans (Nat.le_self_pow (by omega) A) hAp_le
    have hB_le : B ≤ M := le_trans (Nat.le_self_pow (by omega) B) hBq_le
    have hC_le : C ≤ M := le_trans (Nat.le_self_pow (by omega) C) hCr_le
    have hp_le : p ≤ M := le_trans Nat.lt_two_pow_self.le (le_trans (Nat.pow_le_pow_left hA2 p) hAp_le)
    have hq_le : q ≤ M := le_trans Nat.lt_two_pow_self.le (le_trans (Nat.pow_le_pow_left hB2 q) hBq_le)
    have hr_le : r ≤ M := le_trans Nat.lt_two_pow_self.le (le_trans (Nat.pow_le_pow_left hC2 r) hCr_le)
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc, box]
    exact ⟨⟨hA2, hA_le⟩, ⟨hB2, hB_le⟩, ⟨hC2, hC_le⟩, ⟨hp, hp_le⟩, ⟨hq, hq_le⟩, ⟨hr, hr_le⟩⟩
  exact (Finset.finite_toSet _).subset hsub

end ATGBreakthroughs.Path7
