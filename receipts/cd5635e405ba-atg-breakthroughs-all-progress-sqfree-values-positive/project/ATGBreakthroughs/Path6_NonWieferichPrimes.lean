import Mathlib
import ATGBreakthroughs.ATGInputs

/-!
# Path 6: Effective Quantitative Infinitude of Non-Wieferich Primes & Effective Pillai's Conjecture

Zero-caveat breakthroughs deduced directly from `ATGTheoremA` (effective rational *abc*)
with **zero additional hypotheses or interfaces**:

1. **Silverman's Quantitative Non-Wieferich Primes Theorem (1988, Made Effective)**:
   For EVERY integer base `a ≥ 2`, there is an explicit effective `X₀(a)` such that for all
   `X ≥ X₀(a)`,
   `#{p ≤ X prime : p ∤ a ∧ a^(p-1) ≢ 1 (mod p²)} ≥ (1 / (4 log a)) · log X`,
   and in particular the set of non-Wieferich primes in base `a` is **infinite** (`Set.Infinite`).
   - Exact squarefree / powerful factorization `m = sqfreePart m * powerfulPart m` with
     `(radical m)^2 ≤ sqfreePart m * m`.
   - Wieferich trap (`isNonWieferich_of_mem_sqfreePart_factors`): every prime `p ∣ sqfreePart (a^n - 1)`
     is non-Wieferich in base `a`.
   - `ATGTheoremA` lower bound: `log (sqfreePart (a^n - 1)) ≥ (3/5) n log a - C_a`.
   - Multiplicative-order double counting across `1 ≤ n ≤ ⌊log X / log a⌋`:
     `∑_{n ≤ N} log (sqfreePart (a^n - 1)) ≤ nonWieferichCount a X · N log a`.
2. **Effective Pillai's Conjecture (`pillai_effective_bound`, `pillai_solutions_finite`)**:
   For EVERY nonzero integer `c ≠ 0`, there is an explicit effective bound `B(c)` such that
   every solution `(a, b, x, y) ∈ ℕ⁴` to `a^x - b^y = c` with `a, b ≥ 2`, `x, y ≥ 2`,
   `(x, y) ≠ (2, 2)` satisfies `max (a^x) (b^y) ≤ B(c)`, hence the solution set is **finite**
   (`Set.Finite`).
-/

open scoped BigOperators

namespace ATGBreakthroughs.Path6

/-! ## Part A: Silverman's Effective Quantitative Non-Wieferich Primes Theorem -/

/-- A prime `p` is non-Wieferich in base `a` if `p ∤ a` and `a^(p - 1) ≢ 1 (mod p²)`. -/
def IsNonWieferich (a p : ℕ) : Prop :=
  p.Prime ∧ ¬ p ∣ a ∧ ¬ p ^ 2 ∣ a ^ (p - 1) - 1

/-- Finset of non-Wieferich primes `p ≤ X` in base `a`. -/
def nonWieferichSet (a X : ℕ) : Finset ℕ :=
  (Finset.Icc 2 X).filter (fun p => p.Prime ∧ ¬ p ∣ a ∧ ¬ p ^ 2 ∣ a ^ (p - 1) - 1)

/-- Count of non-Wieferich primes `p ≤ X` in base `a`. -/
def nonWieferichCount (a X : ℕ) : ℕ :=
  (nonWieferichSet a X).card

/-- The prime factors of `m` appearing with exact exponent 1 (`p ∣ m ∧ ¬ p^2 ∣ m`). -/
def sqfreePrimeFactors (m : ℕ) : Finset ℕ :=
  m.primeFactors.filter (fun p => ¬ p ^ 2 ∣ m)

/-- The squarefree part `u(m) = ∏_{p ∣ m, p² ∤ m} p` of a natural number `m`. -/
def sqfreePart (m : ℕ) : ℕ :=
  (sqfreePrimeFactors m).prod id

/-- The complementary powerful part `v(m) = m / u(m)`. -/
def powerfulPart (m : ℕ) : ℕ :=
  m / sqfreePart m

lemma sqfreePart_pos (m : ℕ) : 0 < sqfreePart m := by
  unfold sqfreePart sqfreePrimeFactors
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

lemma sqfreePart_dvd (m : ℕ) : sqfreePart m ∣ m := by
  unfold sqfreePart sqfreePrimeFactors
  have h := finset_prod_pow_dvd_of_prime (s := m.primeFactors.filter (fun p => ¬ p ^ 2 ∣ m))
    (n := m) (k := 1)
    (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
    (fun p hp => by simpa using Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
  simpa using h

lemma sqfreePart_mul_powerfulPart (m : ℕ) : sqfreePart m * powerfulPart m = m :=
  Nat.mul_div_cancel' (sqfreePart_dvd m)

lemma prime_dvd_sqfreePart_iff {m p : ℕ} (hp : p.Prime) :
    p ∣ sqfreePart m ↔ p ∈ sqfreePrimeFactors m := by
  constructor
  · intro hdvd
    unfold sqfreePart at hdvd
    obtain ⟨q, hq_mem, hq_dvd⟩ := hp.prime.dvd_finsetProd_iff id |>.mp hdvd
    have hq_prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq_mem).1
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hq_dvd
    exact hpq ▸ hq_mem
  · intro hmem
    unfold sqfreePart
    exact Finset.dvd_prod_of_mem id hmem

lemma coprime_sqfreePart_powerfulPart {m : ℕ} (_hm : 0 < m) :
    Nat.Coprime (sqfreePart m) (powerfulPart m) := by
  by_contra hnc
  obtain ⟨p, hp, hpu, hpv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hmem := (prime_dvd_sqfreePart_iff hp).mp hpu
  have hnsq : ¬ p ^ 2 ∣ m := (Finset.mem_filter.mp hmem).2
  have hsq : p ^ 2 ∣ m := by
    rw [← sqfreePart_mul_powerfulPart m, sq]
    exact mul_dvd_mul hpu hpv
  exact hnsq hsq

lemma isPowerful_powerfulPart {m : ℕ} (hm : 0 < m) : IsPowerful (powerfulPart m) := by
  have hv_pos : 0 < powerfulPart m := by
    by_contra h0
    have hv0 : powerfulPart m = 0 := Nat.eq_zero_of_not_pos h0
    have := sqfreePart_mul_powerfulPart m
    rw [hv0, mul_zero] at this
    omega
  refine ⟨hv_pos, fun p hp hpv => ?_⟩
  have hpm : p ∣ m := by
    rw [← sqfreePart_mul_powerfulPart m]
    exact dvd_mul_of_dvd_right hpv _
  have hmem_pf : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, hm.ne'⟩
  have hpsq_m : p ^ 2 ∣ m := by
    by_contra hnsq
    have hmem_sq : p ∈ sqfreePrimeFactors m := Finset.mem_filter.mpr ⟨hmem_pf, hnsq⟩
    have hpu : p ∣ sqfreePart m := (prime_dvd_sqfreePart_iff hp).mpr hmem_sq
    have hcop := coprime_sqfreePart_powerfulPart hm
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpu hpv)
  have hcop_pu : Nat.Coprime (p ^ 2) (sqfreePart m) := by
    refine Nat.Coprime.pow_left 2 (hp.coprime_iff_not_dvd.mpr fun hpu => ?_)
    exact hp.not_dvd_one ((coprime_sqfreePart_powerfulPart hm) ▸ Nat.dvd_gcd hpu hpv)
  rw [← sqfreePart_mul_powerfulPart m] at hpsq_m
  exact hcop_pu.dvd_of_dvd_mul_left hpsq_m

/-- Key radical inequality: for every positive integer `m`, `(radical m)^2 ≤ sqfreePart m * m`. -/
lemma radical_sq_le_sqfreePart_mul {m : ℕ} (hm : 0 < m) :
    (radical m) ^ 2 ≤ sqfreePart m * m := by
  have hrad_le : radical m ≤ sqfreePart m * radical (powerfulPart m) := by
    calc
      radical m = radical (sqfreePart m * powerfulPart m) := by rw [sqfreePart_mul_powerfulPart]
      _ ≤ radical (sqfreePart m) * radical (powerfulPart m) := radical_mul_le _ _
      _ ≤ sqfreePart m * radical (powerfulPart m) :=
            Nat.mul_le_mul_right _ (radical_le_self (sqfreePart_pos m))
  have hpow := radical_sq_le_of_powerful (isPowerful_powerfulPart hm)
  calc
    (radical m) ^ 2 ≤ (sqfreePart m * radical (powerfulPart m)) ^ 2 :=
          Nat.pow_le_pow_left hrad_le 2
    _ = sqfreePart m ^ 2 * (radical (powerfulPart m)) ^ 2 := mul_pow _ _ _
    _ ≤ sqfreePart m ^ 2 * powerfulPart m := Nat.mul_le_mul_left _ hpow
    _ = sqfreePart m * (sqfreePart m * powerfulPart m) := by ring
    _ = sqfreePart m * m := by rw [sqfreePart_mul_powerfulPart]

lemma radical_pow_le (a n : ℕ) (ha : 0 < a) : radical (a ^ n) ≤ a := by
  by_cases hn : n = 0
  · subst hn; simpa [radical] using Nat.succ_le_of_lt ha
  · unfold radical
    rw [Nat.primeFactors_pow a hn]
    exact radical_le_self ha

/-- **Lemma 6.1 (ATG Theorem A Lower Bound on the Squarefree Part of `a^n - 1`)**:
For every base `a ≥ 2` and every `n ≥ 1`,
`log (sqfreePart (a^n - 1)) ≥ (3/5) · n · log a - ((8/5) · log (hA.K (1/4)) + 2 · log a)`. -/
theorem sqfreePart_pow_sub_one_lower_bound (hA : ATGTheoremA) {a n : ℕ}
    (ha : 2 ≤ a) (hn : 1 ≤ n) :
    (3 / 5 : ℝ) * (n : ℝ) * Real.log (a : ℝ) -
        ((8 / 5 : ℝ) * Real.log (hA.K (1 / 4)) + 2 * Real.log (a : ℝ)) ≤
      Real.log (sqfreePart (a ^ n - 1) : ℝ) := by
  have han_ge2 : 2 ≤ a ^ n := le_trans ha (Nat.le_self_pow (by omega) a)
  have hm_pos : 0 < a ^ n - 1 := by omega
  have hsum : 1 + (a ^ n - 1) = a ^ n := by omega
  have hcop : Nat.Coprime 1 (a ^ n - 1) := Nat.coprime_one_left _
  have habc := hA.bound (1 / 4) (by norm_num) 1 (a ^ n - 1) (a ^ n)
    (by norm_num) hm_pos hsum hcop
  have hK_pos : 0 < hA.K (1 / 4) := hA.K_pos (1 / 4) (by norm_num)
  have han_posR : (0 : ℝ) < ((a ^ n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha_posR : (0 : ℝ) < (a : ℝ) := by positivity
  have hrad_abc_pos : (0 : ℝ) < (radical (1 * (a ^ n - 1) * a ^ n) : ℝ) :=
    Nat.cast_pos.mpr (radical_pos _)
  have hlog_abc := Real.log_le_log han_posR habc
  rw [Real.log_mul hK_pos.ne' (Real.rpow_pos_of_pos hrad_abc_pos _).ne',
    Real.log_rpow hrad_abc_pos, Nat.cast_pow, Real.log_pow] at hlog_abc
  -- Bound radical(1 * (a^n - 1) * a^n) ≤ a * radical(a^n - 1)
  have hrad_split : radical (1 * (a ^ n - 1) * a ^ n) ≤ a * radical (a ^ n - 1) := by
    rw [one_mul]
    calc
      radical ((a ^ n - 1) * a ^ n) ≤ radical (a ^ n - 1) * radical (a ^ n) :=
        radical_mul_le _ _
      _ ≤ radical (a ^ n - 1) * a := Nat.mul_le_mul_left _ (radical_pow_le a n (by omega))
      _ = a * radical (a ^ n - 1) := mul_comm _ _
  have hrad_m_pos : (0 : ℝ) < (radical (a ^ n - 1) : ℝ) := Nat.cast_pos.mpr (radical_pos _)
  have hlog_rad : Real.log (radical (1 * (a ^ n - 1) * a ^ n) : ℝ) ≤
      Real.log (a : ℝ) + Real.log (radical (a ^ n - 1) : ℝ) := by
    have hR : (radical (1 * (a ^ n - 1) * a ^ n) : ℝ) ≤ (a : ℝ) * (radical (a ^ n - 1) : ℝ) := by
      exact_mod_cast hrad_split
    have h := Real.log_le_log hrad_abc_pos hR
    rwa [Real.log_mul ha_posR.ne' hrad_m_pos.ne'] at h
  -- Apply (radical m)^2 ≤ sqfreePart m * m ≤ sqfreePart m * a^n
  have hrad_sq : (radical (a ^ n - 1)) ^ 2 ≤ sqfreePart (a ^ n - 1) * a ^ n := by
    calc
      (radical (a ^ n - 1)) ^ 2 ≤ sqfreePart (a ^ n - 1) * (a ^ n - 1) :=
        radical_sq_le_sqfreePart_mul hm_pos
      _ ≤ sqfreePart (a ^ n - 1) * a ^ n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hu_pos : (0 : ℝ) < (sqfreePart (a ^ n - 1) : ℝ) :=
    Nat.cast_pos.mpr (sqfreePart_pos _)
  have hlog_sq : 2 * Real.log (radical (a ^ n - 1) : ℝ) ≤
      Real.log (sqfreePart (a ^ n - 1) : ℝ) + (n : ℝ) * Real.log (a : ℝ) := by
    have hR : ((radical (a ^ n - 1) : ℝ) ^ 2) ≤ (sqfreePart (a ^ n - 1) : ℝ) * (a : ℝ) ^ n := by
      exact_mod_cast hrad_sq
    have h := Real.log_le_log (pow_pos hrad_m_pos 2) hR
    rw [Real.log_pow, Real.log_mul hu_pos.ne' (pow_pos ha_posR n).ne', Real.log_pow] at h
    norm_num at h
    exact h
  linarith

/-- Auxiliary binomial congruence: `(1 + k * p)^m ≡ 1 + m * k * p [MOD p^2]`. -/
lemma one_add_mul_pow_modEq_sq (k p m : ℕ) :
    (1 + k * p) ^ m ≡ 1 + m * k * p [MOD p ^ 2] := by
  induction m with
  | zero => simp [Nat.ModEq]
  | succ m ih =>
    rw [pow_succ]
    have hmul : (1 + k * p) ^ m * (1 + k * p) ≡ (1 + m * k * p) * (1 + k * p) [MOD p ^ 2] :=
      ih.mul_right (1 + k * p)
    have hexpand : (1 + m * k * p) * (1 + k * p) = 1 + (m + 1) * k * p + m * k ^ 2 * p ^ 2 := by
      ring
    have hdrop : 1 + (m + 1) * k * p + m * k ^ 2 * p ^ 2 ≡ 1 + (m + 1) * k * p [MOD p ^ 2] := by
      rw [Nat.modEq_iff_dvd]
      refine ⟨-(m * k ^ 2 : ℤ), ?_⟩
      push_cast
      ring
    exact hmul.trans (hexpand ▸ hdrop)

/-- Divisibility of `a^d - 1` into `a^n - 1` whenever `d ∣ n` and `1 ≤ a`. -/
lemma pow_sub_one_dvd_pow_sub_one {a d n : ℕ} (ha : 1 ≤ a) (hdn : d ∣ n) :
    a ^ d - 1 ∣ a ^ n - 1 := by
  rcases hdn with ⟨q, rfl⟩
  rw [pow_mul]
  have h1 : (1 : ℕ) ≤ a ^ d := one_le_pow₀ ha
  have hZ : ((a ^ d : ℤ) - 1) ∣ ((a ^ d : ℤ) ^ q - 1) := by
    simpa using sub_dvd_pow_sub_pow (a ^ d : ℤ) 1 q
  rcases hZ with ⟨t, ht⟩
  have hnat : ((a ^ d - 1 : ℕ) : ℤ) ∣ (((a ^ d) ^ q - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub h1, Nat.cast_sub (one_le_pow₀ h1)]
    simpa using ⟨t, ht⟩
  exact Int.natCast_dvd_natCast.mp hnat

/-- **Lemma 6.2 (Silverman's Wieferich Criterion Trap)**:
Every prime `p` dividing `sqfreePart (a^n - 1)` (`a ≥ 2`, `n ≥ 1`) is a **non-Wieferich prime**
in base `a` (`p ∤ a` and `p² ∤ a^(p - 1) - 1`). -/
theorem isNonWieferich_of_mem_sqfreePrimeFactors {a n p : ℕ}
    (ha : 2 ≤ a) (hn : 1 ≤ n) (hp_mem : p ∈ sqfreePrimeFactors (a ^ n - 1)) :
    IsNonWieferich a p := by
  have hpf := Finset.mem_filter.mp hp_mem
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpf.1
  have hpdvd : p ∣ a ^ n - 1 := Nat.dvd_of_mem_primeFactors hpf.1
  have hpnsq : ¬ p ^ 2 ∣ a ^ n - 1 := hpf.2
  have hpna : ¬ p ∣ a := by
    intro hpa
    have hpan : p ∣ a ^ n := dvd_trans hpa (dvd_pow_self a (by omega))
    have han1 : 1 ≤ a ^ n := one_le_pow₀ (by omega)
    have hp1 : p ∣ 1 := by
      have h := (Nat.dvd_add_right hpdvd).mp (by rwa [Nat.sub_add_cancel han1])
      exact h
    exact hp.not_dvd_one hp1
  refine ⟨hp, hpna, fun hWief => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  let aZ : ZMod p := (a : ZMod p)
  have haZ_ne : aZ ≠ 0 := by
    intro h0
    exact hpna ((ZMod.natCast_eq_zero_iff a p).mp h0)
  let d : ℕ := orderOf aZ
  have haZ_flt : aZ ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one haZ_ne
  have haZ_n : aZ ^ n = 1 := by
    have hsub : (a ^ n - 1 : ℕ) ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpdvd
    have hmod : a ^ n ≡ 1 [MOD p] := by
      have han1 : 1 ≤ a ^ n := one_le_pow₀ (by omega)
      have h := hsub.add_right 1
      rwa [Nat.sub_add_cancel han1, zero_add] at h
    have hZ : ((a ^ n : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    simpa [aZ] using hZ
  have hd_dvd_pm1 : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one haZ_flt
  have hd_dvd_n : d ∣ n := orderOf_dvd_of_pow_eq_one haZ_n
  have hp_ge2 : 2 ≤ p := hp.two_le
  have hd_pos : 1 ≤ d := by
    have hpm1_pos : 0 < p - 1 := by omega
    exact Nat.pos_of_dvd_of_pos hd_dvd_pm1 hpm1_pos
  have haZ_d : aZ ^ d = 1 := pow_orderOf_eq_one aZ
  have hp_dvd_ad : p ∣ a ^ d - 1 := by
    have hZ : ((a ^ d : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [Nat.cast_pow, Nat.cast_one]
      exact haZ_d
    have hmod : a ^ d ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hZ
    have had1 : 1 ≤ a ^ d := one_le_pow₀ (by omega)
    have hZ' : (p : ℤ) ∣ ((a ^ d : ℤ) - 1) := by
      have := Nat.ModEq.dvd hmod.symm
      simpa using this
    have hnat : ((p : ℕ) : ℤ) ∣ ((a ^ d - 1 : ℕ) : ℤ) := by
      rwa [Nat.cast_sub had1, Nat.cast_one]
    exact Int.natCast_dvd_natCast.mp hnat
  let k : ℕ := (a ^ d - 1) / p
  have had_eq : a ^ d = 1 + k * p := by
    have had1 : 1 ≤ a ^ d := one_le_pow₀ (by omega)
    have hkp : k * p = a ^ d - 1 := Nat.div_mul_cancel hp_dvd_ad
    omega
  let m : ℕ := (p - 1) / d
  have hdm : d * m = p - 1 := Nat.mul_div_cancel' hd_dvd_pm1
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm' : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [hm', mul_zero] at hdm
    omega
  have hm_lt_p : m < p := by
    have : m ≤ p - 1 := by
      calc m = 1 * m := (one_mul m).symm
        _ ≤ d * m := Nat.mul_le_mul_right m hd_pos
        _ = p - 1 := hdm
    omega
  have hpnm : ¬ p ∣ m := Nat.not_dvd_of_pos_of_lt hm_pos hm_lt_p
  have hpow_eq : a ^ (p - 1) = (1 + k * p) ^ m := by
    rw [← hdm, pow_mul, had_eq]
  have hcong1 : (1 + k * p) ^ m ≡ 1 [MOD p ^ 2] := by
    rw [← hpow_eq]
    have hap1 : 1 ≤ a ^ (p - 1) := one_le_pow₀ (by omega)
    have h := (Nat.modEq_zero_iff_dvd.mpr hWief).add_right 1
    rwa [Nat.sub_add_cancel hap1, zero_add] at h
  have hcong2 : 1 + m * k * p ≡ 1 [MOD p ^ 2] :=
    (one_add_mul_pow_modEq_sq k p m).symm.trans hcong1
  have hpsq_mkp : p ^ 2 ∣ m * k * p := by
    have hZ := Nat.ModEq.dvd hcong2.symm
    have hsub : ((1 + m * k * p : ℕ) : ℤ) - (1 : ℕ) = ((m * k * p : ℕ) : ℤ) := by
      push_cast; ring
    rw [hsub] at hZ
    exact Int.natCast_dvd_natCast.mp hZ
  have hp_mk : p ∣ m * k := by
    rw [sq] at hpsq_mkp
    exact (mul_dvd_mul_iff_right hp.ne_zero).mp (by simpa [mul_assoc] using hpsq_mkp)
  have hpk : p ∣ k := (hp.dvd_mul.mp hp_mk).resolve_left hpnm
  have hpsq_ad : p ^ 2 ∣ a ^ d - 1 := by
    have hkp : a ^ d - 1 = k * p := by omega
    rw [hkp, sq]
    exact mul_dvd_mul_right hpk p
  exact hpnsq (dvd_trans hpsq_ad (pow_sub_one_dvd_pow_sub_one (by omega) hd_dvd_n))

/-- Count of multiples of `d ≥ 1` in `[1, N]` is at most `N / d`. -/
lemma card_multiples_Icc_le (N d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 N).filter (fun n => d ∣ n)).card ≤ N / d := by
  have hmap : ((Finset.Icc 1 N).filter (fun n => d ∣ n)).image (fun n => n / d) ⊆
      Finset.Icc 1 (N / d) := by
    intro q hq
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hq
    have hn' := Finset.mem_filter.mp hn
    have hn_icc := Finset.mem_Icc.mp hn'.1
    have hq_pos : 1 ≤ n / d := by
      rcases hn'.2 with ⟨k, rfl⟩
      have hk : 1 ≤ k := by
        by_contra hk0
        have hk' : k = 0 := Nat.eq_zero_of_not_pos hk0
        rw [hk', mul_zero] at hn_icc
        omega
      rwa [Nat.mul_div_cancel_left k (by omega)]
    exact Finset.mem_Icc.mpr ⟨hq_pos, Nat.div_le_div_right hn_icc.2⟩
  have hinj : Set.InjOn (fun n => n / d) ↑((Finset.Icc 1 N).filter (fun n => d ∣ n)) := by
    intro n₁ hn₁ n₂ hn₂ heq
    dsimp only at heq
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hn₁)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hn₂)).2
    have hm1 : n₁ / d * d = n₁ := Nat.div_mul_cancel h1
    have hm2 : n₂ / d * d = n₂ := Nat.div_mul_cancel h2
    rw [← hm1, ← hm2, heq]
  calc
    ((Finset.Icc 1 N).filter (fun n => d ∣ n)).card
        = (((Finset.Icc 1 N).filter (fun n => d ∣ n)).image (fun n => n / d)).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 (N / d)).card := Finset.card_le_card hmap
    _ = N / d := by simp

/-- **Lemma 6.3 (Multiplicative-Order Double-Counting Bound)**:
For every prime `p` with `p ∤ a` (`a ≥ 2`) and every `N : ℕ`,
`#{1 ≤ n ≤ N : p ∈ sqfreePrimeFactors (a^n - 1)} · log p ≤ N · log a`. -/
lemma prime_sqfree_occurrences_mul_log_le {a N p : ℕ} (ha : 2 ≤ a) (hp : p.Prime)
    (hpna : ¬ p ∣ a) :
    (((Finset.Icc 1 N).filter (fun n => p ∈ sqfreePrimeFactors (a ^ n - 1))).card : ℝ) *
        Real.log (p : ℝ) ≤
      (N : ℝ) * Real.log (a : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  let aZ : ZMod p := (a : ZMod p)
  have haZ_ne : aZ ≠ 0 := fun h0 => hpna ((ZMod.natCast_eq_zero_iff a p).mp h0)
  let d : ℕ := orderOf aZ
  have hd_dvd_pm1 : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one haZ_ne)
  have hp_ge2 : 2 ≤ p := hp.two_le
  have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd_pm1 (by omega)
  -- Every n with p ∈ sqfreePrimeFactors (a^n - 1) satisfies d ∣ n
  have hsub : (Finset.Icc 1 N).filter (fun n => p ∈ sqfreePrimeFactors (a ^ n - 1)) ⊆
      (Finset.Icc 1 N).filter (fun n => d ∣ n) := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hpdvd : p ∣ a ^ n - 1 :=
      Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hn'.2).1
    have han1 : 1 ≤ a ^ n := one_le_pow₀ (by omega)
    have hmod : a ^ n ≡ 1 [MOD p] := by
      have h := (Nat.modEq_zero_iff_dvd.mpr hpdvd).add_right 1
      rwa [Nat.sub_add_cancel han1, zero_add] at h
    have hZ : aZ ^ n = 1 := by
      have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
      simpa [aZ] using this
    exact Finset.mem_filter.mpr ⟨hn'.1, orderOf_dvd_of_pow_eq_one hZ⟩
  have hcard_le : ((Finset.Icc 1 N).filter (fun n => p ∈ sqfreePrimeFactors (a ^ n - 1))).card ≤
      N / d := le_trans (Finset.card_le_card hsub) (card_multiples_Icc_le N d hd_pos)
  -- p ∣ a^d - 1 > 0 implies p ≤ a^d, hence log p ≤ d * log a
  have hp_dvd_ad : p ∣ a ^ d - 1 := by
    have hZ : ((a ^ d : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [Nat.cast_pow, Nat.cast_one]
      exact pow_orderOf_eq_one aZ
    have hmod : a ^ d ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hZ
    have had1 : 1 ≤ a ^ d := one_le_pow₀ (by omega)
    have hZ' : ((p : ℕ) : ℤ) ∣ ((a ^ d - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub had1, Nat.cast_one]
      simpa using Nat.ModEq.dvd hmod.symm
    exact Int.natCast_dvd_natCast.mp hZ'
  have had_pos : 0 < a ^ d - 1 := by
    have : 2 ≤ a ^ d := le_trans ha (Nat.le_self_pow (by omega) a)
    omega
  have hp_le_ad : p ≤ a ^ d := le_trans (Nat.le_of_dvd had_pos hp_dvd_ad) (Nat.sub_le _ _)
  have hp_posR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hlogp_le : Real.log (p : ℝ) ≤ (d : ℝ) * Real.log (a : ℝ) := by
    have hR : (p : ℝ) ≤ (a : ℝ) ^ d := by exact_mod_cast hp_le_ad
    have h := Real.log_le_log hp_posR hR
    rwa [Real.log_pow] at h
  have hlogp_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv_le : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hd_posR]
    exact_mod_cast Nat.div_mul_le_self N d
  have hcardR : (((Finset.Icc 1 N).filter
      (fun n => p ∈ sqfreePrimeFactors (a ^ n - 1))).card : ℝ) ≤ (N : ℝ) / (d : ℝ) :=
    le_trans (by exact_mod_cast hcard_le) hdiv_le
  calc
    (((Finset.Icc 1 N).filter (fun n => p ∈ sqfreePrimeFactors (a ^ n - 1))).card : ℝ) *
        Real.log (p : ℝ)
        ≤ ((N : ℝ) / (d : ℝ)) * ((d : ℝ) * Real.log (a : ℝ)) :=
          mul_le_mul hcardR hlogp_le hlogp_nonneg (by positivity)
    _ = (N : ℝ) * Real.log (a : ℝ) := by field_simp [hd_posR.ne']

/-- **Headline Theorem 6.4 (Silverman's Effective Quantitative Non-Wieferich Primes Theorem)**:
Conditional **ONLY** on `ATGTheoremA`, for EVERY integer base `a ≥ 2`, there is an
**explicit effective `X₀`** such that for every `X ≥ X₀`,
`#{p ≤ X prime : p ∤ a ∧ a^(p-1) ≢ 1 (mod p²)} ≥ (1 / (4 · log a)) · log X`. -/
theorem nonWieferich_count_ge_c_log (hA : ATGTheoremA) {a : ℕ} (ha : 2 ≤ a) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (1 / (4 * Real.log (a : ℝ))) * Real.log (X : ℝ) ≤ (nonWieferichCount a X : ℝ) := by
  have ha_gt1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 1 < a)
  have hloga_pos : 0 < Real.log (a : ℝ) := Real.log_pos ha_gt1
  set C_a : ℝ := (8 / 5 : ℝ) * Real.log (hA.K (1 / 4)) + 2 * Real.log (a : ℝ)
  set N₀ : ℕ := max 1 ⌈max 0 (20 * (C_a / Real.log (a : ℝ) + 3 / 10))⌉₊
  refine ⟨a ^ (N₀ + 1), fun X hX => ?_⟩
  have hX_ge2 : 2 ≤ X := by
    have h1 : a ≤ a ^ (N₀ + 1) := Nat.le_self_pow (by omega) a
    omega
  have hX_posR : (0 : ℝ) < (X : ℝ) := by positivity
  set N : ℕ := ⌊Real.log (X : ℝ) / Real.log (a : ℝ)⌋₊
  have hN_ge : N₀ + 1 ≤ N := by
    have hlogX : ((N₀ + 1 : ℕ) : ℝ) * Real.log (a : ℝ) ≤ Real.log (X : ℝ) := by
      have hR : (a : ℝ) ^ (N₀ + 1) ≤ (X : ℝ) := by exact_mod_cast hX
      have h := Real.log_le_log (by positivity) hR
      rwa [Real.log_pow] at h
    have hdiv : ((N₀ + 1 : ℕ) : ℝ) ≤ Real.log (X : ℝ) / Real.log (a : ℝ) :=
      (le_div_iff₀ hloga_pos).mpr hlogX
    exact Nat.le_floor hdiv
  have hN_pos : 1 ≤ N := by have : 1 ≤ N₀ := le_max_left 1 _; omega
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have haN_le_X : a ^ N ≤ X := by
    have hfloor : (N : ℝ) ≤ Real.log (X : ℝ) / Real.log (a : ℝ) :=
      Nat.floor_le (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))) hloga_pos.le)
    have hmul : (N : ℝ) * Real.log (a : ℝ) ≤ Real.log (X : ℝ) :=
      (le_div_iff₀ hloga_pos).mp hfloor
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_log hX_posR, ← Real.log_pow, Real.exp_log (by positivity)] at hexp
    exact_mod_cast hexp
  -- Step 1: Lower bound ∑_{n=1}^N log(sqfreePart(a^n - 1))
  have hlhs_lower :
      (3 / 10 : ℝ) * (N : ℝ) ^ 2 * Real.log (a : ℝ) - C_a * (N : ℝ) ≤
        ∑ n ∈ Finset.Icc 1 N, Real.log (sqfreePart (a ^ n - 1) : ℝ) := by
    have hterm : ∀ n ∈ Finset.Icc 1 N,
        (3 / 5 : ℝ) * (n : ℝ) * Real.log (a : ℝ) - C_a ≤
          Real.log (sqfreePart (a ^ n - 1) : ℝ) := fun n hn =>
      sqfreePart_pow_sub_one_lower_bound hA ha (Finset.mem_Icc.mp hn).1
    have hsum_le := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib] at hsum_le
    have hconst : ∑ _n ∈ Finset.Icc 1 N, C_a = C_a * (N : ℝ) := by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
    have hlin : ∑ n ∈ Finset.Icc 1 N, (3 / 5 : ℝ) * (n : ℝ) * Real.log (a : ℝ) =
        (3 / 5 : ℝ) * Real.log (a : ℝ) * (∑ n ∈ Finset.Icc 1 N, (n : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    have hgauss : (N : ℝ) ^ 2 / 2 ≤ ∑ n ∈ Finset.Icc 1 N, (n : ℝ) := by
      have hnat : N * (N + 1) = 2 * ∑ n ∈ Finset.Icc 1 N, n := by
        have hrange : ∑ n ∈ Finset.Icc 1 N, n = ∑ n ∈ Finset.range (N + 1), n := by
          have : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
            ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [this, Finset.sum_insert (by simp)]
          simp
        rw [hrange]
        have := Finset.sum_range_id_mul_two (N + 1)
        simp only [Nat.add_sub_cancel] at this
        linarith
      have hR : ((N * (N + 1) : ℕ) : ℝ) = ((2 * ∑ n ∈ Finset.Icc 1 N, n : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hR
      nlinarith
    rw [hconst, hlin] at hsum_le
    nlinarith
  -- Step 2: Upper bound ∑_{n=1}^N log(sqfreePart(a^n - 1)) via double counting
  have hlog_sqfree : ∀ n ∈ Finset.Icc 1 N,
      Real.log (sqfreePart (a ^ n - 1) : ℝ) =
        ∑ p ∈ sqfreePrimeFactors (a ^ n - 1), Real.log (p : ℝ) := by
    intro n _
    unfold sqfreePart
    rw [Nat.cast_prod, Real.log_prod]
    · rfl
    · intro p hp
      exact Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero
  have hsub_W : ∀ n ∈ Finset.Icc 1 N,
      sqfreePrimeFactors (a ^ n - 1) ⊆ nonWieferichSet a X := by
    intro n hn p hp
    have hn_icc := Finset.mem_Icc.mp hn
    have hnw := isNonWieferich_of_mem_sqfreePrimeFactors ha hn_icc.1 hp
    have hpdvd : p ∣ a ^ n - 1 := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have han_ge2 : 2 ≤ a ^ n := le_trans ha (Nat.le_self_pow (by omega) a)
    have hp_le_X : p ≤ X := by
      have hp_le_an : p ≤ a ^ n - 1 := Nat.le_of_dvd (by omega) hpdvd
      have han_le_aN : a ^ n ≤ a ^ N := Nat.pow_le_pow_right (by omega) hn_icc.2
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hnw.1.two_le, hp_le_X⟩, hnw⟩
  have hrhs_upper :
      ∑ n ∈ Finset.Icc 1 N, Real.log (sqfreePart (a ^ n - 1) : ℝ) ≤
        (nonWieferichCount a X : ℝ) * ((N : ℝ) * Real.log (a : ℝ)) := by
    calc
      ∑ n ∈ Finset.Icc 1 N, Real.log (sqfreePart (a ^ n - 1) : ℝ)
          = ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ sqfreePrimeFactors (a ^ n - 1), Real.log (p : ℝ) :=
            Finset.sum_congr rfl hlog_sqfree
      _ = ∑ n ∈ Finset.Icc 1 N,
            ∑ p ∈ nonWieferichSet a X,
              if p ∈ sqfreePrimeFactors (a ^ n - 1) then Real.log (p : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun n hn => ?_
            rw [← Finset.sum_filter]
            congr 1
            ext p
            simp only [Finset.mem_filter]
            exact ⟨fun hp => ⟨hsub_W n hn hp, hp⟩, fun h => h.2⟩
      _ = ∑ p ∈ nonWieferichSet a X,
            ∑ n ∈ Finset.Icc 1 N,
              if p ∈ sqfreePrimeFactors (a ^ n - 1) then Real.log (p : ℝ) else 0 :=
            Finset.sum_comm
      _ = ∑ p ∈ nonWieferichSet a X,
            (((Finset.Icc 1 N).filter (fun n => p ∈ sqfreePrimeFactors (a ^ n - 1))).card : ℝ) *
              Real.log (p : ℝ) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ _p ∈ nonWieferichSet a X, (N : ℝ) * Real.log (a : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hnw := (Finset.mem_filter.mp hp).2
            exact prime_sqfree_occurrences_mul_log_le ha hnw.1 hnw.2.1
      _ = (nonWieferichCount a X : ℝ) * ((N : ℝ) * Real.log (a : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; rfl
  -- Step 3: Divide by N * log a > 0 and compare with log X / (4 * log a)
  have hNloga_pos : 0 < (N : ℝ) * Real.log (a : ℝ) := mul_pos hN_posR hloga_pos
  have hcombined : (3 / 10 : ℝ) * (N : ℝ) ^ 2 * Real.log (a : ℝ) - C_a * (N : ℝ) ≤
      (nonWieferichCount a X : ℝ) * ((N : ℝ) * Real.log (a : ℝ)) :=
    le_trans hlhs_lower hrhs_upper
  have hcount_ge_N : (3 / 10 : ℝ) * (N : ℝ) - C_a / Real.log (a : ℝ) ≤
      (nonWieferichCount a X : ℝ) := by
    have h1 : ((3 / 10 : ℝ) * (N : ℝ) - C_a / Real.log (a : ℝ)) * ((N : ℝ) * Real.log (a : ℝ)) =
        (3 / 10 : ℝ) * (N : ℝ) ^ 2 * Real.log (a : ℝ) - C_a * (N : ℝ) := by
      field_simp [hloga_pos.ne']
    rw [← h1] at hcombined
    exact le_of_mul_le_mul_right hcombined hNloga_pos
  have hlt_floor : Real.log (X : ℝ) / Real.log (a : ℝ) - 1 < (N : ℝ) := by
    have := Nat.lt_floor_add_one (Real.log (X : ℝ) / Real.log (a : ℝ))
    linarith
  have hratio_ge : (N₀ : ℝ) ≤ Real.log (X : ℝ) / Real.log (a : ℝ) := by
    have h1 : (N₀ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN_ge
    have h2 : (N : ℝ) ≤ Real.log (X : ℝ) / Real.log (a : ℝ) :=
      Nat.floor_le (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))) hloga_pos.le)
    linarith
  have hN0_ge : 20 * (C_a / Real.log (a : ℝ) + 3 / 10) ≤ (N₀ : ℝ) := by
    have h1 : max 0 (20 * (C_a / Real.log (a : ℝ) + 3 / 10)) ≤
        (⌈max 0 (20 * (C_a / Real.log (a : ℝ) + 3 / 10))⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈max 0 (20 * (C_a / Real.log (a : ℝ) + 3 / 10))⌉₊ : ℝ) ≤ (N₀ : ℝ) := by
      exact_mod_cast le_max_right 1 _
    linarith [le_max_right 0 (20 * (C_a / Real.log (a : ℝ) + 3 / 10))]
  have hlhs_eq : (1 / (4 * Real.log (a : ℝ))) * Real.log (X : ℝ) =
      (1 / 4 : ℝ) * (Real.log (X : ℝ) / Real.log (a : ℝ)) := by ring
  rw [hlhs_eq]
  linarith

/-- **Corollary 6.5 (Infinitude of Non-Wieferich Primes in Every Base `a ≥ 2`)**:
Conditional **ONLY** on `ATGTheoremA`, for every base `a ≥ 2`, there are infinitely many
primes `p` with `p ∤ a` and `a^(p - 1) ≢ 1 (mod p²)`. -/
theorem nonWieferich_primes_infinite (hA : ATGTheoremA) {a : ℕ} (ha : 2 ≤ a) :
    {p : ℕ | IsNonWieferich a p}.Infinite := by
  obtain ⟨X₀, hX₀⟩ := nonWieferich_count_ge_c_log hA ha
  have ha_gt1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 1 < a)
  have hloga_pos : 0 < Real.log (a : ℝ) := Real.log_pos ha_gt1
  intro hfin
  set M : ℕ := hfin.toFinset.card
  set X : ℕ := max X₀ (⌈Real.exp ((4 * Real.log (a : ℝ)) * ((M : ℝ) + 1))⌉₊ + 1)
  have hcount := hX₀ X (le_max_left _ _)
  have hX_gt : Real.exp ((4 * Real.log (a : ℝ)) * ((M : ℝ) + 1)) < (X : ℝ) := by
    have h1 : Real.exp ((4 * Real.log (a : ℝ)) * ((M : ℝ) + 1)) ≤
        (⌈Real.exp ((4 * Real.log (a : ℝ)) * ((M : ℝ) + 1))⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈Real.exp ((4 * Real.log (a : ℝ)) * ((M : ℝ) + 1))⌉₊ + 1 : ℕ) : ℝ) ≤ (X : ℝ) :=
      Nat.cast_le.mpr (le_max_right X₀ _)
    push_cast at h2
    linarith
  have hlogX_gt : (4 * Real.log (a : ℝ)) * ((M : ℝ) + 1) < Real.log (X : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos _) hX_gt
    rwa [Real.log_exp] at this
  have hsub : nonWieferichSet a X ⊆ hfin.toFinset := by
    intro p hp
    exact hfin.mem_toFinset.mpr (Finset.mem_filter.mp hp).2
  have hcard_le : (nonWieferichCount a X : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hgt_M : (M : ℝ) + 1 < (1 / (4 * Real.log (a : ℝ))) * Real.log (X : ℝ) := by
    have hpos : 0 < 4 * Real.log (a : ℝ) := by positivity
    have := mul_lt_mul_of_pos_left hlogX_gt (one_div_pos.mpr hpos)
    have hcancel : (1 / (4 * Real.log (a : ℝ))) * ((4 * Real.log (a : ℝ)) * ((M : ℝ) + 1)) =
        (M : ℝ) + 1 := by field_simp [hpos.ne']
    linarith
  linarith

/-! ## Part B: Effective Pillai's Conjecture Directly from `ATGTheoremA` -/

/-- Auxiliary: one-sided Pillai bound when `b^y + k = a^x` (`k ≥ 1`, `a, b ≥ 2`, `x, y ≥ 2`,
`(x, y) ≠ (2, 2)`). -/
lemma pillai_one_sided_bound (hA : ATGTheoremA) {k a b x y : ℕ}
    (hk : 1 ≤ k) (ha : 2 ≤ a) (hb : 2 ≤ b) (hx : 2 ≤ x) (hy : 2 ≤ y)
    (hxy : x ≠ 2 ∨ y ≠ 2) (heq : b ^ y + k = a ^ x) :
    (a ^ x : ℝ) ≤ (max 1 (hA.K (1 / 10)) * (k : ℝ) ^ (3 : ℕ)) ^ (12 : ℕ) := by
  let g : ℕ := Nat.gcd (b ^ y) k
  have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero (by
    intro h0; have := Nat.gcd_eq_zero_iff.mp h0; omega)
  have hg_le_k : g ≤ k := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
  have hg_dvd_by : g ∣ b ^ y := Nat.gcd_dvd_left _ _
  have hg_dvd_k : g ∣ k := Nat.gcd_dvd_right _ _
  have hg_dvd_ax : g ∣ a ^ x := heq ▸ Nat.dvd_add hg_dvd_by hg_dvd_k
  let A := b ^ y / g
  let B := k / g
  let C := a ^ x / g
  have hA_pos : 0 < A := Nat.div_pos (Nat.le_of_dvd (by positivity) hg_dvd_by) hg_pos
  have hB_pos : 0 < B := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd_k) hg_pos
  have hsum : A + B = C := by
    dsimp only [A, B, C]
    rw [← Nat.add_div_of_dvd_right hg_dvd_by, heq]
  have hcop : Nat.Coprime A B :=
    Nat.coprime_div_gcd_div_gcd hg_pos
  have habc := hA.bound (1 / 10) (by norm_num) A B C hA_pos hB_pos hsum hcop
  have hK_pos : 0 < hA.K (1 / 10) := hA.K_pos (1 / 10) (by norm_num)
  have hK1_ge1 : 1 ≤ max 1 (hA.K (1 / 10)) := le_max_left 1 _
  have hK_le : hA.K (1 / 10) ≤ max 1 (hA.K (1 / 10)) := le_max_right 1 _
  -- Bound radical(A * B * C) ≤ b * k * a
  have hrad_le : radical (A * B * C) ≤ a * b * k := by
    have hA_le : radical A ≤ b := by
      have hdvd : A ∣ b ^ y := Nat.div_dvd_of_dvd hg_dvd_by
      have h1 : radical A ≤ radical (b ^ y) := by
        unfold radical
        exact Nat.le_of_dvd (radical_pos _) (Finset.prod_dvd_prod_of_subset _ _ _
          (Nat.primeFactors_mono hdvd (by positivity)))
      exact le_trans h1 (radical_pow_le b y (by omega))
    have hB_le : radical B ≤ k :=
      le_trans (radical_le_self hB_pos) (Nat.div_le_self k g)
    have hC_le : radical C ≤ a := by
      have hdvd : C ∣ a ^ x := Nat.div_dvd_of_dvd hg_dvd_ax
      have h1 : radical C ≤ radical (a ^ x) := by
        unfold radical
        exact Nat.le_of_dvd (radical_pos _) (Finset.prod_dvd_prod_of_subset _ _ _
          (Nat.primeFactors_mono hdvd (by positivity)))
      exact le_trans h1 (radical_pow_le a x (by omega))
    calc
      radical (A * B * C) ≤ radical (A * B) * radical C := radical_mul_le _ _
      _ ≤ (radical A * radical B) * radical C := Nat.mul_le_mul_right _ (radical_mul_le _ _)
      _ ≤ (b * k) * a := Nat.mul_le_mul (Nat.mul_le_mul hA_le hB_le) hC_le
      _ = a * b * k := by ring
  -- Take logarithms!
  have hax_posR : (0 : ℝ) < (a ^ x : ℝ) := by positivity
  have hby_posR : (0 : ℝ) < (b ^ y : ℝ) := by positivity
  have hC_posR : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr (by omega)
  have hg_posR : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos
  have ha_posR : (0 : ℝ) < (a : ℝ) := by positivity
  have hb_posR : (0 : ℝ) < (b : ℝ) := by positivity
  have hk_posR : (0 : ℝ) < (k : ℝ) := by positivity
  have hrad_posR : (0 : ℝ) < (radical (A * B * C) : ℝ) := Nat.cast_pos.mpr (radical_pos _)
  have hax_eq : (a ^ x : ℝ) = (g : ℝ) * (C : ℝ) := by
    have : g * C = a ^ x := Nat.mul_div_cancel' hg_dvd_ax
    exact_mod_cast this.symm
  have hlogC := Real.log_le_log hC_posR habc
  rw [Real.log_mul hK_pos.ne' (Real.rpow_pos_of_pos hrad_posR _).ne',
    Real.log_rpow hrad_posR] at hlogC
  have hlog_rad : Real.log (radical (A * B * C) : ℝ) ≤
      Real.log (a : ℝ) + Real.log (b : ℝ) + Real.log (k : ℝ) := by
    have hR : (radical (A * B * C) : ℝ) ≤ (a : ℝ) * (b : ℝ) * (k : ℝ) := by exact_mod_cast hrad_le
    have h := Real.log_le_log hrad_posR hR
    rw [Real.log_mul (mul_pos ha_posR hb_posR).ne' hk_posR.ne',
      Real.log_mul ha_posR.ne' hb_posR.ne'] at h
    exact h
  have hlog_g : Real.log (g : ℝ) ≤ Real.log (k : ℝ) :=
    Real.log_le_log hg_posR (by exact_mod_cast hg_le_k)
  have hlog_ax : Real.log (a ^ x : ℝ) = Real.log (g : ℝ) + Real.log (C : ℝ) := by
    rw [hax_eq, Real.log_mul hg_posR.ne' hC_posR.ne']
  have hlog_a : Real.log (a : ℝ) = Real.log (a ^ x : ℝ) / (x : ℝ) := by
    rw [Real.log_pow]
    have hxR : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hxR]
  have hlog_b : Real.log (b : ℝ) ≤ Real.log (a ^ x : ℝ) / (y : ℝ) := by
    have hby_le : (b ^ y : ℝ) ≤ (a ^ x : ℝ) := by exact_mod_cast (by omega : b ^ y ≤ a ^ x)
    have h1 := Real.log_le_log hby_posR hby_le
    rw [Real.log_pow] at h1
    have hyR : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (le_div_iff₀' hyR).mpr h1
  -- Crucial exponent gap: 1/x + 1/y ≤ 5/6 since x, y ≥ 2 and (x, y) ≠ (2, 2)
  have hinv_sum : (1 : ℝ) / (x : ℝ) + (1 : ℝ) / (y : ℝ) ≤ 5 / 6 := by
    have hxR : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (by omega)
    have hyR : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
    rcases hxy with hx3 | hy3
    · have hx_ge3 : (3 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 3 ≤ x)
      have hy_ge2 : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
      have h1 : (1 : ℝ) / (x : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hx_ge3
      have h2 : (1 : ℝ) / (y : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hy_ge2
      linarith
    · have hx_ge2 : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      have hy_ge3 : (3 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 3 ≤ y)
      have h1 : (1 : ℝ) / (x : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hx_ge2
      have h2 : (1 : ℝ) / (y : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hy_ge3
      linarith
  have hlog_ax_nonneg : 0 ≤ Real.log (a ^ x : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by have : 1 ≤ a ^ x := one_le_pow₀ (by omega); exact this))
  have hlog_ab : Real.log (a : ℝ) + Real.log (b : ℝ) ≤ (5 / 6 : ℝ) * Real.log (a ^ x : ℝ) := by
    have hsum_ab : Real.log (a : ℝ) + Real.log (b : ℝ) ≤
        ((1 : ℝ) / (x : ℝ) + (1 : ℝ) / (y : ℝ)) * Real.log (a ^ x : ℝ) := by
      have : ((1 : ℝ) / (x : ℝ) + (1 : ℝ) / (y : ℝ)) * Real.log (a ^ x : ℝ) =
          Real.log (a ^ x : ℝ) / (x : ℝ) + Real.log (a ^ x : ℝ) / (y : ℝ) := by ring
      linarith
    exact le_trans hsum_ab (mul_le_mul_of_nonneg_right hinv_sum hlog_ax_nonneg)
  have hlogK_le : Real.log (hA.K (1 / 10)) ≤ Real.log (max 1 (hA.K (1 / 10))) :=
    Real.log_le_log hK_pos hK_le
  have hlogk_nonneg : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
  -- (1 - (11/10)*(5/6)) = 1/12 > 0!
  have hlog_final : Real.log (a ^ x : ℝ) ≤
      12 * (Real.log (max 1 (hA.K (1 / 10))) + 3 * Real.log (k : ℝ)) := by
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_final
  rw [Real.exp_log hax_posR] at hexp
  have hrhs_eq : Real.exp (12 * (Real.log (max 1 (hA.K (1 / 10))) + 3 * Real.log (k : ℝ))) =
      (max 1 (hA.K (1 / 10)) * (k : ℝ) ^ (3 : ℕ)) ^ (12 : ℕ) := by
    have hpos_base : 0 < max 1 (hA.K (1 / 10)) * (k : ℝ) ^ (3 : ℕ) := by positivity
    rw [← Real.exp_log (pow_pos hpos_base 12)]
    congr 1
    rw [Real.log_pow, Real.log_mul (by linarith) (pow_pos hk_posR 3).ne', Real.log_pow]
    norm_num
  rwa [hrhs_eq] at hexp

/-- **Headline Theorem 6.6 (Effective Pillai's Conjecture — Uniform Power Bound)**:
Conditional **ONLY** on `ATGTheoremA`, for EVERY nonzero integer `c ≠ 0`, every solution
`(a, b, x, y) ∈ ℕ⁴` with `a, b ≥ 2`, `x, y ≥ 2`, `(x, y) ≠ (2, 2)`, and `a^x - b^y = c`
satisfies `max (a^x) (b^y) ≤ (max 1 (hA.K (1/10)) * |c|^3)^12`. -/
theorem pillai_effective_bound (hA : ATGTheoremA) {c : ℤ} (hc : c ≠ 0)
    {a b x y : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hx : 2 ≤ x) (hy : 2 ≤ y)
    (hxy : x ≠ 2 ∨ y ≠ 2) (heq : (a ^ x : ℤ) - (b ^ y : ℤ) = c) :
    (max (a ^ x) (b ^ y) : ℝ) ≤
      (max 1 (hA.K (1 / 10)) * (c.natAbs : ℝ) ^ (3 : ℕ)) ^ (12 : ℕ) := by
  have hk : 1 ≤ c.natAbs := Int.natAbs_pos.mpr hc
  have heq' : ((a ^ x : ℕ) : ℤ) - ((b ^ y : ℕ) : ℤ) = c := by
    simpa [Nat.cast_pow] using heq
  by_cases hpos : 0 < c
  · have hnat : b ^ y + c.natAbs = a ^ x := by
      have hc_eq : (c.natAbs : ℤ) = c := Int.natAbs_of_nonneg hpos.le
      omega
    have hmax : max ((a : ℝ) ^ x) ((b : ℝ) ^ y) = (a : ℝ) ^ x :=
      max_eq_left (by exact_mod_cast (by omega : b ^ y ≤ a ^ x))
    rw [hmax]
    exact pillai_one_sided_bound hA hk ha hb hx hy hxy hnat
  · have hneg : c < 0 := lt_of_le_of_ne (not_lt.mp hpos) hc
    have hnat : a ^ x + c.natAbs = b ^ y := by
      have hc_eq : -(c.natAbs : ℤ) = c := by omega
      omega
    have hmax : max ((a : ℝ) ^ x) ((b : ℝ) ^ y) = (b : ℝ) ^ y :=
      max_eq_right (by exact_mod_cast (by omega : a ^ x ≤ b ^ y))
    rw [hmax]
    exact pillai_one_sided_bound hA hk hb ha hy hx hxy.symm hnat

/-- **Headline Theorem 6.7 (Effective Finiteness of Pillai's Equation `a^x - b^y = c`)**:
Conditional **ONLY** on `ATGTheoremA`, for EVERY nonzero integer `c ≠ 0`, the set of ALL
perfect-power representations `a^x - b^y = c` with `a, b ≥ 2`, `x, y ≥ 2`, `(x, y) ≠ (2, 2)`
is **finite** (`Set.Finite`). -/
theorem pillai_solutions_finite (hA : ATGTheoremA) {c : ℤ} (hc : c ≠ 0) :
    {t : ℕ × ℕ × ℕ × ℕ |
      2 ≤ t.1 ∧ 2 ≤ t.2.1 ∧ 2 ≤ t.2.2.1 ∧ 2 ≤ t.2.2.2 ∧
      (t.2.2.1 ≠ 2 ∨ t.2.2.2 ≠ 2) ∧
      ((t.1 ^ t.2.2.1 : ℕ) : ℤ) - ((t.2.1 ^ t.2.2.2 : ℕ) : ℤ) = c}.Finite := by
  set B : ℕ := ⌈(max 1 (hA.K (1 / 10)) * (c.natAbs : ℝ) ^ (3 : ℕ)) ^ (12 : ℕ)⌉₊
  have hsub : {t : ℕ × ℕ × ℕ × ℕ |
      2 ≤ t.1 ∧ 2 ≤ t.2.1 ∧ 2 ≤ t.2.2.1 ∧ 2 ≤ t.2.2.2 ∧
      (t.2.2.1 ≠ 2 ∨ t.2.2.2 ≠ 2) ∧
      ((t.1 ^ t.2.2.1 : ℕ) : ℤ) - ((t.2.1 ^ t.2.2.2 : ℕ) : ℤ) = c} ⊆
      ↑((Finset.Icc 2 B) ×ˢ ((Finset.Icc 2 B) ×ˢ ((Finset.Icc 2 B) ×ˢ (Finset.Icc 2 B)))) := by
    rintro ⟨a, b, x, y⟩ ⟨ha, hb, hx, hy, hxy, heq⟩
    dsimp only at ha hb hx hy hxy heq
    have hbd := pillai_effective_bound hA hc ha hb hx hy hxy (by simpa [Nat.cast_pow] using heq)
    have hmax_le : max (a ^ x) (b ^ y) ≤ B := by
      have h1 : ((max (a ^ x) (b ^ y) : ℕ) : ℝ) ≤ (B : ℝ) := by
        rw [Nat.cast_max, Nat.cast_pow, Nat.cast_pow]
        exact le_trans hbd (Nat.le_ceil _)
      exact_mod_cast h1
    have hax_le : a ^ x ≤ B := le_trans (le_max_left _ _) hmax_le
    have hby_le : b ^ y ≤ B := le_trans (le_max_right _ _) hmax_le
    have ha_le : a ≤ B := le_trans (Nat.le_self_pow (by omega) a) hax_le
    have hb_le : b ≤ B := le_trans (Nat.le_self_pow (by omega) b) hby_le
    have hx_le : x ≤ B := le_trans (Nat.lt_two_pow_self.le)
      (le_trans (Nat.pow_le_pow_left ha x) hax_le)
    have hy_le : y ≤ B := le_trans (Nat.lt_two_pow_self.le)
      (le_trans (Nat.pow_le_pow_left hb y) hby_le)
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc]
    exact ⟨⟨ha, ha_le⟩, ⟨hb, hb_le⟩, ⟨hx, hx_le⟩, ⟨hy, hy_le⟩⟩
  exact (Finset.finite_toSet _).subset hsub

end ATGBreakthroughs.Path6
