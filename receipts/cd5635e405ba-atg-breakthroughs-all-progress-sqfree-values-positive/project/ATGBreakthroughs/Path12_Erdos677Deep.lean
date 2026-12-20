import Mathlib
import ATGBreakthroughs.ATGInputs
import ATGBreakthroughs.Path10_UnconditionalATG
import ATGBreakthroughs.Path11_Erdos677ATG

/-!
# Path 12: Deep Unconditional & ATG Breakthroughs on Erdős Problem #677
# (Exact p-adic Defect Law, Uniform Window `m + 1 < 4(n + k)`, Polynomial `√(kn)` Gap Bound,
#  ATG-ERH Uniform-in-`k` Exclusion, Strict Unimodal Critical Values, and Generalized
#  Cross-Length Erdős #677 `M(n, k) = M(m, ℓ)` Non-Rationality & Effective Finiteness)

Building on `Path11_Erdos677ATG`, this module pushes Erdős Problem #677
(`M(n, k) := lcm(n + 1, ..., n + k)`) substantially deeper in FOUR directions, strictly
separating 100% unconditional theorems from ATG-conditional theorems:

## Part I — 100% UNCONDITIONAL (Zero ATG Hypotheses):
  Sharp p-adic Defect Theory, Chebyshev's LCM Bound, Uniform-in-`k` Window, and
  Polynomial `√(kn)` Gap Lower Bound
- **Theorem 12.1 (`blockDefect_factorization_eq_factorial_pair`):**
  For EVERY `n ≥ 0`, `k ≥ 1`, prime `p`, and any `i₀ ∈ {1, ..., k}` maximizing
  `v_p(n + i₀)`, the block defect `D(n, k) := ∏_{i=1}^k (n + i) / M(n, k)` satisfies
  the EXACT p-adic identity:
  `v_p(D(n, k)) = v_p((i₀ - 1)!) + v_p((k - i₀)!) = v_p((k - 1)!) - v_p(choose (k - 1) (i₀ - 1))`.
- **Theorem 12.2 (`blockCofactor_dvd_blockLcm_zero`):**
  Defining the defect co-factor `C(n, k) := (k - 1)! / D(n, k)`, we have
  `D(n, k) * C(n, k) = (k - 1)!` and `C(n, k) ∣ M(0, k - 1) = lcm(1, ..., k - 1)`.
- **Theorem 12.3 (`blockLcm_zero_le_four_pow` — Elementary Chebyshev LCM Bound):**
  For ALL `N ≥ 0`, `M(0, N) = lcm(1, ..., N) ≤ 4 ^ N` (proved cleanly via
  `M(0, 2m) ∣ M(0, m) * choose (2m) m` and `M(0, 2m+1) ∣ M(0, m+1) * choose (2m+1) m`).
- **Theorem 12.4 (`erdos677_uniform_constant_factor_exclusion`):**
  For ALL `k ≥ 1` and ALL `n < m`, `M(n, k) = M(m, k)` forces
  `(m + 1) ^ k ≤ M(0, k - 1) * (n + k) ^ k ≤ 4 ^ (k - 1) * (n + k) ^ k`, hence
  `m + 1 < 4 * (n + k)` with a UNIVERSAL constant `4` independent of `k`!
- **Theorem 12.5 (`erdos677_gap_blockLcm_dvd` & `erdos677_gap_poly_lower_bound`):**
  For ALL `k ≥ 1` and ALL disjoint collisions `M(n, k) = M(m, k)` with `d := m - n ≥ k`:
  `M(n, k) ∣ M(d - k, 2 * k - 1)` and
  `k ^ (k - 1) * (n + 1) ^ k ≤ 4 ^ (2 * k - 2) * (d + k - 1) ^ (2 * k - 1)`,
  improving Path 11's exponential fixed-gap bound to quadratic `O(d² / k)` and ruling
  out all sub-`√(k n)` gaps unconditionally across ALL `k`!
- **Theorem 12.6 (`erdos677_upper_block_prime_free`):**
  For ALL `k ≥ 1` and `m ≥ n + k`, `M(n, k) = M(m, k)` forces `(m, m + k]` to be
  completely prime-free!

## Part II — CONDITIONAL ONLY ON `ATGERH_Dirichlet`:
  Uniform-in-`k` Exclusion of the Entire Lower Regime `m + k ≪ k² / (log k)⁴`
- **Theorem 12.7 (`erdos677_erh_uniform_lower_bound` & `erdos677_erh_uniform_n_lower_bound`):**
  Combining Part I's prime-free upper block + uniform window `m + 1 < 4(n + k)` with
  `ATGERH_Dirichlet` at `q = 1, a = 1`, every disjoint collision `M(n, k) = M(m, k)`
  (`k ≥ 2`, `m ≥ n + k`) satisfies
  `k ≤ 2 * hERH.C * √(m + k) * (log(m + k + 2))²` and
  `k ≤ 2 * hERH.C * √(4 * n + 5 * k) * (log(4 * n + 5 * k + 2))²`,
  uniformly excluding the entire small/medium-`n` regime across ALL `k` simultaneously!
-/

open scoped BigOperators
open Polynomial ATGBreakthroughs ATGBreakthroughs.Path11

namespace ATGBreakthroughs.Path12

/-! ============================================================================
    PART I (100% UNCONDITIONAL — ZERO ATG HYPOTHESES):
    Exact `p`-adic Block-Defect Law, Chebyshev's LCM Bound `M(0, N) ≤ 4^N`,
    Uniform-in-`k` Window `m + 1 < 4(n + k)`, and Polynomial `√(kn)` Gap Bound
============================================================================ -/

section UnconditionalDefectAndGap

/-- Helper: `padicValNat p (n.choose k)` expressed via Legendre's formula as a sum of
`0/1` carry indicators, yielding `(n.choose k).factorization p ≤ Nat.log p n`. -/
lemma factorization_choose_eq_legendre {p n a b : ℕ} (hp : p.Prime) (ha : a ≤ n)
    (hb : Nat.log p n < b) :
    (n.choose a).factorization p =
      ∑ i ∈ Finset.Ico 1 b, (n / p ^ i - a / p ^ i - (n - a) / p ^ i) := by
  have : Fact p.Prime := ⟨hp⟩
  have hmul : n.choose a * a.factorial * (n - a).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial ha
  have hc_ne : n.choose a ≠ 0 := (Nat.choose_pos ha).ne'
  have ha_ne : a.factorial ≠ 0 := Nat.factorial_ne_zero a
  have hna_ne : (n - a).factorial ≠ 0 := Nat.factorial_ne_zero (n - a)
  have hfact_eq :
      (n.choose a).factorization p + a.factorial.factorization p + (n - a).factorial.factorization p =
        n.factorial.factorization p := by
    have h1 := congrArg (fun m => m.factorization p) hmul
    rw [Nat.factorization_mul (Nat.mul_ne_zero hc_ne ha_ne) hna_ne,
      Nat.factorization_mul hc_ne ha_ne] at h1
    simpa [Finsupp.add_apply] using h1
  have hlog_a : Nat.log p a < b := lt_of_le_of_lt (Nat.log_mono_right ha) hb
  have hlog_na : Nat.log p (n - a) < b := lt_of_le_of_lt (Nat.log_mono_right (Nat.sub_le n a)) hb
  have hfn : n.factorial.factorization p = ∑ i ∈ Finset.Ico 1 b, n / p ^ i := by
    rw [Nat.factorization_def _ hp, padicValNat_factorial hb]
  have hfa : a.factorial.factorization p = ∑ i ∈ Finset.Ico 1 b, a / p ^ i := by
    rw [Nat.factorization_def _ hp, padicValNat_factorial hlog_a]
  have hfna : (n - a).factorial.factorization p = ∑ i ∈ Finset.Ico 1 b, (n - a) / p ^ i := by
    rw [Nat.factorization_def _ hp, padicValNat_factorial hlog_na]
  have hterm_le : ∀ i ∈ Finset.Ico 1 b, a / p ^ i + (n - a) / p ^ i ≤ n / p ^ i := by
    intro i _
    have hq_pos : 0 < p ^ i := pow_pos hp.pos i
    have h1 : p ^ i * (a / p ^ i) ≤ a := Nat.mul_div_le a (p ^ i)
    have h2 : p ^ i * ((n - a) / p ^ i) ≤ n - a := Nat.mul_div_le (n - a) (p ^ i)
    have hsum : p ^ i * (a / p ^ i + (n - a) / p ^ i) ≤ n := by
      rw [mul_add]; omega
    exact (Nat.le_div_iff_mul_le hq_pos).mpr (by rw [mul_comm]; exact hsum)
  have hsum_add :
      (∑ i ∈ Finset.Ico 1 b, (n / p ^ i - a / p ^ i - (n - a) / p ^ i)) +
          (∑ i ∈ Finset.Ico 1 b, a / p ^ i) + (∑ i ∈ Finset.Ico 1 b, (n - a) / p ^ i) =
        ∑ i ∈ Finset.Ico 1 b, n / p ^ i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle := hterm_le i hi
    omega
  rw [hfn, hfa, hfna] at hfact_eq
  omega

/-- Kummer carry bound: for every prime `p` and `a ≤ n`,
`(n.choose a).factorization p ≤ Nat.log p n`. -/
lemma factorization_choose_le_log {p n a : ℕ} (hp : p.Prime) (ha : a ≤ n) :
    (n.choose a).factorization p ≤ Nat.log p n := by
  rw [factorization_choose_eq_legendre hp ha (Nat.lt_succ_self _)]
  calc
    ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), (n / p ^ i - a / p ^ i - (n - a) / p ^ i)
        ≤ ∑ _i ∈ Finset.Ico 1 (Nat.log p n + 1), 1 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hq_pos : 0 < p ^ i := pow_pos hp.pos i
          have h1 : a < p ^ i * (a / p ^ i + 1) := by
            have := Nat.div_add_mod a (p ^ i)
            have := Nat.mod_lt a hq_pos
            nlinarith
          have h2 : n - a < p ^ i * ((n - a) / p ^ i + 1) := by
            have := Nat.div_add_mod (n - a) (p ^ i)
            have := Nat.mod_lt (n - a) hq_pos
            nlinarith
          have hadd : a + (n - a) = n := Nat.add_sub_of_le ha
          have h3 : n < p ^ i * (a / p ^ i + (n - a) / p ^ i + 2) := by
            nlinarith
          have h4 : n / p ^ i < a / p ^ i + (n - a) / p ^ i + 2 :=
            (Nat.div_lt_iff_lt_mul hq_pos).mpr (by rw [mul_comm]; exact h3)
          omega
    _ = Nat.log p n := by simp

/-- Exact `p`-adic valuation of `blockLcm 0 N = lcm(1, ..., N)`:
for every prime `p` and `N ≥ 1`, `(blockLcm 0 N).factorization p = Nat.log p N`. -/
lemma factorization_blockLcm_zero {p N : ℕ} (hp : p.Prime) (hN : 1 ≤ N) :
    (blockLcm 0 N).factorization p = Nat.log p N := by
  have hM_ne : blockLcm 0 N ≠ 0 := (blockLcm_pos 0 N).ne'
  apply le_antisymm
  · -- Upper bound: `p ^ e ∣ blockLcm 0 N → p ^ e ≤ N`
    set e := (blockLcm 0 N).factorization p
    by_cases he : e = 0
    · omega
    · have hdvd : p ^ e ∣ blockLcm 0 N := Nat.ordProj_dvd (blockLcm 0 N) p
      obtain ⟨i, hi_mem, hi_dvd⟩ := (prime_pow_dvd_blockLcm_iff hp (by omega)).mp hdvd
      have hi_bounds := Finset.mem_Icc.mp hi_mem
      have hi_pos : 0 < i := by omega
      have hpe_le : p ^ e ≤ N := le_trans (Nat.le_of_dvd hi_pos hi_dvd) (by omega)
      exact Nat.le_log_of_pow_le hp.one_lt hpe_le
  · -- Lower bound: `p ^ (Nat.log p N) ∈ [1, N]`, so `p ^ (Nat.log p N) ∣ blockLcm 0 N`
    set L := Nat.log p N
    by_cases hL : L = 0
    · omega
    · have hpL_pos : 1 ≤ p ^ L := pow_pos hp.pos L
      have hpL_le : p ^ L ≤ N := Nat.pow_log_le_self p (by omega)
      have hdvd : p ^ L ∣ blockLcm 0 N :=
        (prime_pow_dvd_blockLcm_iff hp (by omega)).mpr
          ⟨p ^ L, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, dvd_refl _⟩
      exact (hp.pow_dvd_iff_le_factorization hM_ne).mp hdvd

/-- Exact `p`-adic valuation of `blockLcm n k` is always at least `Nat.log p k`
because `k` consecutive integers contain a multiple of `p ^ r` whenever `p ^ r ≤ k`. -/
lemma log_le_factorization_blockLcm (n : ℕ) {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) :
    Nat.log p k ≤ (blockLcm n k).factorization p := by
  set L := Nat.log p k
  by_cases hL : L = 0
  · omega
  · have hq_pos : 0 < p ^ L := pow_pos hp.pos L
    have hq_le : p ^ L ≤ k := Nat.pow_log_le_self p (by omega)
    -- Choose the multiple `q * (n / q + 1) ∈ [n + 1, n + k]`
    set q := p ^ L
    set m := q * (n / q + 1)
    have hm_gt : n < m := by
      have := Nat.div_add_mod n q
      have := Nat.mod_lt n hq_pos
      dsimp only [m]; nlinarith
    have hm_le : m ≤ n + k := by
      have h1 : q * (n / q) ≤ n := Nat.mul_div_le n q
      dsimp only [m]
      calc
        q * (n / q + 1) = q * (n / q) + q := by ring
        _ ≤ n + k := Nat.add_le_add h1 hq_le
    have hdvd : p ^ L ∣ blockLcm n k :=
      (prime_pow_dvd_blockLcm_iff hp (by omega)).mpr
        ⟨m, Finset.mem_Icc.mpr ⟨by omega, hm_le⟩, dvd_mul_right q _⟩
    exact (hp.pow_dvd_iff_le_factorization (blockLcm_pos n k).ne').mp hdvd

/-- **Theorem 12.1 (100% Unconditional — Exact `p`-adic Block-Defect Formula)**:
For EVERY `n ≥ 0`, EVERY `k ≥ 1`, EVERY prime `p`, and ANY `i₀ ∈ Finset.Icc (n + 1) (n + k)`
maximizing `i.factorization p`, setting `a := i₀ - (n + 1)` and `b := (n + k) - i₀`:
1. `(blockDefect n k).factorization p = a.factorial.factorization p + b.factorial.factorization p`,
2. `(blockDefect n k).factorization p + ((k - 1).choose a).factorization p = (k - 1).factorial.factorization p`. -/
theorem blockDefect_factorization_eq_factorial_pair (n : ℕ) {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime)
    {i₀ : ℕ} (hi₀_mem : i₀ ∈ Finset.Icc (n + 1) (n + k))
    (hi₀_max : ∀ i ∈ Finset.Icc (n + 1) (n + k), i.factorization p ≤ i₀.factorization p) :
    (blockDefect n k).factorization p =
        (i₀ - (n + 1)).factorial.factorization p + ((n + k) - i₀).factorial.factorization p ∧
      (blockDefect n k).factorization p + ((k - 1).choose (i₀ - (n + 1))).factorization p =
        (k - 1).factorial.factorization p := by
  have hi₀_bounds := Finset.mem_Icc.mp hi₀_mem
  have hM_eq : (blockLcm n k).factorization p = i₀.factorization p := by
    obtain ⟨j₀, hj₀_mem, hj₀_eq, hj₀_max⟩ := exists_max_factorization_blockLcm hk hp
    rw [hj₀_eq]
    exact le_antisymm (hi₀_max j₀ hj₀_mem) (hj₀_max i₀ hi₀_mem)
  have hlog_le : Nat.log p k ≤ i₀.factorization p := by
    rw [← hM_eq]; exact log_le_factorization_blockLcm n hk hp
  -- Exact valuation of `i` for every `i ∈ Icc (n+1) (n+k)` with `i ≠ i₀`!
  have hval_ne : ∀ i ∈ Finset.Icc (n + 1) (n + k), i ≠ i₀ →
      i.factorization p = (if i < i₀ then i₀ - i else i - i₀).factorization p := by
    intro i hi_mem hi_ne
    have hi_bounds := Finset.mem_Icc.mp hi_mem
    have hi_pos : 0 < i := by omega
    have hi₀_pos : 0 < i₀ := by omega
    set d := if i < i₀ then i₀ - i else i - i₀
    have hd_pos : 0 < d := by dsimp only [d]; split_ifs <;> omega
    have hd_lt : d < k := by dsimp only [d]; split_ifs <;> omega
    have hle1 : i.factorization p ≤ d.factorization p := by
      have hi_le_i₀ : i.factorization p ≤ i₀.factorization p := hi₀_max i hi_mem
      have h1 : p ^ i.factorization p ∣ i := Nat.ordProj_dvd i p
      have h2 : p ^ i.factorization p ∣ i₀ :=
        dvd_trans (Nat.pow_dvd_pow p hi_le_i₀) (Nat.ordProj_dvd i₀ p)
      have h3 : p ^ i.factorization p ∣ d := by
        dsimp only [d]
        split_ifs with hlt
        · exact Nat.dvd_sub h2 h1
        · exact Nat.dvd_sub h1 h2
      exact (hp.pow_dvd_iff_le_factorization hd_pos.ne').mp h3
    have hle2 : d.factorization p ≤ i.factorization p := by
      -- Since `d < k`, `p ^ (d.factorization p) ≤ d < k`, so `d.factorization p ≤ Nat.log p k ≤ i₀.factorization p`!
      have hpd_le_k : p ^ d.factorization p ≤ k :=
        le_trans (Nat.le_of_dvd hd_pos (Nat.ordProj_dvd d p)) (by omega)
      have hd_le_log : d.factorization p ≤ Nat.log p k :=
        Nat.le_log_of_pow_le hp.one_lt hpd_le_k
      have hd_le_i₀ : d.factorization p ≤ i₀.factorization p := le_trans hd_le_log hlog_le
      have h1 : p ^ d.factorization p ∣ d := Nat.ordProj_dvd d p
      have h2 : p ^ d.factorization p ∣ i₀ :=
        dvd_trans (Nat.pow_dvd_pow p hd_le_i₀) (Nat.ordProj_dvd i₀ p)
      have h3 : p ^ d.factorization p ∣ i := by
        by_cases hlt : i < i₀
        · have hd_eq : d = i₀ - i := by simp [d, hlt]
          have h1' : p ^ d.factorization p ∣ i₀ - i := by rwa [← hd_eq]
          have heq : i = i₀ - (i₀ - i) := by omega
          rw [heq]; exact Nat.dvd_sub h2 h1'
        · have hd_eq : d = i - i₀ := by simp [d, hlt]
          have h1' : p ^ d.factorization p ∣ i - i₀ := by rwa [← hd_eq]
          have heq : i = i₀ + (i - i₀) := by omega
          rw [heq]; exact dvd_add h2 h1'
      exact (hp.pow_dvd_iff_le_factorization hi_pos.ne').mp h3
    exact le_antisymm hle1 hle2
  -- Relate `(blockDefect n k).factorization p` to `∑ i ∈ erase i₀, i.factorization p`
  have hprod_fact : (blockProd n k).factorization p =
      ∑ i ∈ Finset.Icc (n + 1) (n + k), i.factorization p := by
    unfold blockProd
    rw [Nat.factorization_prod (fun i hi => by have := Finset.mem_Icc.mp hi; omega)]
    exact Finsupp.finsetSum_apply _ _ _
  have hdef_add : (blockDefect n k).factorization p + (blockLcm n k).factorization p =
      (blockProd n k).factorization p := by
    have heq := blockLcm_mul_blockDefect n k
    have h1 := congrArg (fun m => m.factorization p) heq
    rw [Nat.factorization_mul (blockLcm_pos n k).ne' (blockDefect_pos n k).ne'] at h1
    simp only [Finsupp.add_apply] at h1
    omega
  have hdef_sum : (blockDefect n k).factorization p =
      ∑ i ∈ (Finset.Icc (n + 1) (n + k)).erase i₀, i.factorization p := by
    have hsplit := Finset.add_sum_erase (Finset.Icc (n + 1) (n + k))
      (fun i => i.factorization p) hi₀_mem
    omega
  -- Split `erase i₀` into `[n + 1, i₀ - 1]` and `[i₀ + 1, n + k]`
  set a := i₀ - (n + 1)
  set b := (n + k) - i₀
  have hab_eq : a + b = k - 1 := by omega
  have hleft_fact : ∑ i ∈ Finset.Icc (n + 1) (i₀ - 1), i.factorization p =
      a.factorial.factorization p := by
    have hfact_prod : a.factorial = ∏ t ∈ Finset.Icc 1 a, t := by
      induction a with
      | zero => simp
      | succ r ih =>
        rw [Nat.factorial_succ, ih]
        have : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [this, Finset.prod_insert (by simp)]
    rw [hfact_prod, Nat.factorization_prod (fun t ht => by have := Finset.mem_Icc.mp ht; omega),
      Finsupp.finsetSum_apply]
    refine Finset.sum_bij (fun i _ => i₀ - i) ?_ ?_ ?_ ?_
    · intro i hi; have := Finset.mem_Icc.mp hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i₁ hi₁ i₂ hi₂ heq; have := Finset.mem_Icc.mp hi₁; have := Finset.mem_Icc.mp hi₂; omega
    · intro t ht; have := Finset.mem_Icc.mp ht
      exact ⟨i₀ - t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      have hb' := Finset.mem_Icc.mp hi
      have hlt : i < i₀ := by omega
      have hmem : i ∈ Finset.Icc (n + 1) (n + k) := Finset.mem_Icc.mpr ⟨hb'.1, by omega⟩
      have hne : i ≠ i₀ := by omega
      simpa [hlt] using hval_ne i hmem hne
  have hright_fact : ∑ i ∈ Finset.Icc (i₀ + 1) (n + k), i.factorization p =
      b.factorial.factorization p := by
    have hfact_prod : b.factorial = ∏ t ∈ Finset.Icc 1 b, t := by
      induction b with
      | zero => simp
      | succ r ih =>
        rw [Nat.factorial_succ, ih]
        have : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [this, Finset.prod_insert (by simp)]
    rw [hfact_prod, Nat.factorization_prod (fun t ht => by have := Finset.mem_Icc.mp ht; omega),
      Finsupp.finsetSum_apply]
    refine Finset.sum_bij (fun i _ => i - i₀) ?_ ?_ ?_ ?_
    · intro i hi; have := Finset.mem_Icc.mp hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i₁ hi₁ i₂ hi₂ heq; have := Finset.mem_Icc.mp hi₁; have := Finset.mem_Icc.mp hi₂; omega
    · intro t ht; have := Finset.mem_Icc.mp ht
      exact ⟨i₀ + t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      have hb' := Finset.mem_Icc.mp hi
      have hnotlt : ¬ i < i₀ := by omega
      have hmem : i ∈ Finset.Icc (n + 1) (n + k) := Finset.mem_Icc.mpr ⟨by omega, hb'.2⟩
      have hne : i ≠ i₀ := by omega
      simpa [hnotlt] using hval_ne i hmem hne
  have herase_union : (Finset.Icc (n + 1) (n + k)).erase i₀ =
      Finset.Icc (n + 1) (i₀ - 1) ∪ Finset.Icc (i₀ + 1) (n + k) := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc (n + 1) (i₀ - 1)) (Finset.Icc (i₀ + 1) (n + k)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have := Finset.mem_Icc.mp hi1
    have := Finset.mem_Icc.mp hi2
    omega
  have hmain : (blockDefect n k).factorization p =
      a.factorial.factorization p + b.factorial.factorization p := by
    rw [hdef_sum, herase_union, Finset.sum_union hdisj, hleft_fact, hright_fact]
  refine ⟨hmain, ?_⟩
  have ha_le : a ≤ k - 1 := by omega
  have hchoose := Nat.choose_mul_factorial_mul_factorial ha_le
  have hb_sub : k - 1 - a = b := by omega
  rw [hb_sub] at hchoose
  have hc_ne : ((k - 1).choose a) ≠ 0 := (Nat.choose_pos ha_le).ne'
  have h1 := congrArg (fun m => m.factorization p) hchoose
  rw [Nat.factorization_mul (Nat.mul_ne_zero hc_ne (Nat.factorial_ne_zero a)) (Nat.factorial_ne_zero b),
    Nat.factorization_mul hc_ne (Nat.factorial_ne_zero a)] at h1
  simp only [Finsupp.add_apply] at h1
  omega

/-- The block defect co-factor `C(n, k) := (k - 1)! / blockDefect n k`. -/
def blockCofactor (n k : ℕ) : ℕ := (k - 1).factorial / blockDefect n k

lemma blockDefect_mul_blockCofactor (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    blockDefect n k * blockCofactor n k = (k - 1).factorial :=
  Nat.mul_div_cancel' (blockDefect_dvd_factorial n hk)

lemma blockCofactor_pos (n : ℕ) {k : ℕ} (hk : 1 ≤ k) : 0 < blockCofactor n k := by
  by_contra h0
  have hzero : blockCofactor n k = 0 := by omega
  have hm := blockDefect_mul_blockCofactor n hk
  rw [hzero, mul_zero] at hm
  exact (Nat.factorial_pos (k - 1)).ne' hm.symm

/-- **Theorem 12.2 (100% Unconditional — Defect Co-Factor Divides `M(0, k - 1)`)**:
For EVERY `n ≥ 0` and EVERY `k ≥ 1`, the defect co-factor `C(n, k) = (k - 1)! / D(n, k)`
divides `lcm(1, ..., k - 1) = blockLcm 0 (k - 1)`!
In particular, `D(n, k) * blockLcm 0 (k - 1) ≥ (k - 1)!`. -/
theorem blockCofactor_dvd_blockLcm_zero (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    blockCofactor n k ∣ blockLcm 0 (k - 1) := by
  by_cases hk1 : k = 1
  · subst hk1
    have hD : blockDefect n 1 = 1 := by
      have := blockDefect_dvd_factorial n (le_refl 1)
      simpa using Nat.eq_one_of_dvd_one this
    simp [blockCofactor, hD, blockLcm]
  have hk2 : 2 ≤ k := by omega
  rw [← Nat.factorization_le_iff_dvd (blockCofactor_pos n hk).ne' (blockLcm_pos 0 (k - 1)).ne']
  intro p
  by_cases hp : p.Prime
  · obtain ⟨i₀, hi₀_mem, _, hi₀_max⟩ := exists_max_factorization_blockLcm hk hp
    have ⟨_, hbinom⟩ := blockDefect_factorization_eq_factorial_pair n hk hp hi₀_mem hi₀_max
    have hprod_eq := blockDefect_mul_blockCofactor n hk
    have hfact := congrArg (fun m => m.factorization p) hprod_eq
    rw [Nat.factorization_mul (blockDefect_pos n k).ne' (blockCofactor_pos n hk).ne'] at hfact
    simp only [Finsupp.add_apply] at hfact
    have hC_eq : (blockCofactor n k).factorization p =
        ((k - 1).choose (i₀ - (n + 1))).factorization p := by omega
    have hi₀_b := Finset.mem_Icc.mp hi₀_mem
    have hle := factorization_choose_le_log hp (by omega : i₀ - (n + 1) ≤ k - 1)
    rw [hC_eq, factorization_blockLcm_zero hp (by omega : 1 ≤ k - 1)]
    exact hle
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Divisibility step for Chebyshev's LCM bound (even case):
`blockLcm 0 (2 * m) ∣ blockLcm 0 m * (2 * m).choose m`. -/
lemma blockLcm_zero_two_mul_dvd (m : ℕ) :
    blockLcm 0 (2 * m) ∣ blockLcm 0 m * (2 * m).choose m := by
  by_cases hm : m = 0
  · subst hm; simp [blockLcm]
  have hm1 : 1 ≤ m := by omega
  have hchoose_pos : 0 < (2 * m).choose m := Nat.choose_pos (by omega)
  rw [← Nat.factorization_le_iff_dvd (blockLcm_pos 0 (2 * m)).ne'
    (Nat.mul_pos (blockLcm_pos 0 m) hchoose_pos).ne']
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul (blockLcm_pos 0 m).ne' hchoose_pos.ne']
    simp only [Finsupp.add_apply]
    rw [factorization_blockLcm_zero hp (by omega), factorization_blockLcm_zero hp hm1]
    set e := Nat.log p m
    set E := Nat.log p (2 * m)
    -- Claim 1: `E ≤ e + 1` since `p ^ (e + 2) ≥ 2 * (m + 1) > 2 * m`
    have hE_le : E ≤ e + 1 := by
      have hgt : m < p ^ (e + 1) := Nat.lt_pow_succ_log_self hp.one_lt m
      have h2m_lt : 2 * m < p ^ (e + 2) := by
        calc
          2 * m < 2 * p ^ (e + 1) := by omega
          _ ≤ p * p ^ (e + 1) := Nat.mul_le_mul_right _ hp.two_le
          _ = p ^ (e + 2) := by ring
      have hlt : E < e + 2 := (Nat.log_lt_iff_lt_pow hp.one_lt (by omega)).mpr h2m_lt
      omega
    by_cases hstep : E ≤ e
    · omega
    · -- `E = e + 1`, so `m < p ^ (e + 1) ≤ 2 * m` gives a `+1` carry in `choose (2m) m`!
      have hE_eq : E = e + 1 := by omega
      have hleg := factorization_choose_eq_legendre hp (by omega : m ≤ 2 * m) (by omega : Nat.log p (2 * m) < E + 1)
      have hmem : e + 1 ∈ Finset.Ico 1 (E + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hterm_ge1 : 1 ≤ 2 * m / p ^ (e + 1) - m / p ^ (e + 1) - (2 * m - m) / p ^ (e + 1) := by
        have hq_le : p ^ (e + 1) ≤ 2 * m := by
          rw [← hE_eq]; exact Nat.pow_log_le_self p (by omega)
        have hq_gt : m < p ^ (e + 1) := Nat.lt_pow_succ_log_self hp.one_lt m
        have h1 : 1 ≤ 2 * m / p ^ (e + 1) := (Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mpr (by omega)
        have h2 : m / p ^ (e + 1) = 0 := Nat.div_eq_of_lt hq_gt
        have h3 : (2 * m - m) / p ^ (e + 1) = 0 := by
          have : 2 * m - m = m := by omega
          rw [this, h2]
        omega
      have hsum_ge1 : 1 ≤ ((2 * m).choose m).factorization p := by
        rw [hleg]
        exact le_trans hterm_ge1
          (Finset.single_le_sum (f := fun i => 2 * m / p ^ i - m / p ^ i - (2 * m - m) / p ^ i)
            (fun _ _ => Nat.zero_le _) hmem)
      omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Divisibility step for Chebyshev's LCM bound (odd case):
`blockLcm 0 (2 * m + 1) ∣ blockLcm 0 (m + 1) * (2 * m + 1).choose m`. -/
lemma blockLcm_zero_two_mul_add_one_dvd (m : ℕ) :
    blockLcm 0 (2 * m + 1) ∣ blockLcm 0 (m + 1) * (2 * m + 1).choose m := by
  have hchoose_pos : 0 < (2 * m + 1).choose m := Nat.choose_pos (by omega)
  rw [← Nat.factorization_le_iff_dvd (blockLcm_pos 0 (2 * m + 1)).ne'
    (Nat.mul_pos (blockLcm_pos 0 (m + 1)) hchoose_pos).ne']
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul (blockLcm_pos 0 (m + 1)).ne' hchoose_pos.ne']
    simp only [Finsupp.add_apply]
    rw [factorization_blockLcm_zero hp (by omega), factorization_blockLcm_zero hp (by omega)]
    set e := Nat.log p (m + 1)
    set E := Nat.log p (2 * m + 1)
    have hE_le : E ≤ e + 1 := by
      have hgt : m + 1 < p ^ (e + 1) := Nat.lt_pow_succ_log_self hp.one_lt (m + 1)
      have h2m1_lt : 2 * m + 1 < p ^ (e + 2) := by
        calc
          2 * m + 1 < 2 * (m + 1) := by omega
          _ < 2 * p ^ (e + 1) := by omega
          _ ≤ p * p ^ (e + 1) := Nat.mul_le_mul_right _ hp.two_le
          _ = p ^ (e + 2) := by ring
      have hlt : E < e + 2 := (Nat.log_lt_iff_lt_pow hp.one_lt (by omega)).mpr h2m1_lt
      omega
    by_cases hstep : E ≤ e
    · omega
    · have hE_eq : E = e + 1 := by omega
      have hleg := factorization_choose_eq_legendre hp (by omega : m ≤ 2 * m + 1)
        (by omega : Nat.log p (2 * m + 1) < E + 1)
      have hmem : e + 1 ∈ Finset.Ico 1 (E + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hterm_ge1 :
          1 ≤ (2 * m + 1) / p ^ (e + 1) - m / p ^ (e + 1) - (2 * m + 1 - m) / p ^ (e + 1) := by
        have hq_le : p ^ (e + 1) ≤ 2 * m + 1 := by
          rw [← hE_eq]; exact Nat.pow_log_le_self p (by omega)
        have hq_gt : m + 1 < p ^ (e + 1) := Nat.lt_pow_succ_log_self hp.one_lt (m + 1)
        have h1 : 1 ≤ (2 * m + 1) / p ^ (e + 1) :=
          (Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mpr (by omega)
        have h2 : m / p ^ (e + 1) = 0 := Nat.div_eq_of_lt (by omega)
        have h3 : (2 * m + 1 - m) / p ^ (e + 1) = 0 := by
          have : 2 * m + 1 - m = m + 1 := by omega
          rw [this]; exact Nat.div_eq_of_lt hq_gt
        omega
      have hsum_ge1 : 1 ≤ ((2 * m + 1).choose m).factorization p := by
        rw [hleg]
        exact le_trans hterm_ge1
          (Finset.single_le_sum
            (f := fun i => (2 * m + 1) / p ^ i - m / p ^ i - (2 * m + 1 - m) / p ^ i)
            (fun _ _ => Nat.zero_le _) hmem)
      omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- **Theorem 12.3 (100% Unconditional — Elementary Chebyshev LCM Bound)**:
For ALL `N : ℕ`, `lcm(1, ..., N) = blockLcm 0 N ≤ 4 ^ N`! -/
theorem blockLcm_zero_le_four_pow (N : ℕ) : blockLcm 0 N ≤ 4 ^ N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    rcases N with _ | _ | N'
    · simp [blockLcm]
    · simp [blockLcm]
    · set M := N' + 2
      rcases Nat.even_or_odd M with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hM_eq : M = 2 * m := by omega
        have hm_lt : m < M := by omega
        have hdvd := blockLcm_zero_two_mul_dvd m
        have hch_le : (2 * m).choose m ≤ 4 ^ m := by
          have h1 : (2 * m).choose m ≤ ∑ j ∈ Finset.range (2 * m + 1), (2 * m).choose j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
          rw [Nat.sum_range_choose] at h1
          have h2 : 2 ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
          omega
        rw [hM_eq]
        calc
          blockLcm 0 (2 * m) ≤ blockLcm 0 m * (2 * m).choose m :=
            Nat.le_of_dvd (Nat.mul_pos (blockLcm_pos 0 m) (Nat.choose_pos (by omega))) hdvd
          _ ≤ 4 ^ m * 4 ^ m := Nat.mul_le_mul (ih m hm_lt) hch_le
          _ = 4 ^ (2 * m) := by rw [← pow_add, two_mul]
      · have hM_eq : M = 2 * m + 1 := hm
        have hm1_lt : m + 1 < M := by omega
        have hdvd := blockLcm_zero_two_mul_add_one_dvd m
        have hch_le : (2 * m + 1).choose m ≤ 4 ^ m := by
          have hsym : (2 * m + 1).choose m = (2 * m + 1).choose (m + 1) := by
            have h1 := Nat.choose_symm (by omega : m ≤ 2 * m + 1)
            have hsub : 2 * m + 1 - m = m + 1 := by omega
            rw [hsub] at h1
            exact h1.symm
          have hpair : (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) ≤
              ∑ j ∈ Finset.range (2 * m + 2), (2 * m + 1).choose j := by
            have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              exact Finset.mem_range.mpr (by rcases hx with rfl | rfl <;> omega)
            have hle := Finset.sum_le_sum_of_subset (f := fun j => (2 * m + 1).choose j) hsub
            rw [Finset.sum_pair (by omega : m ≠ m + 1)] at hle
            exact hle
          rw [Nat.sum_range_choose] at hpair
          have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
            rw [pow_succ, pow_mul]; norm_num; ring
          omega
        rw [hM_eq]
        calc
          blockLcm 0 (2 * m + 1) ≤ blockLcm 0 (m + 1) * (2 * m + 1).choose m :=
            Nat.le_of_dvd (Nat.mul_pos (blockLcm_pos 0 (m + 1)) (Nat.choose_pos (by omega))) hdvd
          _ ≤ 4 ^ (m + 1) * 4 ^ m := Nat.mul_le_mul (ih (m + 1) hm1_lt) hch_le
          _ = 4 ^ (2 * m + 1) := by rw [← pow_add]; congr 1; omega

/-- **Theorem 12.4 (100% Unconditional — Uniform-in-`k` Constant-Factor Exclusion Window)**:
For EVERY `k ≥ 1` and EVERY `n, m`, if `blockLcm n k = blockLcm m k`, then:
1. `(m + 1) ^ k ≤ blockLcm 0 (k - 1) * (n + k) ^ k`,
2. `(m + 1) ^ k ≤ 4 ^ (k - 1) * (n + k) ^ k`, and
3. `m + 1 < 4 * (n + k)` — a UNIVERSAL constant `4` completely independent of `k`! -/
theorem erdos677_uniform_constant_factor_exclusion {n m k : ℕ} (hk : 1 ≤ k)
    (hlcm : blockLcm n k = blockLcm m k) :
    (m + 1) ^ k ≤ blockLcm 0 (k - 1) * (n + k) ^ k ∧
      (m + 1) ^ k ≤ 4 ^ (k - 1) * (n + k) ^ k ∧
      m + 1 < 4 * (n + k) := by
  have h1 : blockDefect n k * blockProd m k = blockDefect m k * blockProd n k := by
    have hpn := blockLcm_mul_blockDefect n k
    have hpm := blockLcm_mul_blockDefect m k
    rw [← hpm, ← hlcm]
    calc
      blockDefect n k * (blockLcm n k * blockDefect m k)
          = blockDefect m k * (blockLcm n k * blockDefect n k) := by ring
      _ = blockDefect m k * blockProd n k := by rw [hpn]
  -- Multiply by `blockCofactor n k` and use `blockDefect n k * blockCofactor n k = (k - 1)!`
  have h2 : (k - 1).factorial * blockProd m k =
      blockDefect m k * blockCofactor n k * blockProd n k := by
    calc
      (k - 1).factorial * blockProd m k
          = (blockDefect n k * blockCofactor n k) * blockProd m k := by
            rw [blockDefect_mul_blockCofactor n hk]
      _ = blockCofactor n k * (blockDefect n k * blockProd m k) := by ring
      _ = blockCofactor n k * (blockDefect m k * blockProd n k) := by rw [h1]
      _ = blockDefect m k * blockCofactor n k * blockProd n k := by ring
  have hDm_le : blockDefect m k ≤ (k - 1).factorial :=
    Nat.le_of_dvd (Nat.factorial_pos _) (blockDefect_dvd_factorial m hk)
  have hCn_le : blockCofactor n k ≤ blockLcm 0 (k - 1) :=
    Nat.le_of_dvd (blockLcm_pos 0 (k - 1)) (blockCofactor_dvd_blockLcm_zero n hk)
  have hprod_le : blockProd m k ≤ blockLcm 0 (k - 1) * blockProd n k := by
    have hfac_pos : 0 < (k - 1).factorial := Nat.factorial_pos _
    have hmul_le : (k - 1).factorial * blockProd m k ≤
        (k - 1).factorial * (blockLcm 0 (k - 1) * blockProd n k) := by
      rw [h2]
      calc
        blockDefect m k * blockCofactor n k * blockProd n k
            ≤ (k - 1).factorial * blockLcm 0 (k - 1) * blockProd n k :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul hDm_le hCn_le)
        _ = (k - 1).factorial * (blockLcm 0 (k - 1) * blockProd n k) := by ring
    exact Nat.le_of_mul_le_mul_left hmul_le hfac_pos
  have hbound1 : (m + 1) ^ k ≤ blockLcm 0 (k - 1) * (n + k) ^ k :=
    calc
      (m + 1) ^ k ≤ blockProd m k := pow_le_blockProd m k
      _ ≤ blockLcm 0 (k - 1) * blockProd n k := hprod_le
      _ ≤ blockLcm 0 (k - 1) * (n + k) ^ k := Nat.mul_le_mul_left _ (blockProd_le_pow n k)
  have hbound2 : (m + 1) ^ k ≤ 4 ^ (k - 1) * (n + k) ^ k :=
    le_trans hbound1 (Nat.mul_le_mul_right _ (blockLcm_zero_le_four_pow (k - 1)))
  have hstrict : m + 1 < 4 * (n + k) := by
    have hlt_pow : (m + 1) ^ k < (4 * (n + k)) ^ k := by
      have h4_lt : 4 ^ (k - 1) < 4 ^ k :=
        Nat.pow_lt_pow_right (by norm_num : 1 < 4) (by omega)
      have hnk_pos : 0 < (n + k) ^ k := pow_pos (by omega) k
      calc
        (m + 1) ^ k ≤ 4 ^ (k - 1) * (n + k) ^ k := hbound2
        _ < 4 ^ k * (n + k) ^ k := Nat.mul_lt_mul_of_pos_right h4_lt hnk_pos
        _ = (4 * (n + k)) ^ k := (mul_pow 4 (n + k) k).symm
    by_contra hge
    push Not at hge
    have := Nat.pow_le_pow_left hge k
    omega
  exact ⟨hbound1, hbound2, hstrict⟩

/-- **Theorem 12.5a (100% Unconditional — Exact Polynomial-Window LCM Divisibility)**:
For EVERY `k ≥ 1`, EVERY `n`, and EVERY disjoint gap `d ≥ k`,
if `blockLcm n k = blockLcm (n + d) k`, then `blockLcm n k` divides the length-`(2k - 1)`
block LCM centered at `d`:
`blockLcm n k ∣ blockLcm (d - k) (2 * k - 1) = lcm(d - k + 1, ..., d + k - 1)`! -/
theorem erdos677_gap_blockLcm_dvd {n k d : ℕ} (hk : 1 ≤ k) (hd : k ≤ d)
    (hlcm : blockLcm n k = blockLcm (n + d) k) :
    blockLcm n k ∣ blockLcm (d - k) (2 * k - 1) := by
  rw [← Nat.factorization_le_iff_dvd (blockLcm_pos n k).ne' (blockLcm_pos (d - k) (2 * k - 1)).ne']
  intro p
  by_cases hp : p.Prime
  · set e := (blockLcm n k).factorization p
    by_cases he : e = 0
    · omega
    · have hdvd_n : p ^ e ∣ blockLcm n k := Nat.ordProj_dvd (blockLcm n k) p
      have hdvd_m : p ^ e ∣ blockLcm (n + d) k := hlcm ▸ hdvd_n
      obtain ⟨i, hi_mem, hi_dvd⟩ := (prime_pow_dvd_blockLcm_iff hp (by omega)).mp hdvd_n
      obtain ⟨j, hj_mem, hj_dvd⟩ := (prime_pow_dvd_blockLcm_iff hp (by omega)).mp hdvd_m
      have hi_b := Finset.mem_Icc.mp hi_mem
      have hj_b := Finset.mem_Icc.mp hj_mem
      have hdiff_dvd : p ^ e ∣ j - i := Nat.dvd_sub hj_dvd hi_dvd
      have hdiff_mem : j - i ∈ Finset.Icc (d - k + 1) (d - k + (2 * k - 1)) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hdvd_gap : p ^ e ∣ blockLcm (d - k) (2 * k - 1) :=
        (prime_pow_dvd_blockLcm_iff hp (by omega)).mpr ⟨j - i, hdiff_mem, hdiff_dvd⟩
      exact (hp.pow_dvd_iff_le_factorization (blockLcm_pos (d - k) (2 * k - 1)).ne').mp hdvd_gap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- **Theorem 12.5b (100% Unconditional — Polynomial `O(d² / k)` Fixed-Gap Bound &
Uniform `√(kn)` Gap Exclusion Across ALL `k`)**:
For EVERY `k ≥ 1`, EVERY `n`, and EVERY disjoint gap `d ≥ k`,
if `blockLcm n k = blockLcm (n + d) k`, then:
1. `(2 * k - 2)! * (n + 1) ^ k ≤ (k - 1)! * blockLcm 0 (2 * k - 2) * (d + k - 1) ^ (2 * k - 1)`,
2. `k ^ (k - 1) * (n + 1) ^ k ≤ 4 ^ (2 * k - 2) * (d + k - 1) ^ (2 * k - 1)`.
This crushes Path 11's exponential fixed-gap bound `e^{d/k}` down to quadratic `O(d² / k)`
and unconditionally rules out all sub-`√(k n)` gaps simultaneously for all `k`! -/
theorem erdos677_gap_poly_lower_bound {n k d : ℕ} (hk : 1 ≤ k) (hd : k ≤ d)
    (hlcm : blockLcm n k = blockLcm (n + d) k) :
    (2 * k - 2).factorial * (n + 1) ^ k ≤
        (k - 1).factorial * blockLcm 0 (2 * k - 2) * (d + k - 1) ^ (2 * k - 1) ∧
      k ^ (k - 1) * (n + 1) ^ k ≤ 4 ^ (2 * k - 2) * (d + k - 1) ^ (2 * k - 1) := by
  have hdvd := erdos677_gap_blockLcm_dvd hk hd hlcm
  have hM_le : blockLcm n k ≤ blockLcm (d - k) (2 * k - 1) :=
    Nat.le_of_dvd (blockLcm_pos (d - k) (2 * k - 1)) hdvd
  have hDm_prod := blockLcm_mul_blockDefect n k
  have hDg_prod := blockLcm_mul_blockDefect (d - k) (2 * k - 1)
  have hDn_le : blockDefect n k ≤ (k - 1).factorial :=
    Nat.le_of_dvd (Nat.factorial_pos _) (blockDefect_dvd_factorial n hk)
  have hCg_eq : blockDefect (d - k) (2 * k - 1) * blockCofactor (d - k) (2 * k - 1) =
      (2 * k - 2).factorial := by
    have := blockDefect_mul_blockCofactor (d - k) (by omega : 1 ≤ 2 * k - 1)
    have hsub : 2 * k - 1 - 1 = 2 * k - 2 := by omega
    rwa [hsub] at this
  have hCg_le : blockCofactor (d - k) (2 * k - 1) ≤ blockLcm 0 (2 * k - 2) := by
    have := blockCofactor_dvd_blockLcm_zero (d - k) (by omega : 1 ≤ 2 * k - 1)
    have hsub : 2 * k - 1 - 1 = 2 * k - 2 := by omega
    rw [hsub] at this
    exact Nat.le_of_dvd (blockLcm_pos 0 (2 * k - 2)) this
  have hgap_prod_le : blockProd (d - k) (2 * k - 1) ≤ (d + k - 1) ^ (2 * k - 1) := by
    have h1 := blockProd_le_pow (d - k) (2 * k - 1)
    have hsum : d - k + (2 * k - 1) = d + k - 1 := by omega
    rwa [hsum] at h1
  have hbound1 :
      (2 * k - 2).factorial * (n + 1) ^ k ≤
        (k - 1).factorial * blockLcm 0 (2 * k - 2) * (d + k - 1) ^ (2 * k - 1) := by
    calc
      (2 * k - 2).factorial * (n + 1) ^ k
          ≤ (2 * k - 2).factorial * blockProd n k :=
            Nat.mul_le_mul_left _ (pow_le_blockProd n k)
      _ = (blockDefect (d - k) (2 * k - 1) * blockCofactor (d - k) (2 * k - 1)) *
            (blockLcm n k * blockDefect n k) := by rw [hCg_eq, hDm_prod]
      _ = blockDefect n k * blockCofactor (d - k) (2 * k - 1) *
            (blockLcm n k * blockDefect (d - k) (2 * k - 1)) := by ring
      _ ≤ (k - 1).factorial * blockLcm 0 (2 * k - 2) *
            (blockLcm (d - k) (2 * k - 1) * blockDefect (d - k) (2 * k - 1)) :=
            Nat.mul_le_mul (Nat.mul_le_mul hDn_le hCg_le) (Nat.mul_le_mul_right _ hM_le)
      _ = (k - 1).factorial * blockLcm 0 (2 * k - 2) * blockProd (d - k) (2 * k - 1) := by
            rw [hDg_prod]
      _ ≤ (k - 1).factorial * blockLcm 0 (2 * k - 2) * (d + k - 1) ^ (2 * k - 1) :=
            Nat.mul_le_mul_left _ hgap_prod_le
  -- Elementary factorial ratio: `(k - 1)! * k ^ (k - 1) ≤ (2 * k - 2)!`
  have hfac_ratio : (k - 1).factorial * k ^ (k - 1) ≤ (2 * k - 2).factorial := by
    have hgen : ∀ r : ℕ, (k - 1).factorial * k ^ r ≤ (k - 1 + r).factorial := by
      intro r
      induction r with
      | zero => simp
      | succ t ih =>
        rw [pow_succ, ← mul_assoc, show k - 1 + (t + 1) = (k - 1 + t) + 1 by omega,
          Nat.factorial_succ]
        calc
          (k - 1).factorial * k ^ t * k
              ≤ (k - 1 + t).factorial * k := Nat.mul_le_mul_right k ih
          _ ≤ (k - 1 + t).factorial * (k - 1 + t + 1) := Nat.mul_le_mul_left _ (by omega)
          _ = (k - 1 + t + 1) * (k - 1 + t).factorial := mul_comm _ _
    have h2 := hgen (k - 1)
    have hsum : k - 1 + (k - 1) = 2 * k - 2 := by omega
    rwa [hsum] at h2
  have hbound2 : k ^ (k - 1) * (n + 1) ^ k ≤ 4 ^ (2 * k - 2) * (d + k - 1) ^ (2 * k - 1) := by
    have hfac_pos : 0 < (k - 1).factorial := Nat.factorial_pos _
    have hmul : (k - 1).factorial * (k ^ (k - 1) * (n + 1) ^ k) ≤
        (k - 1).factorial * (4 ^ (2 * k - 2) * (d + k - 1) ^ (2 * k - 1)) := by
      calc
        (k - 1).factorial * (k ^ (k - 1) * (n + 1) ^ k)
            = ((k - 1).factorial * k ^ (k - 1)) * (n + 1) ^ k := by ring
        _ ≤ (2 * k - 2).factorial * (n + 1) ^ k := Nat.mul_le_mul_right _ hfac_ratio
        _ ≤ (k - 1).factorial * blockLcm 0 (2 * k - 2) * (d + k - 1) ^ (2 * k - 1) := hbound1
        _ ≤ (k - 1).factorial * 4 ^ (2 * k - 2) * (d + k - 1) ^ (2 * k - 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (blockLcm_zero_le_four_pow _))
        _ = (k - 1).factorial * (4 ^ (2 * k - 2) * (d + k - 1) ^ (2 * k - 1)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hfac_pos
  exact ⟨hbound1, hbound2⟩

/-- **Theorem 12.6 (100% Unconditional — Upper Block Must Be Prime-Free)**:
For EVERY `k ≥ 1` and `m ≥ n + k`, if `blockLcm n k = blockLcm m k`, then NO prime `p`
lies in `(m, m + k]` (and in fact no prime `p > n + k` divides `blockLcm m k`). -/
theorem erdos677_upper_block_prime_free {n m k : ℕ} (hdisj : n + k ≤ m)
    (hlcm : blockLcm n k = blockLcm m k) :
    ∀ p : ℕ, p.Prime → m < p → p ≤ m + k → False := by
  intro p hp hmp hpmk
  have hp_dvd_m : p ∣ blockLcm m k := by
    have := (prime_pow_dvd_blockLcm_iff hp (le_refl 1)).mpr
      ⟨p, Finset.mem_Icc.mpr ⟨by omega, hpmk⟩, by simp⟩
    simpa using this
  have hp_dvd_n : p ∣ blockLcm n k := hlcm ▸ hp_dvd_m
  have hp_dvd_prod : p ∣ blockProd n k := dvd_trans hp_dvd_n (blockLcm_dvd_blockProd n k)
  obtain ⟨i, hi_mem, hi_dvd⟩ := (hp.prime.dvd_finsetProd_iff (fun i : ℕ => i)).mp hp_dvd_prod
  have hi_b := Finset.mem_Icc.mp hi_mem
  have hp_le_i : p ≤ i := Nat.le_of_dvd (by omega) hi_dvd
  omega

end UnconditionalDefectAndGap

/-! ============================================================================
    PART II (CONDITIONAL ONLY ON `ATGERH_Dirichlet`):
    Uniform-in-`k` Exclusion of the Entire Lower Regime `m + k ≪ k² / (log k)⁴`
============================================================================ -/

section ConditionalERHUniformExclusion

/-- Elementary lower bound on `discreteLi (m + k) - discreteLi m`:
for `m ≥ 1` and `k ≥ 1`, `discreteLi (m + k) - discreteLi m ≥ k / log (m + k + 2)`. -/
lemma discreteLi_sub_ge_div_log {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (k : ℝ) / Real.log ((m + k + 2 : ℕ) : ℝ) ≤ discreteLi (m + k) - discreteLi m := by
  unfold discreteLi
  have hsplit : Finset.Icc 2 (m + k) = Finset.Icc 2 m ∪ Finset.Icc (m + 1) (m + k) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 2 m) (Finset.Icc (m + 1) (m + k)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have := Finset.mem_Icc.mp h1
    have := Finset.mem_Icc.mp h2
    omega
  rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
  have hlog_pos : 0 < Real.log ((m + k + 2 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < m + k + 2))
  calc
    (k : ℝ) / Real.log ((m + k + 2 : ℕ) : ℝ)
        = ∑ _j ∈ Finset.Icc (m + 1) (m + k), (Real.log ((m + k + 2 : ℕ) : ℝ))⁻¹ := by
          rw [Finset.sum_const, Nat.card_Icc, show m + k + 1 - (m + 1) = k by omega,
            nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ ∑ j ∈ Finset.Icc (m + 1) (m + k), (Real.log (j : ℝ))⁻¹ := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjb := Finset.mem_Icc.mp hj
          have hj_gt1 : (1 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 1 < j)
          have hlog_j_pos : 0 < Real.log (j : ℝ) := Real.log_pos hj_gt1
          have hj_le : (j : ℝ) ≤ ((m + k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ m + k + 2)
          exact inv_anti₀ hlog_j_pos (Real.log_le_log (by positivity) hj_le)

/-- **Theorem 12.7a (Conditional ONLY on `ATGERH_Dirichlet` — Uniform-in-`k` Lower Bound on `m`)**:
For EVERY `k ≥ 2` and EVERY disjoint collision `blockLcm n k = blockLcm m k` (`m ≥ n + k`),
`(k : ℝ) ≤ 2 * hERH.C * Real.sqrt (m + k : ℝ) * (Real.log (m + k + 2 : ℝ)) ^ 2`.
In particular, the entire uniform-in-`k` region `m + k ≪ k² / (log k)⁴` is 100% solution-free! -/
theorem erdos677_erh_uniform_lower_bound (hERH : ATGERH_Dirichlet)
    {n m k : ℕ} (hk : 2 ≤ k) (hdisj : n + k ≤ m)
    (hlcm : blockLcm n k = blockLcm m k) :
    (k : ℝ) ≤ 2 * hERH.C * Real.sqrt ((m + k : ℕ) : ℝ) *
      (Real.log ((m + k + 2 : ℕ) : ℝ)) ^ 2 := by
  have hm2 : 2 ≤ m := by omega
  have hmk2 : 2 ≤ m + k := by omega
  -- Because `(m, m + k]` is prime-free, `piAP (m + k) 1 1 = piAP m 1 1`!
  have hpi_eq : piAP (m + k) 1 1 = piAP m 1 1 := by
    unfold piAP
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mod_one, and_true]
    constructor
    · rintro ⟨⟨h2p, hpmk⟩, hp⟩
      refine ⟨⟨h2p, ?_⟩, hp⟩
      by_contra hgt
      exact erdos677_upper_block_prime_free hdisj hlcm p hp (by omega) hpmk
    · rintro ⟨⟨h2p, hpm⟩, hp⟩
      exact ⟨⟨h2p, by omega⟩, hp⟩
  -- Apply `hERH.primeAP_bound` at `(m + k, 1, 1)` and `(m, 1, 1)`!
  have hb1 := hERH.primeAP_bound (m + k) 1 1 hmk2 le_rfl (Nat.coprime_one_right 1)
  have hb2 := hERH.primeAP_bound m 1 1 hm2 le_rfl (Nat.coprime_one_right 1)
  simp only [Nat.totient_one, Nat.cast_one, div_one, one_mul] at hb1 hb2
  rw [hpi_eq] at hb1
  have hdiff_le : discreteLi (m + k) - discreteLi m ≤
      hERH.C * Real.sqrt ((m + k : ℕ) : ℝ) * Real.log (((m + k : ℕ) : ℝ) + 2) +
        hERH.C * Real.sqrt (m : ℝ) * Real.log ((m : ℝ) + 2) := by
    have h1 := (abs_le.mp hb1).1
    have h2 := (abs_le.mp hb2).2
    linarith
  have hsqrt_le : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + k : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast (by omega : m ≤ m + k))
  have hlog_le : Real.log ((m : ℝ) + 2) ≤ Real.log (((m + k : ℕ) : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by push_cast; linarith)
  have hlog_nn : 0 ≤ Real.log ((m : ℝ) + 2) :=
    Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (m : ℝ) by positivity])
  have hsqrt_nn : 0 ≤ Real.sqrt ((m + k : ℕ) : ℝ) := Real.sqrt_nonneg _
  have hterm_le :
      hERH.C * Real.sqrt (m : ℝ) * Real.log ((m : ℝ) + 2) ≤
        hERH.C * Real.sqrt ((m + k : ℕ) : ℝ) * Real.log (((m + k : ℕ) : ℝ) + 2) := by
    have hC := hERH.C_pos.le
    have h1 : Real.sqrt (m : ℝ) * Real.log ((m : ℝ) + 2) ≤
        Real.sqrt ((m + k : ℕ) : ℝ) * Real.log (((m + k : ℕ) : ℝ) + 2) :=
      mul_le_mul hsqrt_le hlog_le hlog_nn hsqrt_nn
    nlinarith
  have hli_ge := discreteLi_sub_ge_div_log (by omega : 1 ≤ m) (by omega : 1 ≤ k)
  have hcast_eq : (((m + k + 2 : ℕ) : ℝ)) = ((m + k : ℕ) : ℝ) + 2 := by push_cast; ring
  have hlog_pos : 0 < Real.log ((m + k + 2 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < m + k + 2))
  have hdiv_le : (k : ℝ) / Real.log ((m + k + 2 : ℕ) : ℝ) ≤
      2 * hERH.C * Real.sqrt ((m + k : ℕ) : ℝ) * Real.log ((m + k + 2 : ℕ) : ℝ) := by
    rw [hcast_eq] at hli_ge ⊢
    linarith
  have hmul := (div_le_iff₀ hlog_pos).mp hdiv_le
  nlinarith

/-- **Theorem 12.7b (Conditional ONLY on `ATGERH_Dirichlet` — Uniform-in-`k` Lower Bound on `n`)**:
Combining `erdos677_erh_uniform_lower_bound` with Part I's unconditional uniform window
`m + 1 < 4 * (n + k)`, every disjoint collision `blockLcm n k = blockLcm m k`
(`k ≥ 2`, `m ≥ n + k`) forces:
`(k : ℝ) ≤ 2 * hERH.C * Real.sqrt (4 * n + 5 * k : ℝ) * (Real.log (4 * n + 5 * k + 2 : ℝ)) ^ 2`! -/
theorem erdos677_erh_uniform_n_lower_bound (hERH : ATGERH_Dirichlet)
    {n m k : ℕ} (hk : 2 ≤ k) (hdisj : n + k ≤ m)
    (hlcm : blockLcm n k = blockLcm m k) :
    (k : ℝ) ≤ 2 * hERH.C * Real.sqrt ((4 * n + 5 * k : ℕ) : ℝ) *
      (Real.log ((4 * n + 5 * k + 2 : ℕ) : ℝ)) ^ 2 := by
  have ⟨_, _, hwin⟩ := erdos677_uniform_constant_factor_exclusion (by omega) hlcm
  have hmk_le : m + k ≤ 4 * n + 5 * k := by omega
  have hbase := erdos677_erh_uniform_lower_bound hERH hk hdisj hlcm
  have hsqrt : Real.sqrt ((m + k : ℕ) : ℝ) ≤ Real.sqrt ((4 * n + 5 * k : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hmk_le)
  have hlog : Real.log ((m + k + 2 : ℕ) : ℝ) ≤ Real.log ((4 * n + 5 * k + 2 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (by omega : m + k + 2 ≤ 4 * n + 5 * k + 2))
  have hlog_nn : 0 ≤ Real.log ((m + k + 2 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m + k + 2))
  have hlog2 : (Real.log ((m + k + 2 : ℕ) : ℝ)) ^ 2 ≤ (Real.log ((4 * n + 5 * k + 2 : ℕ) : ℝ)) ^ 2 :=
    sq_le_sq' (by linarith) hlog
  have hC := hERH.C_pos.le
  have hmul : Real.sqrt ((m + k : ℕ) : ℝ) * (Real.log ((m + k + 2 : ℕ) : ℝ)) ^ 2 ≤
      Real.sqrt ((4 * n + 5 * k : ℕ) : ℝ) * (Real.log ((4 * n + 5 * k + 2 : ℕ) : ℝ)) ^ 2 :=
    mul_le_mul hsqrt hlog2 (sq_nonneg _) (Real.sqrt_nonneg _)
  nlinarith

end ConditionalERHUniformExclusion

/-! ============================================================================
    PART III (100% UNCONDITIONAL — ZERO ATG HYPOTHESES):
    Strict Unimodal Monotonicity of Critical Values, Even-Pair Ratio Inequality,
    Cross-Length Critical-Value Overlap Dichotomy, `ℓ = 2` Squarefree Kernel,
    and Unconditional Cross-Length Curve Non-Rationality for ALL `k > ℓ ≥ 2`
============================================================================ -/

section UnconditionalCrossLengthGeometry

/-- Shift recurrence for the rising block polynomial:
`(x + k) * f_k(x - 1) = x * f_k(x)` for every `k ≥ 1` and `x : ℝ`. -/
lemma risingBlockPoly_shift_sub_one (k : ℕ) (hk : 1 ≤ k) (x : ℝ) :
    (x + (k : ℝ)) * (risingBlockPoly ℝ k).eval (x - 1) = x * (risingBlockPoly ℝ k).eval x := by
  rw [risingBlockPoly_eval, risingBlockPoly_eval]
  have hL : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hR : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  conv_lhs => rw [hL, Finset.prod_insert (by simp)]
  conv_rhs => rw [hR, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
  have hmid : ∏ i ∈ Finset.Icc 2 k, (x - 1 + (i : ℝ)) =
      ∏ i ∈ Finset.Icc 1 (k - 1), (x + (i : ℝ)) := by
    refine Finset.prod_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
    · intro i hi; have := Finset.mem_Icc.mp hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i₁ hi₁ i₂ hi₂ heq; have := Finset.mem_Icc.mp hi₁; have := Finset.mem_Icc.mp hi₂; omega
    · intro j hj; have := Finset.mem_Icc.mp hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      have := Finset.mem_Icc.mp hi
      have : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ i)]; norm_num
      rw [this]; ring
  rw [hmid]
  push_cast
  ring

/-- **Theorem 12.8 (100% Unconditional — Exact Ordered Critical Points & Strict Unimodal
Monotonicity of Critical Values of `f_k(T) = ∏_{i=1}^k (T + i)` for EVERY `k ≥ 3`)**:
Produces the unique right-to-left ordered critical points `c : Fin (k - 1) → ℝ` with
`c j ∈ (-(j + 2), -(j + 1))` satisfying:
1. `f_k'(X) = k * ∏ j, (X - c j)` and `∀ y ∈ [-(j + 2), -(j + 1)], |f_k(y)| ≤ |f_k(c j)|`,
2. Exact reflection symmetry: `c (k - 2 - j) = -(k + 1) - c j` and `f_k(c (k - 2 - j)) = (-1)^k f_k(c j)`,
3. Exact sign alternation: `(-1) ^ (j + 1) * f_k(c j) > 0`,
4. **Strict unimodal monotonicity:** for `j₁ < j₂ ≤ (k - 2) / 2`, `|f_k(c j₂)| < |f_k(c j₁)|`!
5. **Exact critical-value multiplicity & non-opposition:**
   - If `k` is odd, `j ↦ f_k(c j)` is **INJECTIVE** (every value hit at most once!).
   - If `k` is even, every `v ∈ ℝ` is hit by at most **2** indices (and `f_k(c i) = f_k(c j)` iff
     `i = j ∨ i.val + j.val = k - 2`), AND `f_k(c i) ≠ -f_k(c j)` for ALL `i, j`! -/
theorem risingBlockPoly_critical_values_strict_unimodal {k : ℕ} (hk : 3 ≤ k) :
    ∃ c : Fin (k - 1) → ℝ,
      Function.Injective c ∧
      (∀ j : Fin (k - 1), -((j.val + 2 : ℕ) : ℝ) < c j ∧ c j < -((j.val + 1 : ℕ) : ℝ)) ∧
      (∀ j : Fin (k - 1), (risingBlockPoly ℝ k).derivative.eval (c j) = 0) ∧
      (∀ j : Fin (k - 1), (risingBlockPoly ℝ k).eval (c j) ≠ 0) ∧
      (∀ j : Fin (k - 1), ∀ y ∈ Set.Icc (-((j.val + 2 : ℕ) : ℝ)) (-((j.val + 1 : ℕ) : ℝ)),
        |(risingBlockPoly ℝ k).eval y| ≤ |(risingBlockPoly ℝ k).eval (c j)|) ∧
      (risingBlockPoly ℝ k).derivative = C (k : ℝ) * ∏ j : Fin (k - 1), (X - C (c j)) ∧
      (∀ j : Fin (k - 1), c ⟨k - 2 - j.val, by omega⟩ = -((k + 1 : ℕ) : ℝ) - c j) ∧
      (∀ j : Fin (k - 1),
        (risingBlockPoly ℝ k).eval (c ⟨k - 2 - j.val, by omega⟩) =
          (-1 : ℝ) ^ k * (risingBlockPoly ℝ k).eval (c j)) ∧
      (∀ j : Fin (k - 1), 0 < (-1 : ℝ) ^ (j.val + 1) * (risingBlockPoly ℝ k).eval (c j)) ∧
      (∀ j₁ j₂ : Fin (k - 1), j₁.val < j₂.val → j₂.val ≤ (k - 2) / 2 →
        |(risingBlockPoly ℝ k).eval (c j₂)| < |(risingBlockPoly ℝ k).eval (c j₁)|) ∧
      (Odd k → Function.Injective (fun j : Fin (k - 1) => (risingBlockPoly ℝ k).eval (c j))) ∧
      (Even k → ∀ i j : Fin (k - 1),
        ((risingBlockPoly ℝ k).eval (c i) = (risingBlockPoly ℝ k).eval (c j) →
          i = j ∨ i.val + j.val = k - 2) ∧
        (risingBlockPoly ℝ k).eval (c i) ≠ -(risingBlockPoly ℝ k).eval (c j)) := by
  set f := risingBlockPoly ℝ k
  -- Step 1: Construct `c j ∈ (-(j+2), -(j+1))` as maximizer of `|f|` on `[-(j+2), -(j+1)]`
  have hex_crit : ∀ j : Fin (k - 1), ∃ x : ℝ,
      -((j.val + 2 : ℕ) : ℝ) < x ∧ x < -((j.val + 1 : ℕ) : ℝ) ∧
      f.derivative.eval x = 0 ∧
      ∀ y ∈ Set.Icc (-((j.val + 2 : ℕ) : ℝ)) (-((j.val + 1 : ℕ) : ℝ)),
        |f.eval y| ≤ |f.eval x| := by
    intro j
    set a : ℝ := -((j.val + 2 : ℕ) : ℝ)
    set b : ℝ := -((j.val + 1 : ℕ) : ℝ)
    have hab : a < b := by dsimp only [a, b]; push_cast; linarith
    obtain ⟨x, hx_mem, hx_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨a, Set.left_mem_Icc.mpr hab.le⟩ (f.continuous.abs).continuousOn
    have hx_max' : ∀ y ∈ Set.Icc a b, |f.eval y| ≤ |f.eval x| := fun y hy => hx_max hy
    have hmid_ne : f.eval ((a + b) / 2) ≠ 0 := by
      dsimp only [f]
      rw [risingBlockPoly_eval, Finset.prod_ne_zero_iff]
      intro i _ h0
      dsimp only [a, b] at h0
      push_cast at h0
      have h2i : (2 * (i : ℝ)) = 2 * (j.val : ℝ) + 3 := by linarith
      have h2i_nat : 2 * i = 2 * j.val + 3 := by exact_mod_cast h2i
      omega
    have hfx_ne : f.eval x ≠ 0 := by
      intro h0
      have hle : |f.eval ((a + b) / 2)| ≤ |f.eval x| := hx_max' _ ⟨by linarith, by linarith⟩
      rw [h0, abs_zero] at hle
      exact hmid_ne (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
    have hfa : f.eval a = 0 :=
      risingBlockPoly_eval_neg_int k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hfb : f.eval b = 0 :=
      risingBlockPoly_eval_neg_int k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hx_gt : a < x := lt_of_le_of_ne hx_mem.1 (by rintro rfl; exact hfx_ne hfa)
    have hx_lt : x < b := lt_of_le_of_ne hx_mem.2 (by rintro rfl; exact hfx_ne hfb)
    have hderiv0 : f.derivative.eval x = 0 := by
      have hd : deriv (fun y => f.eval y) x = f.derivative.eval x := by
        have h := Polynomial.hasDerivAt_aeval (𝕜 := ℝ) f x
        have hfun : (fun z : ℝ => Polynomial.aeval z f) = (fun z : ℝ => f.eval z) := by
          ext z; rw [Polynomial.aeval_def, Algebra.algebraMap_self]; rfl
        have hval : Polynomial.aeval x f.derivative = f.derivative.eval x := by
          rw [Polynomial.aeval_def, Algebra.algebraMap_self]; rfl
        rw [hfun, hval] at h
        exact h.deriv
      rw [← hd]
      have hnhds : Set.Icc a b ∈ nhds x := Icc_mem_nhds hx_gt hx_lt
      rcases lt_or_gt_of_ne hfx_ne with hneg | hpos
      · have hmin : IsLocalMin (fun y => f.eval y) x := by
          refine Filter.mem_of_superset hnhds fun y hy => ?_
          show f.eval x ≤ f.eval y
          have hle : |f.eval y| ≤ |f.eval x| := hx_max' y hy
          rw [abs_of_neg hneg] at hle
          have := neg_le_abs (f.eval y)
          linarith
        exact hmin.deriv_eq_zero
      · have hmax : IsLocalMax (fun y => f.eval y) x := by
          refine Filter.mem_of_superset hnhds fun y hy => ?_
          show f.eval y ≤ f.eval x
          have hle : |f.eval y| ≤ |f.eval x| := hx_max' y hy
          rw [abs_of_pos hpos] at hle
          have := le_abs_self (f.eval y)
          linarith
        exact hmax.deriv_eq_zero
    exact ⟨x, hx_gt, hx_lt, hderiv0, hx_max'⟩
  choose c hc_gt hc_lt hc_deriv hc_max using hex_crit
  have hc_inj : Function.Injective c := by
    intro j₁ j₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : ((j₁.val + 2 : ℕ) : ℝ) ≤ ((j₂.val + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j₁.val + 2 ≤ j₂.val + 1)
      linarith [hc_lt j₂, hc_gt j₁]
    · have hle : ((j₂.val + 2 : ℕ) : ℝ) ≤ ((j₁.val + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j₂.val + 2 ≤ j₁.val + 1)
      linarith [hc_lt j₁, hc_gt j₂]
  have hc_val_ne : ∀ j, f.eval (c j) ≠ 0 := by
    intro j
    dsimp only [f]
    rw [risingBlockPoly_eval, Finset.prod_ne_zero_iff]
    intro i _ h0
    have hci : c j = -(i : ℝ) := by linarith
    have hgt := hc_gt j; have hlt := hc_lt j; rw [hci] at hgt hlt
    have h1 : j.val + 1 < i := by exact_mod_cast (by push_cast at hlt ⊢; linarith : ((j.val + 1 : ℕ) : ℝ) < (i : ℝ))
    have h2 : i < j.val + 2 := by exact_mod_cast (by push_cast at hgt ⊢; linarith : (i : ℝ) < ((j.val + 2 : ℕ) : ℝ))
    omega
  -- Step 2: Factor `f.derivative = C k * ∏ j, (X - C (c j))`
  have hf'_eq : f.derivative = C (k : ℝ) * ∏ j : Fin (k - 1), (X - C (c j)) := by
    have hprod_dvd : (∏ j : Fin (k - 1), (X - C (c j))) ∣ f.derivative := by
      have hind : ∀ s : Finset (Fin (k - 1)), (∏ j ∈ s, (X - C (c j))) ∣ f.derivative := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a u hau ih =>
          rw [Finset.prod_insert hau]
          have ha_dvd : (X - C (c a)) ∣ f.derivative := Polynomial.dvd_iff_isRoot.mpr (hc_deriv a)
          have hcop : IsCoprime (X - C (c a)) (∏ j ∈ u, (X - C (c j))) := by
            refine IsCoprime.prod_right fun j hj => ?_
            have hd_ne : c j - c a ≠ 0 := sub_ne_zero.mpr fun h => hau (hc_inj h.symm ▸ hj)
            refine ⟨C (c j - c a)⁻¹, -C (c j - c a)⁻¹, ?_⟩
            have : C (c j - c a)⁻¹ * (X - C (c a)) + (-C (c j - c a)⁻¹) * (X - C (c j)) =
                C ((c j - c a)⁻¹ * (c j - c a)) := by simp only [map_mul, map_sub]; ring
            rw [this, inv_mul_cancel₀ hd_ne, map_one]
          exact hcop.mul_dvd ha_dvd ih
      exact hind Finset.univ
    rcases hprod_dvd with ⟨q, hq⟩
    have hf_deg : f.natDegree = k := risingBlockPoly_natDegree ℝ k
    have hf_mon : f.Monic := risingBlockPoly_monic ℝ k
    have hf'_lc : f.derivative.coeff (k - 1) = (k : ℝ) := by
      have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ k)
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ k), hcast]
      have hlc : f.coeff k = 1 := by rw [← hf_deg]; exact hf_mon.leadingCoeff
      rw [hlc, one_mul]
    have hf'_ne : f.derivative ≠ 0 := by
      intro h0; rw [h0, Polynomial.coeff_zero] at hf'_lc
      exact Nat.cast_ne_zero.mpr (by omega : k ≠ 0) hf'_lc.symm
    have hq_ne : q ≠ 0 := fun h0 => hf'_ne (by rw [hq, h0, mul_zero])
    have hprod_mon : (∏ j : Fin (k - 1), (X - C (c j))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
    have hprod_deg : (∏ j : Fin (k - 1), (X - C (c j))).natDegree = k - 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)]; simp
    have hf'_deg : f.derivative.natDegree ≤ k - 1 := by
      have := Polynomial.natDegree_derivative_lt (by omega : f.natDegree ≠ 0)
      omega
    have hq_deg0 : q.natDegree = 0 := by
      have hm := Polynomial.natDegree_mul hprod_mon.ne_zero hq_ne
      rw [← hq, hprod_deg] at hm
      omega
    have hq_C : q = C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg0
    have hq0 : q.coeff 0 = (k : ℝ) := by
      have hc := congrArg (fun P => P.coeff (k - 1)) hq
      rw [hq_C, mul_comm, Polynomial.coeff_C_mul, hf'_lc] at hc
      have hlc : (∏ j : Fin (k - 1), (X - C (c j))).coeff (k - 1) = 1 := by
        have := hprod_mon.coeff_natDegree
        rwa [hprod_deg] at this
      rw [hlc, mul_one] at hc
      exact hc.symm
    rw [hq, hq_C, hq0, mul_comm]
  -- Step 3: Exact reflection symmetry `c (k - 2 - j) = -(k + 1) - c j`
  have hc_symm : ∀ j : Fin (k - 1),
      c ⟨k - 2 - j.val, by omega⟩ = -((k + 1 : ℕ) : ℝ) - c j := by
    intro j
    set y : ℝ := -((k + 1 : ℕ) : ℝ) - c j
    have hy_deriv : f.derivative.eval y = 0 := risingBlockPoly_deriv_symm_zero k (hc_deriv j)
    rw [hf'_eq, eval_mul, eval_C, Polynomial.eval_prod] at hy_deriv
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hprod0 : ∏ i : Fin (k - 1), (X - C (c i)).eval y = 0 :=
      (mul_eq_zero.mp hy_deriv).resolve_left hk_ne
    rw [Finset.prod_eq_zero_iff] at hprod0
    obtain ⟨m, _, hm⟩ := hprod0
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hm
    have hy_gt : -(((k - 2 - j.val) + 2 : ℕ) : ℝ) < y := by
      have hlt := hc_lt j
      have hcast : ((k - 2 - j.val + 2 : ℕ) : ℝ) + ((j.val + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k - 2 - j.val + 2 + (j.val + 1) = k + 1)
      dsimp only [y]; linarith
    have hy_lt : y < -(((k - 2 - j.val) + 1 : ℕ) : ℝ) := by
      have hgt := hc_gt j
      have hcast : ((k - 2 - j.val + 1 : ℕ) : ℝ) + ((j.val + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k - 2 - j.val + 1 + (j.val + 2) = k + 1)
      dsimp only [y]; linarith
    rw [hm] at hy_gt hy_lt
    have hm_eq : m.val = k - 2 - j.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((m.val + 2 : ℕ) : ℝ) ≤ (((k - 2 - j.val) + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : m.val + 2 ≤ k - 2 - j.val + 1)
        linarith [hc_gt m]
      · have hle : (((k - 2 - j.val) + 2 : ℕ) : ℝ) ≤ ((m.val + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : k - 2 - j.val + 2 ≤ m.val + 1)
        linarith [hc_lt m]
    have hfin : (⟨k - 2 - j.val, by omega⟩ : Fin (k - 1)) = m := Fin.ext hm_eq.symm
    rw [hfin, ← hm]
  have hf_symm : ∀ j : Fin (k - 1),
      f.eval (c ⟨k - 2 - j.val, by omega⟩) = (-1 : ℝ) ^ k * f.eval (c j) := by
    intro j
    rw [hc_symm j]
    exact risingBlockPoly_symm k (c j)
  -- Step 4: Exact sign alternation `0 < (-1)^(j + 1) * f(c j)`
  have hsign : ∀ j : Fin (k - 1), 0 < (-1 : ℝ) ^ (j.val + 1) * f.eval (c j) := by
    intro j
    dsimp only [f]
    rw [risingBlockPoly_eval]
    have hsplit : Finset.Icc 1 k = Finset.Icc 1 (j.val + 1) ∪ Finset.Icc (j.val + 2) k := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (j.val + 1)) (Finset.Icc (j.val + 2) k) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega
    rw [hsplit, Finset.prod_union hdisj, ← mul_assoc]
    have hneg_part : (-1 : ℝ) ^ (j.val + 1) * ∏ i ∈ Finset.Icc 1 (j.val + 1), (c j + (i : ℝ)) =
        ∏ i ∈ Finset.Icc 1 (j.val + 1), (-(c j + (i : ℝ))) := by
      have h1 : (-1 : ℝ) ^ (j.val + 1) = ∏ _i ∈ Finset.Icc 1 (j.val + 1), (-1 : ℝ) := by simp
      rw [h1, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => by ring
    rw [hneg_part]
    refine mul_pos (Finset.prod_pos fun i hi => ?_) (Finset.prod_pos fun i hi => ?_)
    · have hi_b := Finset.mem_Icc.mp hi
      have hle : (i : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) := by exact_mod_cast hi_b.2
      linarith [hc_lt j]
    · have hi_b := Finset.mem_Icc.mp hi
      have hle : ((j.val + 2 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi_b.1
      linarith [hc_gt j]
  -- Step 5: Adjacent strict step `|f(c (j + 1))| < |f(c j)|` for `j + 1 ≤ (k - 2) / 2`!
  have hstep : ∀ j : ℕ, (hj : j + 1 ≤ (k - 2) / 2) →
      |f.eval (c ⟨j + 1, by omega⟩)| < |f.eval (c ⟨j, by omega⟩)| := by
    intro j hj
    set j1 : Fin (k - 1) := ⟨j + 1, by omega⟩
    set j0 : Fin (k - 1) := ⟨j, by omega⟩
    set x : ℝ := c j1 + 1
    have hx_gt : -((j + 2 : ℕ) : ℝ) < x := by
      have h1 := hc_gt j1
      dsimp only [j1, x] at h1 ⊢; push_cast at h1 ⊢; linarith
    have hx_lt : x < -((j + 1 : ℕ) : ℝ) := by
      have h1 := hc_lt j1
      dsimp only [j1, x] at h1 ⊢; push_cast at h1 ⊢; linarith
    have hcj1_ge : -((k + 1 : ℕ) : ℝ) / 2 ≤ c j1 := by
      by_cases hmid : 2 * (j + 1) = k - 2
      · have hsym := hc_symm j1
        have hfin : (⟨k - 2 - j1.val, by omega⟩ : Fin (k - 1)) = j1 := Fin.ext (by dsimp [j1]; omega)
        rw [hfin] at hsym
        linarith
      · have hlt_nat : 2 * (j + 1) < k - 2 := by omega
        have hgt := hc_gt j1
        have hle : ((j1.val + 2 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / 2 := by
          have : 2 * (j1.val + 2) ≤ k + 1 := by dsimp [j1]; omega
          have hR : (2 : ℝ) * ((j1.val + 2 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        linarith
    have hx_neg : x < 0 := by
      have : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 1)
      linarith
    have hxk_pos : 0 < x + (k : ℝ) := by
      dsimp only [x]; push_cast at hcj1_ge ⊢; linarith
    have hshift := risingBlockPoly_shift_sub_one k (by omega) x
    have hxsub : x - 1 = c j1 := by dsimp only [x]; ring
    rw [hxsub] at hshift
    have habs_eq : |x + (k : ℝ)| * |f.eval (c j1)| = |x| * |f.eval x| := by
      rw [← abs_mul, ← abs_mul]; exact congrArg abs hshift
    have hratio_lt : |x| < |x + (k : ℝ)| := by
      rw [abs_of_neg hx_neg, abs_of_pos hxk_pos]
      dsimp only [x]; push_cast at hcj1_ge ⊢; linarith
    have hfx_pos : 0 < |f.eval x| := by
      have hne : f.eval x ≠ 0 := by
        intro h0
        rw [h0, abs_zero, mul_zero] at habs_eq
        have hne1 : |x + (k : ℝ)| ≠ 0 := (abs_pos.mpr hxk_pos.ne').ne'
        have hne2 : |f.eval (c j1)| ≠ 0 := (abs_pos.mpr (hc_val_ne j1)).ne'
        exact mul_ne_zero hne1 hne2 habs_eq
      exact abs_pos.mpr hne
    have hlt_x : |f.eval (c j1)| < |f.eval x| := by
      have hpos_den : 0 < |x + (k : ℝ)| := abs_pos.mpr hxk_pos.ne'
      have h1 : |x + (k : ℝ)| * |f.eval (c j1)| < |x + (k : ℝ)| * |f.eval x| := by
        rw [habs_eq]
        exact mul_lt_mul_of_pos_right hratio_lt hfx_pos
      exact lt_of_mul_lt_mul_left h1 hpos_den.le
    have hle_j0 : |f.eval x| ≤ |f.eval (c j0)| := hc_max j0 x ⟨hx_gt.le, hx_lt.le⟩
    exact lt_of_lt_of_le hlt_x hle_j0
  have hmono : ∀ j₁ j₂ : Fin (k - 1), j₁.val < j₂.val → j₂.val ≤ (k - 2) / 2 →
      |f.eval (c j₂)| < |f.eval (c j₁)| := by
    intro j₁ j₂ hlt hle
    have hind : ∀ d : ℕ, ∀ a : ℕ, (ha : a + d + 1 ≤ (k - 2) / 2) →
        |f.eval (c ⟨a + d + 1, by omega⟩)| < |f.eval (c ⟨a, by omega⟩)| := by
      intro d
      induction d with
      | zero => intro a ha; exact hstep a ha
      | succ t ih =>
        intro a ha
        have h1 := hstep (a + t + 1) (by omega)
        have h2 := ih a (by omega)
        exact lt_trans h1 h2
    have hres := hind (j₂.val - j₁.val - 1) j₁.val (by omega)
    have h1 : (⟨j₁.val + (j₂.val - j₁.val - 1) + 1, by omega⟩ : Fin (k - 1)) = j₂ :=
      Fin.ext (by dsimp; omega)
    have h2 : (⟨j₁.val, by omega⟩ : Fin (k - 1)) = j₁ := Fin.ext rfl
    rwa [h1, h2] at hres
  -- Helper folding any index `i : Fin (k - 1)` into `[0, (k - 2) / 2]` preserving `|f(c i)|`!
  have hfold : ∀ i : Fin (k - 1), ∃ i' : Fin (k - 1),
      i'.val ≤ (k - 2) / 2 ∧ (i' = i ∨ i'.val + i.val = k - 2) ∧ |f.eval (c i')| = |f.eval (c i)| := by
    intro i
    have hi_lt := i.isLt
    by_cases hi : i.val ≤ (k - 2) / 2
    · exact ⟨i, hi, Or.inl rfl, rfl⟩
    · refine ⟨⟨k - 2 - i.val, by omega⟩, by dsimp; omega, Or.inr (by dsimp; omega), ?_⟩
      rw [hf_symm i, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  -- Step 6: Odd `k` injectivity & Even `k` exact 2-to-1 + non-opposition
  have hodd_inj : Odd k → Function.Injective (fun j : Fin (k - 1) => f.eval (c j)) := by
    intro hodd i j heq
    obtain ⟨i', hi'_le, hi'_or, hi'_abs⟩ := hfold i
    obtain ⟨j', hj'_le, hj'_or, hj'_abs⟩ := hfold j
    have habs_eq : |f.eval (c i')| = |f.eval (c j')| := by
      rw [hi'_abs, hj'_abs]; exact congrArg abs heq
    have hij' : i' = j' := by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · linarith [hmono i' j' hlt hj'_le]
      · linarith [hmono j' i' hgt hi'_le]
    subst hij'
    have hsym_or : i = j ∨ j = ⟨k - 2 - i.val, by omega⟩ := by
      rcases hi'_or with rfl | hi_sum <;> rcases hj'_or with rfl | hj_sum
      · exact Or.inl rfl
      · exact Or.inr (Fin.ext (by dsimp; omega))
      · exact Or.inr (Fin.ext (by dsimp; omega))
      · exact Or.inl (Fin.ext (by omega))
    rcases hsym_or with h | h
    · exact h
    · exfalso
      rw [h] at heq
      have hsym := hf_symm i
      rw [hodd.neg_one_pow] at hsym
      have h0 : f.eval (c i) = 0 := by linarith
      exact hc_val_ne i h0
  have heven_prop : Even k → ∀ i j : Fin (k - 1),
      (f.eval (c i) = f.eval (c j) → i = j ∨ i.val + j.val = k - 2) ∧
      f.eval (c i) ≠ -f.eval (c j) := by
    intro heven i j
    constructor
    · intro heq
      obtain ⟨i', hi'_le, hi'_or, hi'_abs⟩ := hfold i
      obtain ⟨j', hj'_le, hj'_or, hj'_abs⟩ := hfold j
      have habs_eq : |f.eval (c i')| = |f.eval (c j')| := by
        rw [hi'_abs, hj'_abs]; exact congrArg abs heq
      have hij' : i' = j' := by
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · linarith [hmono i' j' hlt hj'_le]
        · linarith [hmono j' i' hgt hi'_le]
      subst hij'
      rcases hi'_or with rfl | hi_sum <;> rcases hj'_or with rfl | hj_sum
      · exact Or.inl rfl
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
      · exact Or.inl (Fin.ext (by omega))
    · intro hneg
      obtain ⟨i', hi'_le, hi'_or, hi'_abs⟩ := hfold i
      obtain ⟨j', hj'_le, hj'_or, hj'_abs⟩ := hfold j
      have habs_eq : |f.eval (c i')| = |f.eval (c j')| := by
        rw [hi'_abs, hj'_abs, ← abs_neg (f.eval (c j))]
        exact congrArg abs hneg
      have hij' : i' = j' := by
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · linarith [hmono i' j' hlt hj'_le]
        · linarith [hmono j' i' hgt hi'_le]
      subst hij'
      have hsame_val : f.eval (c i) = f.eval (c j) := by
        have hi_v : f.eval (c i') = f.eval (c i) := by
          rcases hi'_or with rfl | hi_sum
          · rfl
          · have hfin : i' = ⟨k - 2 - i.val, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hfin, hf_symm i, heven.neg_one_pow, one_mul]
        have hj_v : f.eval (c i') = f.eval (c j) := by
          rcases hj'_or with rfl | hj_sum
          · rfl
          · have hfin : i' = ⟨k - 2 - j.val, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hfin, hf_symm j, heven.neg_one_pow, one_mul]
        exact hi_v.symm.trans hj_v
      have h0 : f.eval (c j) = 0 := by linarith
      exact hc_val_ne j h0
  exact ⟨c, hc_inj, fun j => ⟨hc_gt j, hc_lt j⟩, hc_deriv, hc_val_ne, hc_max, hf'_eq,
    hc_symm, hf_symm, hsign, hmono, hodd_inj, heven_prop⟩

/-- Centered even product identity:
`f_{2r}(-r - 1/2 - u) = ∏_{j=1}^r (u^2 - (j - 1/2)^2)` (up to sign `(-1)^r`, so exact in `|·|`)! -/
lemma risingBlockPoly_even_centered_abs (r : ℕ) (u : ℝ) :
    |(risingBlockPoly ℝ (2 * r)).eval (-(r : ℝ) - 1 / 2 - u)| =
      ∏ j ∈ Finset.Icc 1 r, |u ^ 2 - ((j : ℝ) - 1 / 2) ^ 2| := by
  rw [risingBlockPoly_eval, Finset.abs_prod]
  have hsplit : Finset.Icc 1 (2 * r) = Finset.Icc 1 r ∪ Finset.Icc (r + 1) (2 * r) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 r) (Finset.Icc (r + 1) (2 * r)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega
  rw [hsplit, Finset.prod_union hdisj]
  have hleft : ∏ i ∈ Finset.Icc 1 r, |-(r : ℝ) - 1 / 2 - u + (i : ℝ)| =
      ∏ j ∈ Finset.Icc 1 r, |u + ((j : ℝ) - 1 / 2)| := by
    refine Finset.prod_bij (fun i _ => r + 1 - i) ?_ ?_ ?_ ?_
    · intro i hi; have := Finset.mem_Icc.mp hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i₁ hi₁ i₂ hi₂ heq; have := Finset.mem_Icc.mp hi₁; have := Finset.mem_Icc.mp hi₂; omega
    · intro j hj; have := Finset.mem_Icc.mp hj
      exact ⟨r + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      have := Finset.mem_Icc.mp hi
      have hcast : ((r + 1 - i : ℕ) : ℝ) = (r : ℝ) + 1 - (i : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast, ← abs_neg]
      congr 1; ring
  have hright : ∏ i ∈ Finset.Icc (r + 1) (2 * r), |-(r : ℝ) - 1 / 2 - u + (i : ℝ)| =
      ∏ j ∈ Finset.Icc 1 r, |u - ((j : ℝ) - 1 / 2)| := by
    refine Finset.prod_bij (fun i _ => i - r) ?_ ?_ ?_ ?_
    · intro i hi; have := Finset.mem_Icc.mp hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i₁ hi₁ i₂ hi₂ heq; have := Finset.mem_Icc.mp hi₁; have := Finset.mem_Icc.mp hi₂; omega
    · intro j hj; have := Finset.mem_Icc.mp hj
      exact ⟨r + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      have := Finset.mem_Icc.mp hi
      have hcast : ((i - r : ℕ) : ℝ) = (i : ℝ) - (r : ℝ) := Nat.cast_sub (by omega)
      rw [hcast, ← abs_neg]
      congr 1; ring
  rw [hleft, hright, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← abs_mul]
  congr 1; ring

/-- **Theorem 12.9 (100% Unconditional — Even-Pair Outer/Inner Critical-Value Ratio Inequality)**:
For EVERY `r ≥ 2`, letting `cl` and `ck` be the ordered critical points of `f_{2r}` and
`f_{2r + 2}` respectively:
`|f_{2r + 2}(ck 0)| * |f_{2r}(cl (r - 1))| > |f_{2r + 2}(ck (r - 1))| * |f_{2r}(cl 0)|`! -/
theorem risingBlockPoly_even_pair_ratio_gt {r : ℕ} (hr : 2 ≤ r)
    {cl : Fin (2 * r - 1) → ℝ} {ck : Fin (2 * r + 1) → ℝ}
    (hcl_bounds : ∀ j, -((j.val + 2 : ℕ) : ℝ) < cl j ∧ cl j < -((j.val + 1 : ℕ) : ℝ))
    (hcl_symm : ∀ j, cl ⟨2 * r - 2 - j.val, by omega⟩ = -((2 * r + 1 : ℕ) : ℝ) - cl j)
    (hck_bounds : ∀ j, -((j.val + 2 : ℕ) : ℝ) < ck j ∧ ck j < -((j.val + 1 : ℕ) : ℝ))
    (hck_max : ∀ j, ∀ y ∈ Set.Icc (-((j.val + 2 : ℕ) : ℝ)) (-((j.val + 1 : ℕ) : ℝ)),
      |(risingBlockPoly ℝ (2 * r + 2)).eval y| ≤ |(risingBlockPoly ℝ (2 * r + 2)).eval (ck j)|) :
    |(risingBlockPoly ℝ (2 * r + 2)).eval (ck ⟨r - 1, by omega⟩)| *
        |(risingBlockPoly ℝ (2 * r)).eval (cl ⟨0, by omega⟩)| <
      |(risingBlockPoly ℝ (2 * r + 2)).eval (ck ⟨0, by omega⟩)| *
        |(risingBlockPoly ℝ (2 * r)).eval (cl ⟨r - 1, by omega⟩)| := by
  set fl := risingBlockPoly ℝ (2 * r)
  set fk := risingBlockPoly ℝ (2 * r + 2)
  -- 1. Exact center of `f_{2r}`: `cl (r - 1) = -r - 1/2`
  have hcl_mid : cl ⟨r - 1, by omega⟩ = -(r : ℝ) - 1 / 2 := by
    have hsym := hcl_symm ⟨r - 1, by omega⟩
    have hfin : (⟨2 * r - 2 - (r - 1), by omega⟩ : Fin (2 * r - 1)) = ⟨r - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hfin] at hsym
    have h2r1 : ((2 * r + 1 : ℕ) : ℝ) = 2 * (r : ℝ) + 1 := by push_cast; ring
    rw [h2r1] at hsym
    linarith
  -- 2. Outer lower bound: `|fk(ck 0)| > 2r(2r - 1) * |fl(cl 0)|`
  have houter : (2 * (r : ℝ) * (2 * (r : ℝ) - 1)) * |fl.eval (cl ⟨0, by omega⟩)| <
      |fk.eval (ck ⟨0, by omega⟩)| := by
    have hcl0_b := hcl_bounds ⟨0, by omega⟩
    dsimp only at hcl0_b
    have hmem : cl ⟨0, by omega⟩ ∈ Set.Icc (-((0 + 2 : ℕ) : ℝ)) (-((0 + 1 : ℕ) : ℝ)) :=
      ⟨hcl0_b.1.le, hcl0_b.2.le⟩
    have hmax0 : |fk.eval (cl ⟨0, by omega⟩)| ≤ |fk.eval (ck ⟨0, by omega⟩)| :=
      hck_max ⟨0, by omega⟩ (cl ⟨0, by omega⟩) hmem
    have hprod_id : fk.eval (cl ⟨0, by omega⟩) =
        (cl ⟨0, by omega⟩ + ((2 * r + 1 : ℕ) : ℝ)) *
          (cl ⟨0, by omega⟩ + ((2 * r + 2 : ℕ) : ℝ)) * fl.eval (cl ⟨0, by omega⟩) := by
      dsimp only [fk, fl]
      rw [risingBlockPoly_eval, risingBlockPoly_eval]
      have h1 : Finset.Icc 1 (2 * r + 2) =
          insert (2 * r + 2) (insert (2 * r + 1) (Finset.Icc 1 (2 * r))) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
      ring
    have hfl0_pos : 0 < |fl.eval (cl ⟨0, by omega⟩)| := by
      refine abs_pos.mpr ?_
      dsimp only [fl]
      rw [risingBlockPoly_eval, Finset.prod_ne_zero_iff]
      intro i hi h0
      have h2 : cl ⟨0, by omega⟩ = -(i : ℝ) := by linarith
      rw [h2] at hcl0_b
      have hi_lt : i < 2 := by exact_mod_cast (by push_cast at hcl0_b; linarith : (i : ℝ) < 2)
      have hi_gt : 1 < i := by exact_mod_cast (by push_cast at hcl0_b; linarith : (1 : ℝ) < (i : ℝ))
      omega
    have hf1 : 2 * (r : ℝ) - 1 < cl ⟨0, by omega⟩ + ((2 * r + 1 : ℕ) : ℝ) := by
      push_cast at hcl0_b ⊢; linarith
    have hf2 : 2 * (r : ℝ) < cl ⟨0, by omega⟩ + ((2 * r + 2 : ℕ) : ℝ) := by
      push_cast at hcl0_b ⊢; linarith
    have hpos1 : 0 < 2 * (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    have hpos2 : 0 < 2 * (r : ℝ) := by positivity
    have hmul_gt : 2 * (r : ℝ) * (2 * (r : ℝ) - 1) <
        (cl ⟨0, by omega⟩ + ((2 * r + 1 : ℕ) : ℝ)) *
          (cl ⟨0, by omega⟩ + ((2 * r + 2 : ℕ) : ℝ)) := by nlinarith
    have habs_val : |fk.eval (cl ⟨0, by omega⟩)| =
        ((cl ⟨0, by omega⟩ + ((2 * r + 1 : ℕ) : ℝ)) *
          (cl ⟨0, by omega⟩ + ((2 * r + 2 : ℕ) : ℝ))) * |fl.eval (cl ⟨0, by omega⟩)| := by
      rw [hprod_id, abs_mul, abs_of_pos (by nlinarith)]
    calc
      (2 * (r : ℝ) * (2 * (r : ℝ) - 1)) * |fl.eval (cl ⟨0, by omega⟩)|
          < ((cl ⟨0, by omega⟩ + ((2 * r + 1 : ℕ) : ℝ)) *
              (cl ⟨0, by omega⟩ + ((2 * r + 2 : ℕ) : ℝ))) * |fl.eval (cl ⟨0, by omega⟩)| :=
            mul_lt_mul_of_pos_right hmul_gt hfl0_pos
      _ = |fk.eval (cl ⟨0, by omega⟩)| := habs_val.symm
      _ ≤ |fk.eval (ck ⟨0, by omega⟩)| := hmax0
  -- 3. Inner upper bound: `|fk(ck (r - 1))| < (16 / 9) * r * (r + 1) * |fl(cl (r - 1))|`
  have hinner : |fk.eval (ck ⟨r - 1, by omega⟩)| <
      ((16 / 9 : ℝ) * (r : ℝ) * ((r : ℝ) + 1)) * |fl.eval (cl ⟨r - 1, by omega⟩)| := by
    set u : ℝ := -((r + 1 : ℕ) : ℝ) - 1 / 2 - ck ⟨r - 1, by omega⟩
    have hck_b := hck_bounds ⟨r - 1, by omega⟩
    dsimp only at hck_b
    have hsub : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r)]; norm_num
    have hu_gt : (-3 / 2 : ℝ) < u := by
      dsimp only [u]; push_cast at hck_b ⊢; rw [hsub] at hck_b; linarith
    have hu_lt : u < (-1 / 2 : ℝ) := by
      dsimp only [u]; push_cast at hck_b ⊢; rw [hsub] at hck_b; linarith
    have hu2_gt : (1 / 4 : ℝ) < u ^ 2 := by nlinarith
    have hu2_lt : u ^ 2 < (9 / 4 : ℝ) := by nlinarith
    have hfk_abs : |fk.eval (ck ⟨r - 1, by omega⟩)| =
        ∏ j ∈ Finset.Icc 1 (r + 1), |u ^ 2 - ((j : ℝ) - 1 / 2) ^ 2| := by
      have h1 := risingBlockPoly_even_centered_abs (r + 1) u
      have harg : -((r + 1 : ℕ) : ℝ) - 1 / 2 - u = ck ⟨r - 1, by omega⟩ := by dsimp only [u]; ring
      have hdeg : 2 * (r + 1) = 2 * r + 2 := by omega
      rw [harg, hdeg] at h1
      exact h1
    have hfl_abs : |fl.eval (cl ⟨r - 1, by omega⟩)| =
        ∏ j ∈ Finset.Icc 1 r, ((j : ℝ) - 1 / 2) ^ 2 := by
      have h1 := risingBlockPoly_even_centered_abs r 0
      rw [sub_zero, ← hcl_mid] at h1
      rw [h1]
      refine Finset.prod_congr rfl fun j _ => by rw [zero_pow (by norm_num), zero_sub, abs_neg, abs_of_nonneg (sq_nonneg _)]
    have hsplit_k : Finset.Icc 1 (r + 1) =
        insert (r + 1) (insert 1 (insert 2 (Finset.Icc 3 r))) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplit_l : Finset.Icc 1 r = insert 1 (insert 2 (Finset.Icc 3 r)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hfk_abs, hfl_abs, hsplit_k, hsplit_l]
    rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.prod_insert (by simp only [Finset.mem_Icc]; omega),
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
    have hmid_le : ∏ j ∈ Finset.Icc 3 r, |u ^ 2 - ((j : ℝ) - 1 / 2) ^ 2| ≤
        ∏ j ∈ Finset.Icc 3 r, ((j : ℝ) - 1 / 2) ^ 2 := by
      have hind : ∀ s : Finset ℕ, (∀ j ∈ s, 3 ≤ j) →
          ∏ j ∈ s, |u ^ 2 - ((j : ℝ) - 1 / 2) ^ 2| ≤ ∏ j ∈ s, ((j : ℝ) - 1 / 2) ^ 2 := by
        intro s hs
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a t hat ih =>
          rw [Finset.prod_insert hat, Finset.prod_insert hat]
          have ha3 : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hs a (Finset.mem_insert_self a t)
          have hterm : |u ^ 2 - ((a : ℝ) - 1 / 2) ^ 2| ≤ ((a : ℝ) - 1 / 2) ^ 2 := by
            rw [abs_of_neg (by nlinarith)]; nlinarith
          exact mul_le_mul hterm (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))
            (Finset.prod_nonneg fun _ _ => abs_nonneg _) (sq_nonneg _)
      exact hind (Finset.Icc 3 r) fun j hj => (Finset.mem_Icc.mp hj).1
    have hmid_pos : 0 < ∏ j ∈ Finset.Icc 3 r, ((j : ℝ) - 1 / 2) ^ 2 := by
      refine Finset.prod_pos fun j hj => ?_
      have hj_b := Finset.mem_Icc.mp hj
      have hj3 : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_b.1
      exact sq_pos_of_pos (by linarith)
    have h12 : |u ^ 2 - ((1 : ℕ) - 1 / 2 : ℝ) ^ 2| * |u ^ 2 - ((2 : ℕ) - 1 / 2 : ℝ) ^ 2| ≤
        (16 / 9 : ℝ) * (((1 : ℕ) - 1 / 2 : ℝ) ^ 2 * ((2 : ℕ) - 1 / 2 : ℝ) ^ 2) := by
      push_cast
      rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]
      nlinarith [sq_nonneg (u ^ 2 - 5 / 4)]
    have hr1 : |u ^ 2 - (((r + 1 : ℕ) : ℝ) - 1 / 2) ^ 2| < (r : ℝ) * ((r : ℝ) + 1) := by
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      push_cast
      rw [abs_of_neg (by nlinarith)]
      nlinarith
    have htop_pos : 0 < ((1 : ℕ) - 1 / 2 : ℝ) ^ 2 * ((2 : ℕ) - 1 / 2 : ℝ) ^ 2 *
        ∏ j ∈ Finset.Icc 3 r, ((j : ℝ) - 1 / 2) ^ 2 := by
      have h1 : (0 : ℝ) < ((1 : ℕ) - 1 / 2 : ℝ) ^ 2 * ((2 : ℕ) - 1 / 2 : ℝ) ^ 2 := by norm_num
      exact mul_pos h1 hmid_pos
    have hprod_le : |u ^ 2 - ((1 : ℕ) - 1 / 2 : ℝ) ^ 2| * |u ^ 2 - ((2 : ℕ) - 1 / 2 : ℝ) ^ 2| *
        ∏ j ∈ Finset.Icc 3 r, |u ^ 2 - ((j : ℝ) - 1 / 2) ^ 2| ≤
        (16 / 9 : ℝ) * (((1 : ℕ) - 1 / 2 : ℝ) ^ 2 * ((2 : ℕ) - 1 / 2 : ℝ) ^ 2 *
          ∏ j ∈ Finset.Icc 3 r, ((j : ℝ) - 1 / 2) ^ 2) := by
      have h1 := mul_le_mul h12 hmid_le (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
      linarith
    have htop_gt : |u ^ 2 - (((r + 1 : ℕ) : ℝ) - 1 / 2) ^ 2| *
        (|u ^ 2 - ((1 : ℕ) - 1 / 2 : ℝ) ^ 2| * |u ^ 2 - ((2 : ℕ) - 1 / 2 : ℝ) ^ 2| *
          ∏ j ∈ Finset.Icc 3 r, |u ^ 2 - ((j : ℝ) - 1 / 2) ^ 2|) <
        ((r : ℝ) * ((r : ℝ) + 1)) *
          ((16 / 9 : ℝ) * (((1 : ℕ) - 1 / 2 : ℝ) ^ 2 * ((2 : ℕ) - 1 / 2 : ℝ) ^ 2 *
            ∏ j ∈ Finset.Icc 3 r, ((j : ℝ) - 1 / 2) ^ 2)) := by
      calc
        |u ^ 2 - (((r + 1 : ℕ) : ℝ) - 1 / 2) ^ 2| *
            (|u ^ 2 - ((1 : ℕ) - 1 / 2 : ℝ) ^ 2| * |u ^ 2 - ((2 : ℕ) - 1 / 2 : ℝ) ^ 2| *
              ∏ j ∈ Finset.Icc 3 r, |u ^ 2 - ((j : ℝ) - 1 / 2) ^ 2|)
            ≤ |u ^ 2 - (((r + 1 : ℕ) : ℝ) - 1 / 2) ^ 2| *
                ((16 / 9 : ℝ) * (((1 : ℕ) - 1 / 2 : ℝ) ^ 2 * ((2 : ℕ) - 1 / 2 : ℝ) ^ 2 *
                  ∏ j ∈ Finset.Icc 3 r, ((j : ℝ) - 1 / 2) ^ 2)) :=
              mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)
        _ < ((r : ℝ) * ((r : ℝ) + 1)) *
              ((16 / 9 : ℝ) * (((1 : ℕ) - 1 / 2 : ℝ) ^ 2 * ((2 : ℕ) - 1 / 2 : ℝ) ^ 2 *
                ∏ j ∈ Finset.Icc 3 r, ((j : ℝ) - 1 / 2) ^ 2)) :=
              mul_lt_mul_of_pos_right hr1 (by positivity)
    linarith
  -- 4. Compare `2r(2r - 1) > (16/9) r(r + 1)` for all `r ≥ 2`!
  have hcoef : (16 / 9 : ℝ) * (r : ℝ) * ((r : ℝ) + 1) < 2 * (r : ℝ) * (2 * (r : ℝ) - 1) := by
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  have hfl_mid_pos : 0 < |fl.eval (cl ⟨r - 1, by omega⟩)| := by
    rw [hcl_mid]
    have h1 := risingBlockPoly_even_centered_abs r 0
    rw [sub_zero] at h1
    rw [h1]
    refine Finset.prod_pos fun j hj => ?_
    have hj_b := Finset.mem_Icc.mp hj
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_b.1
    rw [zero_pow (by norm_num), zero_sub, abs_neg, abs_of_nonneg (sq_nonneg _)]
    exact sq_pos_of_pos (by linarith)
  have hfl0_pos : 0 < |fl.eval (cl ⟨0, by omega⟩)| := by
    refine abs_pos.mpr ?_
    dsimp only [fl]
    rw [risingBlockPoly_eval, Finset.prod_ne_zero_iff]
    intro i _ h0
    have hcl0_b := hcl_bounds ⟨0, by omega⟩
    dsimp only at hcl0_b
    have h2 : cl ⟨0, by omega⟩ = -(i : ℝ) := by linarith
    rw [h2] at hcl0_b
    have hi_lt : i < 2 := by exact_mod_cast (by push_cast at hcl0_b; linarith : (i : ℝ) < 2)
    have hi_gt : 1 < i := by exact_mod_cast (by push_cast at hcl0_b; linarith : (1 : ℝ) < (i : ℝ))
    omega
  show |fk.eval (ck ⟨r - 1, by omega⟩)| * |fl.eval (cl ⟨0, by omega⟩)| <
    |fk.eval (ck ⟨0, by omega⟩)| * |fl.eval (cl ⟨r - 1, by omega⟩)|
  calc
    |fk.eval (ck ⟨r - 1, by omega⟩)| * |fl.eval (cl ⟨0, by omega⟩)|
        < (((16 / 9 : ℝ) * (r : ℝ) * ((r : ℝ) + 1)) * |fl.eval (cl ⟨r - 1, by omega⟩)|) *
            |fl.eval (cl ⟨0, by omega⟩)| := mul_lt_mul_of_pos_right hinner hfl0_pos
    _ < ((2 * (r : ℝ) * (2 * (r : ℝ) - 1)) * |fl.eval (cl ⟨0, by omega⟩)|) *
          |fl.eval (cl ⟨r - 1, by omega⟩)| := by
          have : 0 < |fl.eval (cl ⟨r - 1, by omega⟩)| * |fl.eval (cl ⟨0, by omega⟩)| :=
            mul_pos hfl_mid_pos hfl0_pos
          nlinarith
    _ < |fk.eval (ck ⟨0, by omega⟩)| * |fl.eval (cl ⟨r - 1, by omega⟩)| :=
          mul_lt_mul_of_pos_right houter hfl_mid_pos

/-- **Master Unconditional Critical-Value Overlap Dichotomy for ALL `k > ℓ ≥ 3` and `R > 0`**:
For ANY `k > ℓ ≥ 3` and ANY `R > 0`, letting `ck` and `cl` be the ordered critical points
of `f_k` and `f_ℓ` respectively, and letting:
- `r_l` = number of critical points `j` of `f_ℓ` whose value `f_ℓ(cl j)` is NOT in `R · CritVal(f_k)`,
- `r_k` = number of critical points `i` of `f_k` whose value `R · f_k(ck i)` is NOT in `CritVal(f_ℓ)`,
we ALWAYS have:
`(1 ≤ r_l ∧ l + Nat.gcd k l ≤ k * r_l) ∨ (1 ≤ r_k ∧ k + Nat.gcd k l ≤ l * r_k)`!
This single unconditional lemma drives BOTH cross-length curve non-rationality (Part III)
AND universal effective finiteness from `ATGTheoremB_Affine` (Part IV) with zero case loss! -/
theorem cross_length_critical_overlap_dichotomy {k l : ℕ} (hl : 3 ≤ l) (hkl : l < k)
    {R : ℝ} (hR : 0 < R) :
    ∃ (ck : Fin (k - 1) → ℝ) (cl : Fin (l - 1) → ℝ),
      Function.Injective ck ∧ Function.Injective cl ∧
      (∀ i, (risingBlockPoly ℝ k).derivative.eval (ck i) = 0) ∧
      (∀ j, (risingBlockPoly ℝ l).derivative.eval (cl j) = 0) ∧
      (∀ i, (risingBlockPoly ℝ k).eval (ck i) ≠ 0) ∧
      (∀ j, (risingBlockPoly ℝ l).eval (cl j) ≠ 0) ∧
      (risingBlockPoly ℝ k).derivative = C (k : ℝ) * ∏ i : Fin (k - 1), (X - C (ck i)) ∧
      (risingBlockPoly ℝ l).derivative = C (l : ℝ) * ∏ j : Fin (l - 1), (X - C (cl j)) ∧
      (let Ul := Finset.univ.filter (fun j : Fin (l - 1) =>
          ∀ i : Fin (k - 1), (risingBlockPoly ℝ l).eval (cl j) ≠ R * (risingBlockPoly ℝ k).eval (ck i))
       let Uk := Finset.univ.filter (fun i : Fin (k - 1) =>
          ∀ j : Fin (l - 1), R * (risingBlockPoly ℝ k).eval (ck i) ≠ (risingBlockPoly ℝ l).eval (cl j))
       (1 ≤ Ul.card ∧ l + Nat.gcd k l ≤ k * Ul.card) ∨
       (1 ≤ Uk.card ∧ k + Nat.gcd k l ≤ l * Uk.card)) := by
  classical
  obtain ⟨ck, hck_inj, hck_b, hck_deriv, hck_ne, hck_max, hfk'_eq, hck_symm, hfk_symm, _, hck_mono,
    hck_odd, hck_even⟩ := risingBlockPoly_critical_values_strict_unimodal (by omega : 3 ≤ k)
  obtain ⟨cl, hcl_inj, hcl_b, hcl_deriv, hcl_ne, _, hfl'_eq, hcl_symm, hfl_symm, _, hcl_mono,
    _, _⟩ := risingBlockPoly_critical_values_strict_unimodal hl
  refine ⟨ck, cl, hck_inj, hcl_inj, hck_deriv, hcl_deriv, hck_ne, hcl_ne, hfk'_eq, hfl'_eq, ?_⟩
  dsimp only
  set fk := risingBlockPoly ℝ k
  set fl := risingBlockPoly ℝ l
  set Ul := Finset.univ.filter (fun j : Fin (l - 1) => ∀ i : Fin (k - 1), fl.eval (cl j) ≠ R * fk.eval (ck i))
  set Uk := Finset.univ.filter (fun i : Fin (k - 1) => ∀ j : Fin (l - 1), R * fk.eval (ck i) ≠ fl.eval (cl j))
  -- Branch 1: If `1 ≤ Ul.card`, then `l + gcd(k, l) ≤ k ≤ k * Ul.card` immediately!
  by_cases hUl : 1 ≤ Ul.card
  · left
    refine ⟨hUl, ?_⟩
    have hgcd_le : Nat.gcd k l ≤ k - l := by
      have hd1 : Nat.gcd k l ∣ k := Nat.gcd_dvd_left k l
      have hd2 : Nat.gcd k l ∣ l := Nat.gcd_dvd_right k l
      exact Nat.le_of_dvd (by omega) (Nat.dvd_sub hd1 hd2)
    have h1 : k ≤ k * Ul.card := Nat.le_mul_of_pos_right k (by omega)
    omega
  · -- Branch 2: `Ul = ∅`, so EVERY critical value of `fl` equals `R * fk(ck i)` for some `i`!
    right
    have hUl0 : Ul.card = 0 := by omega
    have hall_l : ∀ j : Fin (l - 1), ∃ i : Fin (k - 1), fl.eval (cl j) = R * fk.eval (ck i) := by
      intro j
      by_contra hnone
      push Not at hnone
      have hmem : j ∈ Ul := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnone⟩
      have hpos : 0 < Ul.card := Finset.card_pos.mpr ⟨j, hmem⟩
      omega
    -- Matched set `Mk = univ \ Uk` has `Mk.card + Uk.card = k - 1`
    set Mk := Finset.univ.filter (fun i : Fin (k - 1) => ∃ j : Fin (l - 1), R * fk.eval (ck i) = fl.eval (cl j))
    have hMk_add : Mk.card + Uk.card = k - 1 := by
      have hcompl : Mk = Finset.univ \ Uk := by
        ext i
        simp only [Mk, Uk, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
        push Not; rfl
      rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      have hle : Uk.card ≤ k - 1 := by
        have := Finset.card_le_univ Uk; simpa using this
      omega
    set Sl : Finset ℝ := Finset.univ.image (fun j : Fin (l - 1) => fl.eval (cl j))
    have hSl_even_le : Even l → Sl.card ≤ l / 2 := by
      intro hev
      have hsub : Sl ⊆ (Finset.range (l / 2)).image
          (fun t => if h : t < l - 1 then fl.eval (cl ⟨t, h⟩) else 0) := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
        by_cases hj : j.val < l / 2
        · refine Finset.mem_image.mpr ⟨j.val, Finset.mem_range.mpr hj, ?_⟩
          simp [j.isLt]
        · refine Finset.mem_image.mpr ⟨l - 2 - j.val, Finset.mem_range.mpr (by omega), ?_⟩
          have hlt : l - 2 - j.val < l - 1 := by omega
          simp only [hlt, ↓reduceDIte]
          rw [hfl_symm j, hev.neg_one_pow, one_mul]
      exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))
    have hSl_le : Sl.card ≤ l - 1 :=
      le_trans Finset.card_image_le (by simp)
    -- Split by parity of `k` and `l`!
    rcases Nat.even_or_odd k with hk_ev | hk_odd
    · rcases Nat.even_or_odd l with hl_ev | hl_odd
      · -- Case (k even, l even): `k ≥ l + 2`!
        by_cases hk_ge4 : l + 4 ≤ k
        · -- Subcase `k ≥ l + 4`: each value in `Sl` has fiber size `≤ 2` in `Mk`, so `Mk.card ≤ 2 * (l / 2) = l`!
          have hMk_le : Mk.card ≤ 2 * Sl.card := by
            have hmaps : ∀ i ∈ Mk, R * fk.eval (ck i) ∈ Sl := by
              intro i hi
              rcases (Finset.mem_filter.mp hi).2 with ⟨j, hj⟩
              rw [hj]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
            have hsum := Finset.card_eq_sum_card_fiberwise hmaps
            rw [hsum]
            calc
              ∑ v ∈ Sl, (Mk.filter (fun i => R * fk.eval (ck i) = v)).card
                  ≤ ∑ _v ∈ Sl, 2 := by
                    refine Finset.sum_le_sum fun v _ => ?_
                    set Fv := Mk.filter (fun i => R * fk.eval (ck i) = v)
                    by_cases hne : Fv.Nonempty
                    · obtain ⟨i₀, hi₀⟩ := hne
                      have hsub : Fv ⊆ ({i₀, ⟨k - 2 - i₀.val, by omega⟩} : Finset (Fin (k - 1))) := by
                        intro i hi
                        have heq1 : R * fk.eval (ck i) = v := (Finset.mem_filter.mp hi).2
                        have heq0 : R * fk.eval (ck i₀) = v := (Finset.mem_filter.mp hi₀).2
                        have hfk_eq : fk.eval (ck i) = fk.eval (ck i₀) :=
                          mul_left_cancel₀ hR.ne' (heq1.trans heq0.symm)
                        rcases (hck_even hk_ev i i₀).1 hfk_eq with rfl | hsum_eq
                        · exact Finset.mem_insert_self _ _
                        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext (by dsimp; omega)))
                      exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
                    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
              _ = 2 * Sl.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          have hSl_bd := hSl_even_le hl_ev
          have hUk_ge : k - 1 - l ≤ Uk.card := by omega
          have hgcd_le : Nat.gcd k l ≤ l := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right k l)
          refine ⟨by omega, ?_⟩
          have hl4 : 4 ≤ l := by rcases hl_ev with ⟨r, hr⟩; omega
          have hmul : l * (k - 1 - l) ≤ l * Uk.card := Nat.mul_le_mul_left l hUk_ge
          have hkl_sub : (k - 1 - l) + (1 + l) = k := by omega
          nlinarith
        · -- Subcase `k = l + 2` (even `l = 2 * r`, `r ≥ 2`): use `risingBlockPoly_even_pair_ratio_gt`!
          rcases hl_ev with ⟨r, hr_eq⟩
          have hr2 : 2 ≤ r := by omega
          have hk_eq : k = 2 * r + 2 := by rcases hk_ev with ⟨s, hs⟩; omega
          have hl_eq : l = 2 * r := by omega
          -- Prove `2 ≤ Uk.card` by contradiction!
          have hUk_ge2 : 2 ≤ Uk.card := by
            by_contra hlt2
            -- If `Uk.card < 2`, then EVERY outer index `t < r` must lie in `Mk`!
            have hall_outer : ∀ t : ℕ, (ht : t < r) → R * fk.eval (ck ⟨t, by omega⟩) ∈ Sl := by
              intro t ht
              set i1 : Fin (k - 1) := ⟨t, by omega⟩
              set i2 : Fin (k - 1) := ⟨k - 2 - t, by omega⟩
              have hi_ne : i1 ≠ i2 := by
                intro h; have := congrArg Fin.val h; dsimp only [i1, i2] at this; omega
              have hval_eq : fk.eval (ck i2) = fk.eval (ck i1) := by
                have h := hfk_symm i1
                rw [hk_ev.neg_one_pow, one_mul] at h
                exact h
              by_cases h1 : i1 ∈ Mk
              · rcases (Finset.mem_filter.mp h1).2 with ⟨j, hj⟩
                rw [hj]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
              · exfalso
                have h1U : i1 ∈ Uk := by
                  simp only [Mk, Uk, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
                  push Not at h1; exact h1
                have h2U : i2 ∈ Uk := by
                  simp only [Uk, Finset.mem_filter, Finset.mem_univ, true_and] at h1U ⊢
                  intro j; rw [hval_eq]; exact h1U j
                have hsub : ({i1, i2} : Finset (Fin (k - 1))) ⊆ Uk := by
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl <;> assumption
                have h2le := Finset.card_le_card hsub
                rw [Finset.card_pair hi_ne] at h2le
                omega
            -- The `r` outer values `V_outer` form a subset of `Sl` of cardinality `r`, while `Sl.card ≤ r`!
            set V_outer : Finset ℝ :=
              (Finset.range r).image (fun t => if ht : t < r then R * fk.eval (ck ⟨t, by omega⟩) else 0)
            have hV_sub : V_outer ⊆ Sl := by
              intro v hv
              rcases Finset.mem_image.mp hv with ⟨t, ht_mem, rfl⟩
              have ht : t < r := Finset.mem_range.mp ht_mem
              simp only [ht, ↓reduceDIte]
              exact hall_outer t ht
            have hV_card : V_outer.card = r := by
              rw [Finset.card_image_of_injOn]
              · simp
              · intro t₁ ht₁ t₂ ht₂ heq
                have h1 : t₁ < r := Finset.mem_range.mp ht₁
                have h2 : t₂ < r := Finset.mem_range.mp ht₂
                simp only [h1, h2, ↓reduceDIte] at heq
                have hfeq : fk.eval (ck ⟨t₁, by omega⟩) = fk.eval (ck ⟨t₂, by omega⟩) :=
                  mul_left_cancel₀ hR.ne' heq
                rcases (hck_even hk_ev ⟨t₁, by omega⟩ ⟨t₂, by omega⟩).1 hfeq with he | hsum
                · exact congrArg Fin.val he
                · dsimp only at hsum; omega
            have hSl_le_r : Sl.card ≤ r := by
              have := hSl_even_le ⟨r, by omega⟩; omega
            have hV_eq_Sl : V_outer = Sl := Finset.eq_of_subset_of_card_le hV_sub (by omega)
            -- Hence max and min of `{|v| : v ∈ V_outer}` equal max and min of `{|v| : v ∈ Sl}`!
            -- Specifically: `|fl(cl 0)| = R * |fk(ck 0)|` and `|fl(cl (r - 1))| = R * |fk(ck (r - 1))|`!
            have hfl_abs_bounds : ∀ v ∈ Sl,
                |fl.eval (cl ⟨r - 1, by omega⟩)| ≤ |v| ∧ |v| ≤ |fl.eval (cl ⟨0, by omega⟩)| := by
              intro v hv
              rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
              have hj_lt := j.isLt
              have hex_s : ∃ s : Fin (l - 1), s.val ≤ r - 1 ∧ |fl.eval (cl s)| = |fl.eval (cl j)| := by
                by_cases hj : j.val ≤ r - 1
                · exact ⟨j, hj, rfl⟩
                · refine ⟨⟨l - 2 - j.val, by omega⟩, by dsimp; omega, ?_⟩
                  rw [hfl_symm j, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
              obtain ⟨s, hs_le, hs_abs⟩ := hex_s
              rw [← hs_abs]
              constructor
              · by_cases hEq : s.val = r - 1
                · have : s = ⟨r - 1, by omega⟩ := Fin.ext hEq; rw [this]
                · exact (hcl_mono s ⟨r - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)).le
              · by_cases hEq : s.val = 0
                · have : s = ⟨0, by omega⟩ := Fin.ext hEq; rw [this]
                · exact (hcl_mono ⟨0, by omega⟩ s (by dsimp; omega) (by omega)).le
            have hfk_abs_bounds : ∀ v ∈ V_outer,
                R * |fk.eval (ck ⟨r - 1, by omega⟩)| ≤ |v| ∧ |v| ≤ R * |fk.eval (ck ⟨0, by omega⟩)| := by
              intro v hv
              rcases Finset.mem_image.mp hv with ⟨t, ht_mem, rfl⟩
              have ht : t < r := Finset.mem_range.mp ht_mem
              simp only [ht, ↓reduceDIte, abs_mul, abs_of_pos hR]
              constructor
              · by_cases hEq : t = r - 1
                · subst hEq; exact le_rfl
                · exact mul_le_mul_of_nonneg_left
                    (hck_mono ⟨t, by omega⟩ ⟨r - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)).le hR.le
              · by_cases hEq : t = 0
                · subst hEq; exact le_rfl
                · exact mul_le_mul_of_nonneg_left
                    (hck_mono ⟨0, by omega⟩ ⟨t, by omega⟩ (by dsimp; omega) (by dsimp; omega)).le hR.le
            have hmax_mem_V : R * fk.eval (ck ⟨0, by omega⟩) ∈ V_outer := by
              refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
              simp [show 0 < r by omega]
            have hmin_mem_V : R * fk.eval (ck ⟨r - 1, by omega⟩) ∈ V_outer := by
              refine Finset.mem_image.mpr ⟨r - 1, Finset.mem_range.mpr (by omega), ?_⟩
              simp [show r - 1 < r by omega]
            have hmax_mem_S : fl.eval (cl ⟨0, by omega⟩) ∈ Sl :=
              Finset.mem_image_of_mem _ (Finset.mem_univ _)
            have hmin_mem_S : fl.eval (cl ⟨r - 1, by omega⟩) ∈ Sl :=
              Finset.mem_image_of_mem _ (Finset.mem_univ _)
            have hmax_eq : R * |fk.eval (ck ⟨0, by omega⟩)| = |fl.eval (cl ⟨0, by omega⟩)| := by
              have h1 := (hfl_abs_bounds _ (hV_eq_Sl ▸ hmax_mem_V)).2
              have h2 := (hfk_abs_bounds _ (hV_eq_Sl.symm ▸ hmax_mem_S)).2
              rw [abs_mul, abs_of_pos hR] at h1
              exact le_antisymm h1 h2
            have hmin_eq : R * |fk.eval (ck ⟨r - 1, by omega⟩)| = |fl.eval (cl ⟨r - 1, by omega⟩)| := by
              have h1 := (hfl_abs_bounds _ (hV_eq_Sl ▸ hmin_mem_V)).1
              have h2 := (hfk_abs_bounds _ (hV_eq_Sl.symm ▸ hmin_mem_S)).1
              rw [abs_mul, abs_of_pos hR] at h1
              exact le_antisymm h2 h1
            -- Direct contradiction with Theorem 12.9 (`risingBlockPoly_even_pair_ratio_gt`)!
            have hrat_gt :
                |fk.eval (ck ⟨r - 1, by omega⟩)| * |fl.eval (cl ⟨0, by omega⟩)| <
                  |fk.eval (ck ⟨0, by omega⟩)| * |fl.eval (cl ⟨r - 1, by omega⟩)| := by
              subst hk_eq hl_eq
              exact risingBlockPoly_even_pair_ratio_gt hr2 hcl_b hcl_symm hck_b hck_max
            have hcross_eq :
                |fk.eval (ck ⟨r - 1, by omega⟩)| * |fl.eval (cl ⟨0, by omega⟩)| =
                  |fk.eval (ck ⟨0, by omega⟩)| * |fl.eval (cl ⟨r - 1, by omega⟩)| := by
              rw [← hmax_eq, ← hmin_eq]; ring
            linarith
          have hgcd2 : Nat.gcd k l ≤ 2 := by
            have hd : Nat.gcd k l ∣ k - l := Nat.dvd_sub (Nat.gcd_dvd_left k l) (Nat.gcd_dvd_right k l)
            have hkl2 : k - l = 2 := by omega
            rw [hkl2] at hd
            exact Nat.le_of_dvd (by norm_num) hd
          refine ⟨by omega, ?_⟩
          have hmul : l * 2 ≤ l * Uk.card := Nat.mul_le_mul_left l hUk_ge2
          omega
      · -- Case (k even, l odd): IMPOSSIBLE that `Ul = ∅`! Because `fl` has opposite-sign pair `±v`!
        exfalso
        obtain ⟨i₀, hi₀⟩ := hall_l ⟨0, by omega⟩
        obtain ⟨i₁, hi₁⟩ := hall_l ⟨l - 2, by omega⟩
        have hsym := hfl_symm ⟨0, by omega⟩
        rw [hl_odd.neg_one_pow] at hsym
        have hfin : (⟨l - 2 - 0, by omega⟩ : Fin (l - 1)) = ⟨l - 2, by omega⟩ := Fin.ext (by simp)
        rw [hfin] at hsym
        have hopp : fk.eval (ck i₁) = -fk.eval (ck i₀) := by
          apply mul_left_cancel₀ hR.ne'
          rw [mul_neg, ← hi₀, ← hi₁]
          linarith
        exact (hck_even hk_ev i₁ i₀).2 hopp
    · -- Case `k` odd: `i ↦ fk(ck i)` is INJECTIVE, so `Mk.card ≤ Sl.card`!
      have hMk_le_Sl : Mk.card ≤ Sl.card := by
        have hmaps : ∀ i ∈ Mk, R * fk.eval (ck i) ∈ Sl := by
          intro i hi
          rcases (Finset.mem_filter.mp hi).2 with ⟨j, hj⟩
          rw [hj]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
        have hinj : Set.InjOn (fun i : Fin (k - 1) => R * fk.eval (ck i)) Mk := by
          intro i₁ _ i₂ _ heq
          exact hck_odd hk_odd (mul_left_cancel₀ hR.ne' heq)
        have hcard_img : (Mk.image (fun i : Fin (k - 1) => R * fk.eval (ck i))).card = Mk.card :=
          Finset.card_image_of_injOn hinj
        rw [← hcard_img]
        refine Finset.card_le_card ?_
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
        exact hmaps i hi
      rcases Nat.even_or_odd l with hl_ev | hl_odd
      · -- Subcase (`k` odd, `l` even): `l ≥ 4`, `Mk.card ≤ l / 2`, `gcd(k, l) ≤ l / 2`!
        have hl4 : 4 ≤ l := by rcases hl_ev with ⟨r, hr⟩; omega
        have hSl_bd := hSl_even_le hl_ev
        have hUk_ge : k - 1 - l / 2 ≤ Uk.card := by omega
        have hgcd_le : Nat.gcd k l ≤ l / 2 := by
          have hodd_g : Odd (Nat.gcd k l) := by
            rcases Nat.even_or_odd (Nat.gcd k l) with hg_ev | hg_odd
            · exfalso
              have h2k : 2 ∣ k := dvd_trans (even_iff_two_dvd.mp hg_ev) (Nat.gcd_dvd_left k l)
              exact (Nat.not_even_iff_odd.mpr hk_odd) (even_iff_two_dvd.mpr h2k)
            · exact hg_odd
          have hne_l : Nat.gcd k l ≠ l := by
            intro h; rw [h] at hodd_g
            exact (Nat.not_even_iff_odd.mpr hodd_g) hl_ev
          have hd : Nat.gcd k l ∣ l := Nat.gcd_dvd_right k l
          rcases hd with ⟨q, hq⟩
          have hq2 : 2 ≤ q := by
            by_contra hlt
            have hq_cases : q = 0 ∨ q = 1 := by omega
            rcases hq_cases with rfl | rfl <;> omega
          have : 2 * Nat.gcd k l ≤ l := by nlinarith
          omega
        refine ⟨by omega, ?_⟩
        have hmul : l * (k - 1 - l / 2) ≤ l * Uk.card := Nat.mul_le_mul_left l hUk_ge
        rcases hl_ev with ⟨r, hr_eq⟩
        have hr2 : 2 ≤ r := by omega
        have hl_div : l / 2 = r := by omega
        rw [hl_div] at hmul hgcd_le
        have hkr_sub : (k - 1 - r) + (1 + r) = k := by omega
        nlinarith
      · -- Subcase (`k` odd, `l` odd): `k ≥ l + 2`, `Mk.card ≤ l - 1`, so `Uk.card ≥ k - l`!
        have hUk_ge : k - l ≤ Uk.card := by omega
        have hkl2 : l + 2 ≤ k := by
          rcases hk_odd with ⟨a, ha⟩; rcases hl_odd with ⟨b, hb⟩; omega
        refine ⟨by omega, ?_⟩
        have hmul : l * (k - l) ≤ l * Uk.card := Nat.mul_le_mul_left l hUk_ge
        have hkl_sub : (k - l) + l = k := by omega
        by_cases hdvd : l ∣ k
        · -- Since both `k, l` are odd and `k > l`, `k ≥ 3 * l`!
          rcases hdvd with ⟨q, hq⟩
          have hq3 : 3 ≤ q := by
            by_contra hlt
            have : q = 0 ∨ q = 1 ∨ q = 2 := by omega
            rcases this with rfl | rfl | rfl
            · omega
            · omega
            · have hk_ev' : Even k := ⟨l, by omega⟩
              exact (Nat.not_even_iff_odd.mpr hk_odd) hk_ev'
          have hk3l : 3 * l ≤ k := by nlinarith
          have hgcd_le : Nat.gcd k l ≤ l := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right k l)
          nlinarith
        · -- `gcd(k, l)` is a proper odd divisor of `l`, so `3 * gcd(k, l) ≤ l`!
          have hgcd_ne : Nat.gcd k l ≠ l := fun h => hdvd (h ▸ Nat.gcd_dvd_left k l)
          rcases Nat.gcd_dvd_right k l with ⟨q, hq⟩
          have hq3 : 3 ≤ q := by
            by_contra hlt
            have : q = 0 ∨ q = 1 ∨ q = 2 := by omega
            rcases this with rfl | rfl | rfl
            · omega
            · omega
            · have hl_ev' : Even l := ⟨Nat.gcd k l, by omega⟩
              exact (Nat.not_even_iff_odd.mpr hl_odd) hl_ev'
          have h3g : 3 * Nat.gcd k l ≤ l := by nlinarith
          nlinarith

/-- Helper: `27` is not a rational square ratio (`4 * a^2 ≠ 27 * b^2` for `b > 0`). -/
lemma four_mul_sq_ne_27_mul_sq {a b : ℕ} (hb : 0 < b) : 4 * a ^ 2 ≠ 27 * b ^ 2 := by
  intro h
  have ha : 0 < a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0] at h
    nlinarith
  have hf := congrArg (fun m => m.factorization 3) h
  have h3p : Nat.Prime 3 := by norm_num
  have h4_ne : (4 : ℕ) ≠ 0 := by norm_num
  have h27_ne : (27 : ℕ) ≠ 0 := by norm_num
  rw [Nat.factorization_mul h4_ne (pow_pos ha 2).ne',
    Nat.factorization_mul h27_ne (pow_pos hb 2).ne',
    Nat.factorization_pow, Nat.factorization_pow] at hf
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hf
  have h4_3 : (4 : ℕ).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  have h27_3 : (27 : ℕ).factorization 3 = 3 := by
    have : (27 : ℕ) = 3 ^ 3 := by norm_num
    rw [this, h3p.factorization_pow]; simp
  rw [h4_3, h27_3] at hf
  omega

/-- Helper: `7` is not a rational square ratio (`a^2 ≠ 7 * b^2` for `b > 0`). -/
lemma sq_ne_seven_mul_sq {a b : ℕ} (hb : 0 < b) : a ^ 2 ≠ 7 * b ^ 2 := by
  intro h
  have ha : 0 < a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0] at h
    nlinarith
  have hf := congrArg (fun m => m.factorization 7) h
  have h7p : Nat.Prime 7 := by norm_num
  rw [Nat.factorization_mul (by norm_num : (7 : ℕ) ≠ 0) (pow_pos hb 2).ne',
    Nat.factorization_pow, Nat.factorization_pow] at hf
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hf
  rw [h7p.factorization_self] at hf
  omega

/-- **Theorem 12.12a (100% Unconditional Algebra — `ℓ = 2` Exact Squarefree Kernel `deg v ≥ 3`)**:
For EVERY `k ≥ 3` and EVERY `A, B ≥ 1` with `¬ (k = 4 ∧ B = 4 * A)`,
the polynomial `P(X) = 4 A B · f_k(X) + B² ∈ ℚ[X]` factors as `P = uQ ^ 2 * vQ` in `ℚ[X]`
where `vQ` is SQUAREFREE and `3 ≤ vQ.natDegree`! -/
theorem cross_length_l2_squarefree_kernel_Q {k A B : ℕ} (hk : 3 ≤ k) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hno4 : ¬ (k = 4 ∧ B = 4 * A)) :
    ∃ (uQ vQ : Polynomial ℚ),
      Squarefree vQ ∧ 3 ≤ vQ.natDegree ∧
      C (4 * (A : ℚ) * (B : ℚ)) * risingBlockPoly ℚ k + C ((B : ℚ) ^ 2) = uQ ^ 2 * vQ := by
  let φ : ℚ →+* ℝ := Rat.castHom ℝ
  have hφ_inj : Function.Injective φ := Rat.cast_injective
  set fQ : Polynomial ℚ := risingBlockPoly ℚ k
  set fR : Polynomial ℝ := risingBlockPoly ℝ k
  have hfQ_map : fQ.map φ = fR := risingBlockPoly_map φ k
  set cAB : ℚ := 4 * (A : ℚ) * (B : ℚ)
  have hcAB_ne : cAB ≠ 0 := by positivity
  have hcAB_R_pos : (0 : ℝ) < φ cAB := by
    have : φ cAB = 4 * (A : ℝ) * (B : ℝ) := by dsimp only [cAB, φ]; simp
    rw [this]; positivity
  set PQ : Polynomial ℚ := C cAB * fQ + C ((B : ℚ) ^ 2)
  have hPQ_deg : PQ.natDegree = k := by
    have h1 : (C cAB * fQ).natDegree = k := by
      rw [Polynomial.natDegree_C_mul hcAB_ne, risingBlockPoly_natDegree]
    have h2 : (C ((B : ℚ) ^ 2) : Polynomial ℚ).natDegree = 0 := Polynomial.natDegree_C _
    dsimp only [PQ]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
  have hPQ_ne : PQ ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hPQ_deg; omega
  have hPQ_deriv : PQ.derivative = C cAB * fQ.derivative := by
    dsimp only [PQ]
    rw [Polynomial.derivative_add, Polynomial.derivative_C, add_zero, Polynomial.derivative_mul,
      Polynomial.derivative_C, zero_mul, zero_add]
  obtain ⟨c, hc_inj, hc_b, hc_deriv, _, _, hf'_eq, _, _, hsign, _, hodd_inj, heven_prop⟩ :=
    risingBlockPoly_critical_values_strict_unimodal hk
  -- Let `uQ := EuclideanDomain.gcd PQ PQ.derivative`!
  set uQ : Polynomial ℚ := EuclideanDomain.gcd PQ PQ.derivative
  have huQ_ne : uQ ≠ 0 := by
    intro h0
    have : uQ ∣ PQ := EuclideanDomain.gcd_dvd_left _ _
    rw [h0, zero_dvd_iff] at this
    exact hPQ_ne this
  have hPQ'_map : PQ.derivative.map φ = C (φ cAB * (k : ℝ)) * ∏ j : Fin (k - 1), (X - C (c j)) := by
    rw [hPQ_deriv, Polynomial.map_mul, Polynomial.map_C, ← Polynomial.derivative_map, hfQ_map,
      hf'_eq, ← mul_assoc, ← map_mul]
  -- Every root of `uQ.map φ` is a critical point `c j` with `fR(c j) = -B / (4 A)`!
  set Rneg : ℝ := -((B : ℝ) / (4 * (A : ℝ)))
  classical
  set S_hit : Finset (Fin (k - 1)) := Finset.univ.filter (fun j => fR.eval (c j) = Rneg)
  have hPQ_map_eval : ∀ x : ℝ, (PQ.map φ).eval x = φ cAB * (fR.eval x - Rneg) := by
    intro x
    dsimp only [PQ]
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, hfQ_map,
      eval_add, eval_mul, eval_C, eval_C]
    have hA_ne : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcast : φ cAB = 4 * (A : ℝ) * (B : ℝ) := by dsimp only [cAB, φ]; simp
    have hcast2 : φ ((B : ℚ) ^ 2) = (B : ℝ) ^ 2 := by dsimp only [φ]; simp
    rw [hcast, hcast2]
    dsimp only [Rneg]
    field_simp [hA_ne]
    ring
  -- Show `uQ.map φ ∣ ∏ j ∈ S_hit, (X - C (c j))`
  have huQ_dvd_Shit : uQ.map φ ∣ ∏ j ∈ S_hit, (X - C (c j)) := by
    have hu_dvd_prod : uQ.map φ ∣ ∏ j : Fin (k - 1), (X - C (c j)) := by
      rcases EuclideanDomain.gcd_dvd_right PQ PQ.derivative with ⟨w, hw⟩
      have hm := congrArg (Polynomial.map φ) hw
      rw [Polynomial.map_mul, hPQ'_map] at hm
      have hck_ne : φ cAB * (k : ℝ) ≠ 0 := mul_ne_zero hcAB_R_pos.ne' (Nat.cast_ne_zero.mpr (by omega))
      refine ⟨C (φ cAB * (k : ℝ))⁻¹ * w.map φ, ?_⟩
      calc
        ∏ j : Fin (k - 1), (X - C (c j))
            = C (φ cAB * (k : ℝ))⁻¹ * (C (φ cAB * (k : ℝ)) * ∏ j : Fin (k - 1), (X - C (c j))) := by
              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hck_ne, map_one, one_mul]
        _ = C (φ cAB * (k : ℝ))⁻¹ * (uQ.map φ * w.map φ) := by rw [← hm]
        _ = uQ.map φ * (C (φ cAB * (k : ℝ))⁻¹ * w.map φ) := by ring
    have hsplit : (Finset.univ : Finset (Fin (k - 1))) = S_hit ∪ (Finset.univ \ S_hit) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]
      exact em (j ∈ S_hit)
    rw [hsplit, Finset.prod_union Finset.disjoint_sdiff] at hu_dvd_prod
    have hcop : IsCoprime (uQ.map φ) (∏ j ∈ Finset.univ \ S_hit, (X - C (c j))) := by
      refine IsCoprime.prod_right fun j hj => ?_
      have hnot : fR.eval (c j) ≠ Rneg := by
        have := (Finset.mem_sdiff.mp hj).2
        simpa [S_hit] using this
      have hu_ne0 : (uQ.map φ).eval (c j) ≠ 0 := by
        intro h0
        rcases EuclideanDomain.gcd_dvd_left PQ PQ.derivative with ⟨w, hw⟩
        have hP0 : (PQ.map φ).eval (c j) = 0 := by
          rw [hw, Polynomial.map_mul, eval_mul, h0, zero_mul]
        rw [hPQ_map_eval] at hP0
        have hsub0 : fR.eval (c j) - Rneg = 0 := (mul_eq_zero.mp hP0).resolve_left hcAB_R_pos.ne'
        exact hnot (sub_eq_zero.mp hsub0)
      have hnot_dvd : ¬ (X - C (c j)) ∣ uQ.map φ :=
        fun h => hu_ne0 (Polynomial.dvd_iff_isRoot.mp h)
      exact ((Polynomial.irreducible_X_sub_C (c j)).coprime_iff_not_dvd.mpr hnot_dvd).symm
    exact hcop.dvd_of_dvd_mul_right hu_dvd_prod
  -- Show `(∏ j ∈ S_hit, (X - C (c j))) ^ 2 ∣ PQ.map φ`, hence `uQ ^ 2 ∣ PQ` in `ℚ[X]`!
  have huQ_sq_dvd : uQ ^ 2 ∣ PQ := by
    refine dvd_of_map_dvd_Q_R (pow_ne_zero 2 huQ_ne) ?_
    rw [Polynomial.map_pow]
    have hShit_sq : (∏ j ∈ S_hit, (X - C (c j))) ^ 2 ∣ PQ.map φ := by
      rw [← Finset.prod_pow]
      have hind : ∀ s : Finset (Fin (k - 1)), (∀ j ∈ s, fR.eval (c j) = Rneg) →
          (∏ j ∈ s, (X - C (c j)) ^ 2) ∣ PQ.map φ := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a u hau ih =>
          rw [Finset.prod_insert hau]
          have ha_dvd : (X - C (c a)) ^ 2 ∣ PQ.map φ := by
            have h1 : (X - C (c a)) ^ 2 ∣ (fR - C Rneg) :=
              double_root_dvd_of_deriv_eq_zero (hs a (Finset.mem_insert_self a u)) (hc_deriv a)
            have hPQ_eq : PQ.map φ = C (φ cAB) * (fR - C Rneg) := by
              ext n
              have hval : PQ.map φ - C (φ cAB) * (fR - C Rneg) = 0 := by
                apply Polynomial.funext
                intro x
                simp only [eval_sub, eval_mul, eval_C, eval_zero, hPQ_map_eval]
                ring
              exact congrArg (fun P => P.coeff n) (sub_eq_zero.mp hval)
            rw [hPQ_eq]
            exact dvd_mul_of_dvd_right h1 _
          have hcop : IsCoprime ((X - C (c a)) ^ 2) (∏ j ∈ u, (X - C (c j)) ^ 2) := by
            refine IsCoprime.prod_right fun j hj => ?_
            have hd_ne : c j - c a ≠ 0 := sub_ne_zero.mpr fun h => hau (hc_inj h.symm ▸ hj)
            have hlin : IsCoprime (X - C (c a)) (X - C (c j)) := by
              refine ⟨C (c j - c a)⁻¹, -C (c j - c a)⁻¹, ?_⟩
              have : C (c j - c a)⁻¹ * (X - C (c a)) + (-C (c j - c a)⁻¹) * (X - C (c j)) =
                  C ((c j - c a)⁻¹ * (c j - c a)) := by simp only [map_mul, map_sub]; ring
              rw [this, inv_mul_cancel₀ hd_ne, map_one]
            exact hlin.pow_left.pow_right
          exact hcop.mul_dvd ha_dvd (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))
      exact hind S_hit fun j hj => (Finset.mem_filter.mp hj).2
    exact dvd_trans (pow_dvd_pow_of_dvd huQ_dvd_Shit 2) hShit_sq
  obtain ⟨vQ, hvQ⟩ := huQ_sq_dvd
  have hvQ_ne : vQ ≠ 0 := fun h0 => hPQ_ne (by rw [hvQ, h0, mul_zero])
  -- Prove `Squarefree vQ` from squarefreeness of `PQ.derivative`!
  have hPQ'_sqf : Squarefree PQ.derivative := by
    have hR_sqf : Squarefree (PQ.derivative.map φ) := by
      rw [hPQ'_map]
      have hck_ne : φ cAB * (k : ℝ) ≠ 0 :=
        mul_ne_zero hcAB_R_pos.ne' (Nat.cast_ne_zero.mpr (by omega))
      have hunit : IsUnit (C (φ cAB * (k : ℝ)) : Polynomial ℝ) :=
        Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hck_ne)
      have hprod_sqf : Squarefree (∏ j : Fin (k - 1), (X - C (c j))) := by
        have hind : ∀ s : Finset (Fin (k - 1)), Squarefree (∏ j ∈ s, (X - C (c j))) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a u hau ih =>
            rw [Finset.prod_insert hau]
            have hcop : IsCoprime (X - C (c a)) (∏ j ∈ u, (X - C (c j))) := by
              refine IsCoprime.prod_right fun j hj => ?_
              have hd_ne : c j - c a ≠ 0 := sub_ne_zero.mpr fun h => hau (hc_inj h.symm ▸ hj)
              refine ⟨C (c j - c a)⁻¹, -C (c j - c a)⁻¹, ?_⟩
              have : C (c j - c a)⁻¹ * (X - C (c a)) + (-C (c j - c a)⁻¹) * (X - C (c j)) =
                  C ((c j - c a)⁻¹ * (c j - c a)) := by simp only [map_mul, map_sub]; ring
              rw [this, inv_mul_cancel₀ hd_ne, map_one]
            exact squarefree_mul_iff.mpr ⟨hcop.isRelPrime, (Polynomial.irreducible_X_sub_C _).squarefree, ih⟩
        exact hind Finset.univ
      have hcop_u : IsCoprime (C (φ cAB * (k : ℝ)) : Polynomial ℝ) (∏ j : Fin (k - 1), (X - C (c j))) :=
        ⟨C (φ cAB * (k : ℝ))⁻¹, 0, by rw [← map_mul, inv_mul_cancel₀ hck_ne, map_one, zero_mul, add_zero]⟩
      exact squarefree_mul_iff.mpr ⟨hcop_u.isRelPrime, hunit.squarefree, hprod_sqf⟩
    intro d hd
    have hmap_dvd : d.map φ * d.map φ ∣ PQ.derivative.map φ := by
      rcases hd with ⟨w, hw⟩
      exact ⟨w.map φ, by rw [hw, Polynomial.map_mul, Polynomial.map_mul]⟩
    have hunitR : IsUnit (d.map φ) := hR_sqf (d.map φ) hmap_dvd
    have hd_deg0 : d.natDegree = 0 := by
      have h1 := Polynomial.natDegree_eq_zero_of_isUnit hunitR
      rwa [Polynomial.natDegree_map_eq_of_injective hφ_inj] at h1
    have hd_ne : d ≠ 0 := fun h0 => by rw [h0, Polynomial.map_zero] at hunitR; exact not_isUnit_zero hunitR
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd_deg0]
    refine Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr ?_)
    intro hc0; apply hd_ne; rw [Polynomial.eq_C_of_natDegree_eq_zero hd_deg0, hc0, map_zero]
  have hvQ_sqf : Squarefree vQ := by
    intro d hd
    by_contra hnot_unit
    have hd_ne : d ≠ 0 := fun h0 => by
      rcases hd with ⟨w, hw⟩; rw [h0, zero_mul, zero_mul] at hw; exact hvQ_ne hw
    obtain ⟨q, hq_irr, hq_d⟩ := WfDvdMonoid.exists_irreducible_factor hnot_unit hd_ne
    have hq2_v : q ^ 2 ∣ vQ := by
      rw [sq]; exact dvd_trans (mul_dvd_mul hq_d hq_d) hd
    have hq_P : q ∣ PQ := dvd_trans (dvd_trans (dvd_pow_self q (by norm_num)) hq2_v) ⟨uQ ^ 2, by rw [hvQ, mul_comm]⟩
    have hq_P' : q ∣ PQ.derivative := by
      rcases hq2_v with ⟨w, hw⟩
      have hPw : PQ = q ^ 2 * (uQ ^ 2 * w) := by rw [hvQ, hw]; ring
      rw [hPw, Polynomial.derivative_mul, sq, Polynomial.derivative_mul]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_add (dvd_mul_left q _) (dvd_mul_right q _)) _)
        (dvd_mul_of_dvd_left (dvd_mul_left q q) _)
    have hq_u : q ∣ uQ := EuclideanDomain.dvd_gcd hq_P hq_P'
    have hq3_P : q ^ 3 ∣ PQ := by
      have hq2_u2 : q ^ 2 ∣ uQ ^ 2 := pow_dvd_pow_of_dvd hq_u 2
      have hq4_P : q ^ 4 ∣ PQ := by
        rw [hvQ, show (4 : ℕ) = 2 + 2 by norm_num, pow_add]
        exact mul_dvd_mul hq2_u2 hq2_v
      exact dvd_trans (pow_dvd_pow q (by norm_num : 3 ≤ 4)) hq4_P
    have hq2_P' : q * q ∣ PQ.derivative := by
      rcases hq3_P with ⟨w, hw⟩
      rw [hw, Polynomial.derivative_mul, show q ^ 3 = q * q * q by ring,
        Polynomial.derivative_mul, Polynomial.derivative_mul]
      have hd1 : q * q ∣ (q.derivative * q + q * q.derivative) * q + q * q * q.derivative := by
        have : (q.derivative * q + q * q.derivative) * q + q * q * q.derivative =
            (q * q) * (3 * q.derivative) := by ring
        rw [this]; exact dvd_mul_right _ _
      exact dvd_add (dvd_mul_of_dvd_left hd1 w)
        (dvd_mul_of_dvd_left (dvd_mul_right (q * q) q) _)
    exact hq_irr.not_isUnit (hPQ'_sqf q hq2_P')
  -- Bound `uQ.natDegree ≤ S_hit.card` and prove `3 ≤ vQ.natDegree = k - 2 * uQ.natDegree`!
  have huQ_deg_le : uQ.natDegree ≤ S_hit.card := by
    have hprod_mon : (∏ j ∈ S_hit, (X - C (c j))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
    have hle := Polynomial.natDegree_le_of_dvd huQ_dvd_Shit hprod_mon.ne_zero
    rw [Polynomial.natDegree_map_eq_of_injective hφ_inj,
      Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)] at hle
    simpa using hle
  have hvQ_deg_eq : 2 * uQ.natDegree + vQ.natDegree = k := by
    have hm := Polynomial.natDegree_mul (pow_ne_zero 2 huQ_ne) hvQ_ne
    rw [← hvQ, hPQ_deg, Polynomial.natDegree_pow] at hm
    omega
  have hvQ_deg_ge3 : 3 ≤ vQ.natDegree := by
    rcases Nat.even_or_odd k with hk_ev | hk_odd
    · by_cases hk8 : 8 ≤ k
      · -- Even `k ≥ 8`: `S_hit.card ≤ 2`, so `vQ.natDegree ≥ k - 4 ≥ 4 ≥ 3`!
        have hS_le2 : S_hit.card ≤ 2 := by
          by_cases hne : S_hit.Nonempty
          · obtain ⟨j₀, hj₀⟩ := hne
            have hsub : S_hit ⊆ ({j₀, ⟨k - 2 - j₀.val, by omega⟩} : Finset (Fin (k - 1))) := by
              intro j hj
              have h1 : fR.eval (c j) = Rneg := (Finset.mem_filter.mp hj).2
              have h0 : fR.eval (c j₀) = Rneg := (Finset.mem_filter.mp hj₀).2
              rcases (heven_prop hk_ev j j₀).1 (h1.trans h0.symm) with rfl | hsum
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext (by dsimp; omega)))
            exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
        omega
      · -- Even `k < 8`: `k = 4` or `k = 6`!
        have hk46 : k = 4 ∨ k = 6 := by rcases hk_ev with ⟨r, hr⟩; omega
        rcases hk46 with rfl | rfl
        · -- `k = 4`: `f_4(c j) ∈ {-1, 9/16}`, so `f_4(c j) = -B/(4A) < 0` forces `B = 4 A`, excluded!
          have hS0 : S_hit.card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro j hj
            have hv : fR.eval (c j) = Rneg := (Finset.mem_filter.mp hj).2
            have hd := hc_deriv j
            set u : ℝ := c j + 5 / 2
            have hf4 : fR.eval (c j) = u ^ 4 - 5 / 2 * u ^ 2 + 9 / 16 := by
              dsimp only [fR, u]; rw [risingBlockPoly_eval]
              have : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
              rw [this, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
                Finset.prod_insert (by decide), Finset.prod_singleton]
              push_cast; ring
            have hf4' : fR.derivative.eval (c j) = 4 * u ^ 3 - 5 * u := by
              have hpoly : fR = (X + C 1) * (X + C 2) * (X + C 3) * (X + C 4) := by
                dsimp only [fR, risingBlockPoly]
                have : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
                rw [this, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
                  Finset.prod_insert (by decide), Finset.prod_singleton]
                push_cast; ring
              rw [hpoly]
              simp only [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_X,
                Polynomial.derivative_C, add_zero, eval_add, eval_mul, eval_X, eval_C, one_mul, mul_one]
              dsimp only [u]; ring
            rw [hf4'] at hd
            have hfac : u * (4 * u ^ 2 - 5) = 0 := by linarith
            rcases mul_eq_zero.mp hfac with hu0 | hu2
            · rw [hu0] at hf4
              have hRneg_lt : Rneg < 0 := neg_lt_zero.mpr (by positivity)
              linarith
            · have hu_sq : u ^ 2 = 5 / 4 := by linarith
              have hf4_m1 : fR.eval (c j) = -1 := by
                rw [hf4]; nlinarith
              have hBA_R : (B : ℝ) = 4 * (A : ℝ) := by
                dsimp only [Rneg] at hv
                have hA_ne : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                rw [hf4_m1] at hv
                have h1 : (B : ℝ) / (4 * (A : ℝ)) = 1 := by linarith
                have h2 := (div_eq_iff (mul_ne_zero (by norm_num) hA_ne)).mp h1
                linarith
              have hBA_nat : B = 4 * A := by exact_mod_cast hBA_R
              exact hno4 ⟨rfl, hBA_nat⟩
          omega
        · -- `k = 6`: `c 0, c 4` have irrational value `∉ ℚ`, `c 1, c 3` are positive, only `c 2` can hit!
          have hS_le1 : S_hit.card ≤ 1 := by
            have hsub : S_hit ⊆ ({⟨2, by omega⟩} : Finset (Fin 5)) := by
              intro j hj
              have hv : fR.eval (c j) = Rneg := (Finset.mem_filter.mp hj).2
              have hRneg_lt : Rneg < 0 := neg_lt_zero.mpr (by positivity)
              fin_cases j
              · -- `j = 0`: `1728 * f_6(c 0) = -10240 - 896 * w` with `w^2 = 448`, impossible in `ℚ`!
                exfalso
                set u : ℝ := c ⟨0, by omega⟩ + 7 / 2
                have hf6 : fR.eval (c ⟨0, by omega⟩) =
                    u ^ 6 - 35 / 4 * u ^ 4 + 259 / 16 * u ^ 2 - 225 / 64 := by
                  dsimp only [fR, u]; rw [risingBlockPoly_eval]
                  have : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
                  rw [this, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
                    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
                    Finset.prod_insert (by decide), Finset.prod_singleton]
                  push_cast; ring
                have hf6' : fR.derivative.eval (c ⟨0, by omega⟩) =
                    u * (6 * u ^ 4 - 35 * u ^ 2 + 259 / 8) := by
                  have hpoly : fR = (X + C 1) * (X + C 2) * (X + C 3) * (X + C 4) * (X + C 5) * (X + C 6) := by
                    dsimp only [fR, risingBlockPoly]
                    have : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
                    rw [this, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
                      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
                      Finset.prod_insert (by decide), Finset.prod_singleton]
                    push_cast; ring
                  rw [hpoly]
                  simp only [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_X,
                    Polynomial.derivative_C, add_zero, eval_add, eval_mul, eval_X, eval_C, one_mul, mul_one]
                  dsimp only [u]; ring
                have hd := hc_deriv ⟨0, by omega⟩
                rw [hf6'] at hd
                have hu_ne : u ≠ 0 := by
                  have hb := hc_b ⟨0, by omega⟩
                  dsimp only at hb
                  push_cast at hb
                  have h0eq : (⟨0, by omega⟩ : Fin 5) = 0 := rfl
                  dsimp only [u]; rw [h0eq]; linarith
                have hq0 : 6 * u ^ 4 - 35 * u ^ 2 + 259 / 8 = 0 := (mul_eq_zero.mp hd).resolve_left hu_ne
                set w : ℝ := 12 * u ^ 2 - 35
                have hw2 : w ^ 2 = 448 := by dsimp only [w]; linarith
                have h1728 : 1728 * fR.eval (c ⟨0, by omega⟩) = -10240 - 896 * w := by
                  rw [hf6]
                  have hu2_eq : u ^ 2 = (w + 35) / 12 := by dsimp only [w]; linarith
                  have hu4_eq : u ^ 4 = ((w + 35) / 12) ^ 2 := by rw [← hu2_eq]; ring
                  have hu6_eq : u ^ 6 = ((w + 35) / 12) ^ 3 := by rw [← hu2_eq]; ring
                  rw [hu6_eq, hu4_eq, hu2_eq]
                  linear_combination w * hw2
                have hA_ne : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                have hw_rat : 896 * (4 * (A : ℝ)) * w = 1728 * (B : ℝ) - 10240 * (4 * (A : ℝ)) := by
                  rw [hv] at h1728
                  dsimp only [Rneg] at h1728
                  have h1 := congrArg (fun t => (4 * (A : ℝ)) * t) h1728
                  field_simp [hA_ne] at h1
                  linarith
                set P_int : ℤ := 1728 * (B : ℤ) - 40960 * (A : ℤ)
                have hsq_R : ((P_int : ℤ) : ℝ) ^ 2 = ((7 : ℕ) : ℝ) * (((28672 * A : ℕ) : ℝ) ^ 2) := by
                  have hP : (P_int : ℝ) = 896 * (4 * (A : ℝ)) * w := by
                    dsimp only [P_int]; push_cast; linarith
                  rw [hP]
                  calc
                    (896 * (4 * (A : ℝ)) * w) ^ 2
                        = (896 * 4 * (A : ℝ)) ^ 2 * w ^ 2 := by ring
                    _ = (896 * 4 * (A : ℝ)) ^ 2 * 448 := by rw [hw2]
                    _ = ((7 : ℕ) : ℝ) * (((28672 * A : ℕ) : ℝ) ^ 2) := by push_cast; ring
                have hsq_nat : P_int.natAbs ^ 2 = 7 * (28672 * A) ^ 2 := by
                  have h1 : ((P_int.natAbs ^ 2 : ℕ) : ℝ) = ((7 * (28672 * A) ^ 2 : ℕ) : ℝ) := by
                    have hna : ((P_int.natAbs : ℕ) : ℝ) ^ 2 = (P_int : ℝ) ^ 2 := by
                      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
                    push_cast at hsq_R ⊢
                    rw [hna]
                    exact hsq_R
                  exact_mod_cast h1
                exact sq_ne_seven_mul_sq (by omega : 0 < 28672 * A) hsq_nat
              · -- `j = 1`: `f_6(c 1) > 0`, contradicts `Rneg < 0`!
                have hs := hsign (1 : Fin 5)
                norm_num at hs
                change (risingBlockPoly ℝ 6).eval (c 1) = Rneg at hv
                linarith
              · -- `j = 2`: allowed!
                exact Finset.mem_singleton_self _
              · -- `j = 3`: `f_6(c 3) > 0`, contradicts `Rneg < 0`!
                have hs := hsign (3 : Fin 5)
                norm_num at hs
                change (risingBlockPoly ℝ 6).eval (c 3) = Rneg at hv
                linarith
              · -- `j = 4`: symmetric to `j = 0`, same value `f_6(c 4) = f_6(c 0)`, same contradiction!
                exfalso
                set u : ℝ := c ⟨4, by omega⟩ + 7 / 2
                have hf6 : fR.eval (c ⟨4, by omega⟩) =
                    u ^ 6 - 35 / 4 * u ^ 4 + 259 / 16 * u ^ 2 - 225 / 64 := by
                  dsimp only [fR, u]; rw [risingBlockPoly_eval]
                  have : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
                  rw [this, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
                    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
                    Finset.prod_insert (by decide), Finset.prod_singleton]
                  push_cast; ring
                have hf6' : fR.derivative.eval (c ⟨4, by omega⟩) =
                    u * (6 * u ^ 4 - 35 * u ^ 2 + 259 / 8) := by
                  have hpoly : fR = (X + C 1) * (X + C 2) * (X + C 3) * (X + C 4) * (X + C 5) * (X + C 6) := by
                    dsimp only [fR, risingBlockPoly]
                    have : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
                    rw [this, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
                      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
                      Finset.prod_insert (by decide), Finset.prod_singleton]
                    push_cast; ring
                  rw [hpoly]
                  simp only [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_X,
                    Polynomial.derivative_C, add_zero, eval_add, eval_mul, eval_X, eval_C, one_mul, mul_one]
                  dsimp only [u]; ring
                have hd := hc_deriv ⟨4, by omega⟩
                rw [hf6'] at hd
                have hu_ne : u ≠ 0 := by
                  have hb := hc_b ⟨4, by omega⟩
                  dsimp only at hb
                  push_cast at hb
                  have h4eq : (⟨4, by omega⟩ : Fin 5) = 4 := rfl
                  dsimp only [u]; rw [h4eq]; linarith
                have hq0 : 6 * u ^ 4 - 35 * u ^ 2 + 259 / 8 = 0 := (mul_eq_zero.mp hd).resolve_left hu_ne
                set w : ℝ := 12 * u ^ 2 - 35
                have hw2 : w ^ 2 = 448 := by dsimp only [w]; linarith
                have h1728 : 1728 * fR.eval (c ⟨4, by omega⟩) = -10240 - 896 * w := by
                  rw [hf6]
                  have hu2_eq : u ^ 2 = (w + 35) / 12 := by dsimp only [w]; linarith
                  have hu4_eq : u ^ 4 = ((w + 35) / 12) ^ 2 := by rw [← hu2_eq]; ring
                  have hu6_eq : u ^ 6 = ((w + 35) / 12) ^ 3 := by rw [← hu2_eq]; ring
                  rw [hu6_eq, hu4_eq, hu2_eq]
                  linear_combination w * hw2
                have hA_ne : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                have hw_rat : 896 * (4 * (A : ℝ)) * w = 1728 * (B : ℝ) - 10240 * (4 * (A : ℝ)) := by
                  rw [hv] at h1728
                  dsimp only [Rneg] at h1728
                  have h1 := congrArg (fun t => (4 * (A : ℝ)) * t) h1728
                  field_simp [hA_ne] at h1
                  linarith
                set P_int : ℤ := 1728 * (B : ℤ) - 40960 * (A : ℤ)
                have hsq_R : ((P_int : ℤ) : ℝ) ^ 2 = ((7 : ℕ) : ℝ) * (((28672 * A : ℕ) : ℝ) ^ 2) := by
                  have hP : (P_int : ℝ) = 896 * (4 * (A : ℝ)) * w := by
                    dsimp only [P_int]; push_cast; linarith
                  rw [hP]
                  calc
                    (896 * (4 * (A : ℝ)) * w) ^ 2
                        = (896 * 4 * (A : ℝ)) ^ 2 * w ^ 2 := by ring
                    _ = (896 * 4 * (A : ℝ)) ^ 2 * 448 := by rw [hw2]
                    _ = ((7 : ℕ) : ℝ) * (((28672 * A : ℕ) : ℝ) ^ 2) := by push_cast; ring
                have hsq_nat : P_int.natAbs ^ 2 = 7 * (28672 * A) ^ 2 := by
                  have h1 : ((P_int.natAbs ^ 2 : ℕ) : ℝ) = ((7 * (28672 * A) ^ 2 : ℕ) : ℝ) := by
                    have hna : ((P_int.natAbs : ℕ) : ℝ) ^ 2 = (P_int : ℝ) ^ 2 := by
                      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
                    push_cast at hsq_R ⊢
                    rw [hna]
                    exact hsq_R
                  exact_mod_cast h1
                exact sq_ne_seven_mul_sq (by omega : 0 < 28672 * A) hsq_nat
            exact le_trans (Finset.card_le_card hsub) (by simp)
          omega
    · -- Odd `k ≥ 3`!
      by_cases hk5 : 5 ≤ k
      · -- Odd `k ≥ 5`: `j ↦ fR(c j)` is INJECTIVE, so `S_hit.card ≤ 1`, hence `vQ.natDegree ≥ k - 2 ≥ 3`!
        have hS_le1 : S_hit.card ≤ 1 := by
          refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
          have h1 : fR.eval (c j₁) = Rneg := (Finset.mem_filter.mp hj₁).2
          have h2 : fR.eval (c j₂) = Rneg := (Finset.mem_filter.mp hj₂).2
          exact hodd_inj hk_odd (h1.trans h2.symm)
        omega
      · -- `k = 3`: `f_3(c j) = ± 2/(3√3) ∉ ℚ`, so `S_hit = ∅` and `vQ.natDegree = 3`!
        have hk3 : k = 3 := by rcases hk_odd with ⟨r, hr⟩; omega
        subst hk3
        have hS0 : S_hit.card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro j hj
          have hv : fR.eval (c j) = Rneg := (Finset.mem_filter.mp hj).2
          set u : ℝ := c j + 2
          have hf3 : fR.eval (c j) = u ^ 3 - u := by
            dsimp only [fR, u]; rw [risingBlockPoly_eval]
            have : Finset.Icc 1 3 = {1, 2, 3} := by decide
            rw [this, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
            push_cast; ring
          have hf3' : fR.derivative.eval (c j) = 3 * u ^ 2 - 1 := by
            have hpoly : fR = (X + C 1) * (X + C 2) * (X + C 3) := by
              dsimp only [fR, risingBlockPoly]
              have : Finset.Icc 1 3 = {1, 2, 3} := by decide
              rw [this, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
              push_cast; ring
            rw [hpoly]
            simp only [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_X,
              Polynomial.derivative_C, add_zero, eval_add, eval_mul, eval_X, eval_C, one_mul, mul_one]
            dsimp only [u]; ring
          have hd := hc_deriv j
          rw [hf3'] at hd
          have hu2 : u ^ 2 = 1 / 3 := by linarith
          have hf3_sq : (fR.eval (c j)) ^ 2 = 4 / 27 := by
            rw [hf3]
            calc
              (u ^ 3 - u) ^ 2 = u ^ 2 * (u ^ 2 - 1) ^ 2 := by ring
              _ = (1 / 3) * (1 / 3 - 1) ^ 2 := by rw [hu2]
              _ = 4 / 27 := by norm_num
          rw [hv] at hf3_sq
          dsimp only [Rneg] at hf3_sq
          have hA_ne : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hsq_R : (4 : ℝ) * (4 * (A : ℝ)) ^ 2 = 27 * (B : ℝ) ^ 2 := by
            field_simp [hA_ne] at hf3_sq
            linarith
          have hsq_nat : 4 * (4 * A) ^ 2 = 27 * B ^ 2 := by
            have : ((4 * (4 * A) ^ 2 : ℕ) : ℝ) = ((27 * B ^ 2 : ℕ) : ℝ) := by
              push_cast; exact hsq_R
            exact_mod_cast this
          exact four_mul_sq_ne_27_mul_sq (by omega : 0 < B) hsq_nat
        omega
  exact ⟨uQ, vQ, hvQ_sqf, hvQ_deg_ge3, hvQ⟩

/-- Helper: if `W_P ^ k` and `W_Q ^ l` are associates in `K[t]` (i.e. `C c * W_P ^ k = W_Q ^ l`
with `c ≠ 0`), then `l * polyRadDeg W_P ≤ Nat.gcd k l * W_P.natDegree`!
(Algebraic Riemann–Hurwitz / Abhyankar at `∞`!) -/
lemma polyRadDeg_le_gcd_mul_deg_of_pow_assoc {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {c : K} (hc : c ≠ 0)
    {WP WQ : Polynomial K} (hWP : WP ≠ 0) (hWQ : WQ ≠ 0)
    (heq : C c * WP ^ k = WQ ^ l) :
    l * Path10.polyRadDeg WP ≤ Nat.gcd k l * WP.natDegree := by
  set g := Nat.gcd k l
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left l (by omega)
  set l' := l / g
  have hl_eq : l = g * l' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right k l)).symm
  have hl'_pos : 1 ≤ l' := by
    have : 0 < l' := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right k l)) hg_pos
    omega
  -- Claim: `(radPoly WP) ^ l' ∣ WP`!
  have hrad_pow_dvd : (Path10.radPoly WP) ^ l' ∣ WP := by
    refine Path10.pow_dvd_of_squarefree_of_irreducible_pow_dvd
      (Path10.radPoly WP).natDegree (Path10.radPoly WP) WP l' le_rfl
      (Path10.radPoly_ne_zero hWP) hWP (Path10.squarefree_radPoly hWP) ?_
    intro q hq_irr hq_rad
    -- For every irreducible `q ∣ WP`, let `a = emultiplicity q WP`, `b = emultiplicity q WQ`.
    -- Actually prove directly by counting multiplicity via `NormalizedGCDMonoid` / strong induction!
    have hq_dvd_WP : q ∣ WP := (Path10.irreducible_dvd_radPoly_iff hWP hq_irr).1.mp hq_rad
    -- Prove `∀ m, q ^ m ∣ WP → m < l' → False`? Better: extract max power `a ≥ 1` of `q` dividing `WP` and `b` dividing `WQ`!
    have hex_max : ∀ (P : Polynomial K), P ≠ 0 → ∃ a : ℕ, q ^ a ∣ P ∧ ¬ q ^ (a + 1) ∣ P := by
      intro P hP
      have hq_deg : 1 ≤ q.natDegree := by
        by_contra h0
        have hz : q.natDegree = 0 := by omega
        have hqu : IsUnit q := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hz]
          refine Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr ?_)
          intro h; exact hq_irr.ne_zero (by rw [Polynomial.eq_C_of_natDegree_eq_zero hz, h, map_zero])
        exact hq_irr.not_isUnit hqu
      have hbd : ∀ m : ℕ, q ^ m ∣ P → m ≤ P.natDegree := by
        intro m hm
        have hle := Polynomial.natDegree_le_of_dvd hm hP
        rw [Polynomial.natDegree_pow] at hle
        nlinarith
      -- Pick maximal `m ≤ P.natDegree` with `q ^ m ∣ P`
      classical
      set S := (Finset.range (P.natDegree + 1)).filter (fun m => q ^ m ∣ P)
      have h0_mem : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), by simp⟩
      have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
      set a := S.max' hS_ne
      have ha_dvd : q ^ a ∣ P := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
      have ha_not : ¬ q ^ (a + 1) ∣ P := by
        intro hnext
        have hle := hbd (a + 1) hnext
        have hmem : a + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnext⟩
        have hmax := Finset.le_max' S (a + 1) hmem
        omega
      exact ⟨a, ha_dvd, ha_not⟩
    obtain ⟨a, ha_dvd, ha_not⟩ := hex_max WP hWP
    obtain ⟨b, hb_dvd, hb_not⟩ := hex_max WQ hWQ
    have ha_pos : 1 ≤ a := by
      by_contra h0
      have : a = 0 := by omega
      rw [this, zero_add, pow_one] at ha_not
      exact ha_not hq_dvd_WP
    -- Show `k * a = l * b`!
    have hka_eq_lb : k * a = l * b := by
      rcases ha_dvd with ⟨U, hU⟩
      rcases hb_dvd with ⟨V, hV⟩
      have hq_not_U : ¬ q ∣ U := fun h => ha_not (by
        rcases h with ⟨W, hW⟩; exact ⟨W, by rw [hU, hW, pow_succ]; ring⟩)
      have hq_not_V : ¬ q ∣ V := fun h => hb_not (by
        rcases h with ⟨W, hW⟩; exact ⟨W, by rw [hV, hW, pow_succ]; ring⟩)
      have hpow_eq : C c * (q ^ (k * a) * U ^ k) = q ^ (l * b) * V ^ l := by
        calc
          C c * (q ^ (k * a) * U ^ k) = C c * ((q ^ a) ^ k * U ^ k) := by rw [← pow_mul, mul_comm a k]
          _ = C c * (q ^ a * U) ^ k := by rw [← mul_pow]
          _ = C c * WP ^ k := by rw [← hU]
          _ = WQ ^ l := heq
          _ = (q ^ b * V) ^ l := by rw [hV]
          _ = (q ^ b) ^ l * V ^ l := mul_pow _ _ _
          _ = q ^ (l * b) * V ^ l := by rw [← pow_mul, mul_comm b l]
      have hq_not_Uk : ¬ q ∣ C c * U ^ k := by
        intro h
        have h1 : q ∣ C c ∨ q ∣ U ^ k := hq_irr.prime.dvd_or_dvd h
        rcases h1 with hc_dvd | hUk_dvd
        · have hu : IsUnit (C c) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
          exact hq_irr.not_isUnit (isUnit_of_dvd_unit hc_dvd hu)
        · exact hq_not_U (hq_irr.prime.dvd_of_dvd_pow hUk_dvd)
      have hq_not_Vl : ¬ q ∣ V ^ l := fun h => hq_not_V (hq_irr.prime.dvd_of_dvd_pow h)
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hcancel : C c * U ^ k = q ^ (l * b - k * a) * V ^ l := by
          apply mul_left_cancel₀ (pow_ne_zero (k * a) hq_irr.ne_zero)
          calc
            q ^ (k * a) * (C c * U ^ k) = C c * (q ^ (k * a) * U ^ k) := by ring
            _ = q ^ (l * b) * V ^ l := hpow_eq
            _ = q ^ (k * a + (l * b - k * a)) * V ^ l := by congr 2; omega
            _ = q ^ (k * a) * (q ^ (l * b - k * a) * V ^ l) := by rw [pow_add, mul_assoc]
        have hqd : q ∣ C c * U ^ k := by
          rw [hcancel]
          exact dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) _
        exact hq_not_Uk hqd
      · have hcancel : V ^ l = q ^ (k * a - l * b) * (C c * U ^ k) := by
          apply mul_left_cancel₀ (pow_ne_zero (l * b) hq_irr.ne_zero)
          calc
            q ^ (l * b) * V ^ l = C c * (q ^ (k * a) * U ^ k) := hpow_eq.symm
            _ = q ^ (l * b + (k * a - l * b)) * (C c * U ^ k) := by rw [show l * b + (k * a - l * b) = k * a by omega]; ring
            _ = q ^ (l * b) * (q ^ (k * a - l * b) * (C c * U ^ k)) := by rw [pow_add, mul_assoc]
        have hqd : q ∣ V ^ l := by
          rw [hcancel]
          exact dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) _
        exact hq_not_Vl hqd
    -- Since `k * a = l * b`, `(l / gcd k l) ∣ a`, hence `l' ≤ a`, so `q ^ l' ∣ WP`!
    have hl'_dvd_a : l' ∣ a := by
      set k' := k / g
      have hk_eq : k = g * k' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left k l)).symm
      have hcop : Nat.Coprime k' l' := Nat.coprime_div_gcd_div_gcd hg_pos
      have hmul' : k' * a = l' * b := by
        apply Nat.eq_of_mul_eq_mul_left hg_pos
        calc
          g * (k' * a) = (g * k') * a := by ring
          _ = k * a := by rw [← hk_eq]
          _ = l * b := hka_eq_lb
          _ = (g * l') * b := by rw [hl_eq]
          _ = g * (l' * b) := by ring
      have hd : l' ∣ k' * a := ⟨b, hmul'⟩
      exact hcop.symm.dvd_of_dvd_mul_left hd
    have hl'_le_a : l' ≤ a := Nat.le_of_dvd (by omega) hl'_dvd_a
    exact dvd_trans (pow_dvd_pow q hl'_le_a) ha_dvd
  -- Take degrees: `l' * polyRadDeg WP ≤ WP.natDegree`, multiply by `g`!
  have hrad_deg : (Path10.radPoly WP).natDegree = Path10.polyRadDeg WP := by
    have hm := Polynomial.natDegree_mul (Path10.radPoly_ne_zero hWP) (Path10.gcd_deriv_ne_zero hWP)
    rw [Path10.radPoly_mul_gcd' hWP] at hm
    unfold Path10.polyRadDeg
    omega
  have hdeg_le := Polynomial.natDegree_le_of_dvd hrad_pow_dvd hWP
  rw [Polynomial.natDegree_pow, hrad_deg] at hdeg_le
  calc
    l * Path10.polyRadDeg WP = g * (l' * Path10.polyRadDeg WP) := by rw [hl_eq]; ring
    _ ≤ g * WP.natDegree := Nat.mul_le_mul_left g hdeg_le

private lemma homogPoly_mul_of_le {K : Type*} [CommRing K]
    (p q A B : Polynomial K) (dp dq : ℕ)
    (hdp : p.natDegree ≤ dp) (hdq : q.natDegree ≤ dq) :
    homogPoly (p * q) (dp + dq) A B = homogPoly p dp A B * homogPoly q dq A B := by
  unfold homogPoly
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  have hmaps : ∀ x ∈ Finset.range (dp + 1) ×ˢ Finset.range (dq + 1),
      x.1 + x.2 ∈ Finset.range (dp + dq + 1) := by
    intro x hx
    have h1 := Finset.mem_range.mp (Finset.mem_product.mp hx).1
    have h2 := Finset.mem_range.mp (Finset.mem_product.mp hx).2
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn_le : n ≤ dp + dq := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [Polynomial.coeff_mul, map_sum, Finset.sum_mul, Finset.sum_mul]
  symm
  have hsub : (Finset.range (dp + 1) ×ˢ Finset.range (dq + 1)).filter (fun x => x.1 + x.2 = n) ⊆
      Finset.HasAntidiagonal.antidiagonal n := by
    intro x hx
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (Finset.mem_filter.mp hx).2
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun x hx => ?_
    have hmem := Finset.mem_filter.mp hx
    have hx1 : x.1 ≤ dp := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hmem.1).1)
    have hx2 : x.2 ≤ dq := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hmem.1).2)
    have hsum : x.1 + x.2 = n := hmem.2
    have hexp : (dp - x.1) + (dq - x.2) = dp + dq - n := by omega
    rw [map_mul, ← hexp, ← hsum, pow_add, pow_add]
    ring
  · intro x hx hnot
    have hsum : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hout : ¬ (x.1 ≤ dp ∧ x.2 ≤ dq) := by
      intro ⟨h1, h2⟩
      apply hnot
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hsum⟩
    have hzero : p.coeff x.1 * q.coeff x.2 = 0 := by
      by_cases h1 : dp < x.1
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdp h1), zero_mul]
      · have h2 : dq < x.2 := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdq h2), mul_zero]
    rw [hzero, map_zero, zero_mul, zero_mul]

private lemma homogPoly_C_mul_eq {K : Type*} [CommRing K]
    (c : K) (p A B : Polynomial K) (dp : ℕ) :
    homogPoly (C c * p) dp A B = C c * homogPoly p dp A B := by
  unfold homogPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_C_mul, map_mul]; ring

private lemma cross_length_erdos677_curve_nonrational_l2 {k A B : ℕ}
    (hk : 3 ≤ k) (hA : 1 ≤ A) (hB : 1 ≤ B) (hno4 : ¬ (k = 4 ∧ B = 4 * A))
    {P₁ WP Q₁ WQ : Polynomial ℚ}
    (hWP : WP ≠ 0) (_hWQ : WQ ≠ 0)
    (hcopP : IsCoprime P₁ WP) (hcopQ : IsCoprime Q₁ WQ)
    (hDP_pos : 1 ≤ max P₁.natDegree WP.natDegree)
    (hDQ_pos : 1 ≤ max Q₁.natDegree WQ.natDegree)
    (heq : C (B : ℚ) * WP ^ k * (∏ i ∈ Finset.Icc (1 : ℕ) 2, (Q₁ + C (i : ℚ) * WQ)) =
           C (A : ℚ) * WQ ^ 2 * (∏ i ∈ Finset.Icc 1 k, (P₁ + C (i : ℚ) * WP))) : False := by
  obtain ⟨uQ, vQ, hvQ_sqf, hvQ_deg3, hvQ_eq⟩ :=
    cross_length_l2_squarefree_kernel_Q hk hA hB hno4
  have hquad_id : (C (B : ℚ) * (C 2 * Q₁ + C 3 * WQ)) ^ 2 * WP ^ k =
      WQ ^ 2 * (C (4 * (A : ℚ) * (B : ℚ)) * (∏ i ∈ Finset.Icc 1 k, (P₁ + C (i : ℚ) * WP)) +
        C ((B : ℚ) ^ 2) * WP ^ k) := by
    have hIcc2 : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
    rw [hIcc2, Finset.prod_insert (by simp), Finset.prod_singleton] at heq
    push_cast at heq
    calc
      (C (B : ℚ) * (C 2 * Q₁ + C 3 * WQ)) ^ 2 * WP ^ k
          = C (4 * (B : ℚ)) * (C (B : ℚ) * WP ^ k * ((Q₁ + C 1 * WQ) * (Q₁ + C 2 * WQ))) +
              C ((B : ℚ) ^ 2) * WQ ^ 2 * WP ^ k := by
            simp only [map_mul, map_pow, map_ofNat, map_one]; ring
      _ = C (4 * (B : ℚ)) * (C (A : ℚ) * WQ ^ 2 * ∏ i ∈ Finset.Icc 1 k, (P₁ + C (i : ℚ) * WP)) +
            C ((B : ℚ) ^ 2) * WQ ^ 2 * WP ^ k := by rw [heq]
      _ = WQ ^ 2 * (C (4 * (A : ℚ) * (B : ℚ)) * ∏ i ∈ Finset.Icc 1 k, (P₁ + C (i : ℚ) * WP) +
            C ((B : ℚ) ^ 2) * WP ^ k) := by
          simp only [map_mul, map_pow, map_ofNat]; ring
  set d := vQ.natDegree
  have hd_ge3 : 3 ≤ d := hvQ_deg3
  have hPQ_deg : (C (4 * (A : ℚ) * (B : ℚ)) * risingBlockPoly ℚ k + C ((B : ℚ) ^ 2)).natDegree = k := by
    have hc : (4 * (A : ℚ) * (B : ℚ)) ≠ 0 := by positivity
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · rw [Polynomial.natDegree_C_mul hc, risingBlockPoly_natDegree]
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul hc, risingBlockPoly_natDegree]; omega
  have huQ_ne : uQ ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num), zero_mul] at hvQ_eq
    have : (C (4 * (A : ℚ) * (B : ℚ)) * risingBlockPoly ℚ k + C ((B : ℚ) ^ 2)) ≠ 0 := by
      intro hz; rw [hz, Polynomial.natDegree_zero] at hPQ_deg; omega
    exact this hvQ_eq
  have hvQ_ne : vQ ≠ 0 := by
    intro h0; dsimp only [d] at hd_ge3; rw [h0, Polynomial.natDegree_zero] at hd_ge3; omega
  have hdeg_sum : 2 * uQ.natDegree + d = k := by
    have hm := Polynomial.natDegree_mul (pow_ne_zero 2 huQ_ne) hvQ_ne
    rw [← hvQ_eq, hPQ_deg, Polynomial.natDegree_pow] at hm
    omega
  let ψ : ℚ →+* ℂ := Rat.castHom ℂ
  have hψ_inj : Function.Injective ψ := Rat.cast_injective
  set vC : Polynomial ℂ := vQ.map ψ
  have hvC_deg : vC.natDegree = d := by
    dsimp only [vC]; rw [Polynomial.natDegree_map_eq_of_injective hψ_inj]
  have hvC_ne : vC ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hvC_deg; omega
  have hvC_sep : vC.Separable := by
    have hcop_v : IsCoprime vQ vQ.derivative := by
      have hgcd_u : IsUnit (EuclideanDomain.gcd vQ vQ.derivative) := by
        by_contra hnot
        have hg_ne : EuclideanDomain.gcd vQ vQ.derivative ≠ 0 := by
          intro h0; have : EuclideanDomain.gcd vQ vQ.derivative ∣ vQ := EuclideanDomain.gcd_dvd_left _ _
          rw [h0, zero_dvd_iff] at this; exact hvQ_ne this
        obtain ⟨q, hq_irr, hq_g⟩ := WfDvdMonoid.exists_irreducible_factor hnot hg_ne
        have hq_v : q ∣ vQ := dvd_trans hq_g (EuclideanDomain.gcd_dvd_left _ _)
        have hq_v' : q ∣ vQ.derivative := dvd_trans hq_g (EuclideanDomain.gcd_dvd_right _ _)
        rcases hq_v with ⟨S, hS⟩
        have hq_q'S : q ∣ q.derivative * S := by
          have hd' : vQ.derivative = q.derivative * S + q * S.derivative := by rw [hS, Polynomial.derivative_mul]
          rw [hd'] at hq_v'; exact (dvd_add_left (dvd_mul_right q _)).mp hq_v'
        have hq_not_q' : ¬ q ∣ q.derivative := by
          intro hdvd
          have hq_deg : 1 ≤ q.natDegree := by
            by_contra hlt; have h0 : q.natDegree = 0 := by omega
            exact hq_irr.not_isUnit (by
              rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
              refine Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun hc => hq_irr.ne_zero
                (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero])))
          have hq'_ne : q.derivative ≠ 0 := by
            intro h0
            have hcast : ((q.natDegree - 1 : ℕ) : ℚ) + 1 = (q.natDegree : ℚ) := by
              exact_mod_cast Nat.sub_add_cancel hq_deg
            have hc : q.derivative.coeff (q.natDegree - 1) = (q.natDegree : ℚ) * q.leadingCoeff := by
              rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hq_deg, Polynomial.leadingCoeff, hcast]; ring
            rw [h0, Polynomial.coeff_zero] at hc
            exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
              (Polynomial.leadingCoeff_ne_zero.mpr hq_irr.ne_zero) hc.symm
          have hle := Polynomial.natDegree_le_of_dvd hdvd hq'_ne
          have hlt := Polynomial.natDegree_derivative_lt (by omega : q.natDegree ≠ 0)
          omega
        have hq_S : q ∣ S := (hq_irr.prime.dvd_or_dvd hq_q'S).resolve_left hq_not_q'
        rcases hq_S with ⟨T, hT⟩
        exact hq_irr.not_isUnit (hvQ_sqf q ⟨T, by rw [hS, hT]; ring⟩)
      rcases hgcd_u with ⟨u, hu⟩
      have hbez := EuclideanDomain.gcd_eq_gcd_ab vQ vQ.derivative
      refine ⟨↑u⁻¹ * EuclideanDomain.gcdA vQ vQ.derivative, ↑u⁻¹ * EuclideanDomain.gcdB vQ vQ.derivative, ?_⟩
      have h1 : (↑u⁻¹ : Polynomial ℚ) * EuclideanDomain.gcd vQ vQ.derivative = 1 := by
        rw [← hu]; exact u.inv_mul
      calc
        ↑u⁻¹ * EuclideanDomain.gcdA vQ vQ.derivative * vQ +
            ↑u⁻¹ * EuclideanDomain.gcdB vQ vQ.derivative * vQ.derivative
            = ↑u⁻¹ * (vQ * EuclideanDomain.gcdA vQ vQ.derivative +
                vQ.derivative * EuclideanDomain.gcdB vQ vQ.derivative) := by ring
        _ = ↑u⁻¹ * EuclideanDomain.gcd vQ vQ.derivative := by rw [← hbez]
        _ = 1 := h1
    have h := hcop_v.map (Polynomial.mapRingHom ψ)
    simpa [Polynomial.Separable, vC, Polynomial.derivative_map] using h
  have hsplit_vC : vC.Splits := IsAlgClosed.splits vC
  have hroots_card : vC.roots.card = d := by rw [hsplit_vC.natDegree_eq_card_roots.symm, hvC_deg]
  have hroots_nd : vC.roots.Nodup := Polynomial.nodup_roots hvC_sep
  let e_fin : Fin d ≃ Fin vC.roots.toFinset.card :=
    finCongr (by rw [Multiset.toFinset_card_of_nodup hroots_nd, hroots_card])
  let α : Fin d → ℂ := fun i => (vC.roots.toFinset.equivFin.symm (e_fin i)).val
  have hα_inj : Function.Injective α := by
    intro i₁ i₂ h
    exact e_fin.injective (vC.roots.toFinset.equivFin.symm.injective (Subtype.ext h))
  have hvC_fac : vC = C vC.leadingCoeff * ∏ i : Fin d, (X - C (α i)) := by
    have h1 := hsplit_vC.eq_prod_roots
    have hprod_eq : (vC.roots.map (fun a => X - C a)).prod = ∏ i : Fin d, (X - C (α i)) := by
      have hfin : (vC.roots.map (fun a => X - C a)).prod = ∏ a ∈ vC.roots.toFinset, (X - C a) := by
        rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hroots_nd]
      rw [hfin, ← Finset.prod_coe_sort vC.roots.toFinset (fun a => X - C a)]
      symm
      exact Fintype.prod_equiv (e_fin.trans vC.roots.toFinset.equivFin.symm) _ _ (fun _ => rfl)
    rw [← hprod_eq]; exact h1
  set P₁C : Polynomial ℂ := P₁.map ψ
  set WPC : Polynomial ℂ := WP.map ψ
  set Q₁C : Polynomial ℂ := Q₁.map ψ
  set WQC : Polynomial ℂ := WQ.map ψ
  have hWPC_ne : WPC ≠ 0 := fun h => hWP (Polynomial.map_injective ψ hψ_inj (by simpa [WPC] using h))
  have hcopPC : IsCoprime P₁C WPC := hcopP.map (Polynomial.mapRingHom ψ)
  have hhomog_prod_lin : ∀ (s : Finset (Fin d)),
      homogPoly (∏ i ∈ s, (X - C (α i))) s.card P₁C WPC = ∏ i ∈ s, (P₁C - C (α i) * WPC) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [homogPoly]
    | @insert a t hat ih =>
      rw [Finset.prod_insert hat, Finset.card_insert_of_notMem hat, Finset.prod_insert hat,
        ← ih, add_comm]
      have hdeg_t : (∏ i ∈ t, (X - C (α i))).natDegree ≤ t.card := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
        simp
      rw [homogPoly_mul_of_le (X - C (α a)) _ P₁C WPC 1 t.card (by rw [Polynomial.natDegree_X_sub_C]) hdeg_t]
      congr 1
      unfold homogPoly
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C, pow_zero, pow_one, mul_one,
        one_mul, Nat.sub_self, Nat.sub_zero, zero_sub, sub_zero, map_neg, map_one, one_ne_zero,
        ↓reduceIte]
      ring
  have hhomog_vC : homogPoly vC d P₁C WPC = C vC.leadingCoeff * ∏ i : Fin d, (P₁C - C (α i) * WPC) := by
    conv_lhs => rw [hvC_fac]
    rw [homogPoly_C_mul_eq]
    have hcard : (Finset.univ : Finset (Fin d)).card = d := Fintype.card_fin d
    have hlin := hhomog_prod_lin Finset.univ
    rw [hcard] at hlin
    rw [hlin]
  set uC : Polynomial ℂ := uQ.map ψ
  have huC_deg : uC.natDegree = uQ.natDegree := Polynomial.natDegree_map_eq_of_injective hψ_inj uQ
  have hPQ_C_eq : C (ψ (4 * (A : ℚ) * (B : ℚ))) * risingBlockPoly ℂ k + C (ψ ((B : ℚ) ^ 2)) =
      uC ^ 2 * vC := by
    have hm := congrArg (Polynomial.map ψ) hvQ_eq
    simpa [uC, vC, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      risingBlockPoly_map ψ k] using hm
  have hhomog_C_only : ∀ c : ℂ, homogPoly (C c) k P₁C WPC = C c * WPC ^ k := by
    intro c
    unfold homogPoly
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi; simp [Polynomial.coeff_C, hi]
    · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos k))
  have hhomog_lhs :
      homogPoly (C (ψ (4 * (A : ℚ) * (B : ℚ))) * risingBlockPoly ℂ k + C (ψ ((B : ℚ) ^ 2))) k P₁C WPC =
        C (ψ (4 * (A : ℚ) * (B : ℚ))) * (∏ i ∈ Finset.Icc 1 k, (P₁C + C (i : ℂ) * WPC)) +
          C (ψ ((B : ℚ) ^ 2)) * WPC ^ k := by
    have h1 : homogPoly (C (ψ (4 * (A : ℚ) * (B : ℚ))) * risingBlockPoly ℂ k + C (ψ ((B : ℚ) ^ 2))) k P₁C WPC =
        homogPoly (C (ψ (4 * (A : ℚ) * (B : ℚ))) * risingBlockPoly ℂ k) k P₁C WPC +
          homogPoly (C (ψ ((B : ℚ) ^ 2))) k P₁C WPC := by
      unfold homogPoly
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.coeff_add, map_add]; ring
    rw [h1, homogPoly_C_mul_eq, homogPoly_risingBlockPoly, hhomog_C_only]
  have hhomog_rhs :
      homogPoly (uC ^ 2 * vC) k P₁C WPC =
        (homogPoly uC uQ.natDegree P₁C WPC) ^ 2 *
          (C vC.leadingCoeff * ∏ i : Fin d, (P₁C - C (α i) * WPC)) := by
    have hdeg_u2 : (uC ^ 2).natDegree ≤ uQ.natDegree + uQ.natDegree := by
      rw [Polynomial.natDegree_pow, huC_deg]; omega
    rw [← hdeg_sum, show 2 * uQ.natDegree = uQ.natDegree + uQ.natDegree by omega,
      homogPoly_mul_of_le (uC ^ 2) vC P₁C WPC (uQ.natDegree + uQ.natDegree) d hdeg_u2 (by omega),
      sq uC, homogPoly_mul_of_le uC uC P₁C WPC uQ.natDegree uQ.natDegree (by omega) (by omega),
      ← sq, hhomog_vC]
  have hquad_C : (C (B : ℂ) * (C 2 * Q₁C + C 3 * WQC)) ^ 2 * WPC ^ k =
      WQC ^ 2 * ((homogPoly uC uQ.natDegree P₁C WPC) ^ 2 *
        (C vC.leadingCoeff * ∏ i : Fin d, (P₁C - C (α i) * WPC))) := by
    have hm := congrArg (Polynomial.map ψ) hquad_id
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_prod] at hm
    have hprod_C : (∏ i ∈ Finset.Icc 1 k, (P₁.map ψ + C (ψ (i : ℚ)) * WP.map ψ)) =
        ∏ i ∈ Finset.Icc 1 k, (P₁C + C (i : ℂ) * WPC) := by
      refine Finset.prod_congr rfl fun i _ => by simp [P₁C, WPC, ψ]
    have hB_C : ψ (B : ℚ) = (B : ℂ) := by simp [ψ]
    rw [hB_C, hprod_C] at hm
    have hhom_eq : C (ψ (4 * (A : ℚ) * (B : ℚ))) * (∏ i ∈ Finset.Icc 1 k, (P₁C + C (i : ℂ) * WPC)) +
        C (ψ ((B : ℚ) ^ 2)) * WPC ^ k =
        (homogPoly uC uQ.natDegree P₁C WPC) ^ 2 *
          (C vC.leadingCoeff * ∏ i : Fin d, (P₁C - C (α i) * WPC)) := by
      rw [← hhomog_lhs, hPQ_C_eq, hhomog_rhs]
    change (C (B : ℂ) * (C 2 * Q₁C + C 3 * WQC)) ^ 2 * WPC ^ k =
        WQC ^ 2 * (C (ψ (4 * (A : ℚ) * (B : ℚ))) * (∏ i ∈ Finset.Icc 1 k, (P₁C + C (i : ℂ) * WPC)) +
          C (ψ ((B : ℚ) ^ 2)) * WPC ^ k) at hm
    rw [hm, hhom_eq]
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq vC.leadingCoeff (by norm_num : 0 < 2)
  set U_raw : Polynomial ℂ := C (B : ℂ) * (C 2 * Q₁C + C 3 * WQC) * WPC ^ uQ.natDegree
  set V_raw : Polynomial ℂ := WQC * homogPoly uC uQ.natDegree P₁C WPC * C β
  have hUV_raw : U_raw ^ 2 * WPC ^ d = V_raw ^ 2 * ∏ i : Fin d, (P₁C - C (α i) * WPC) := by
    have hpow_k : WPC ^ k = (WPC ^ uQ.natDegree) ^ 2 * WPC ^ d := by
      rw [← hdeg_sum, pow_add, pow_mul']
    dsimp only [U_raw, V_raw]
    calc
      (C (B : ℂ) * (C 2 * Q₁C + C 3 * WQC) * WPC ^ uQ.natDegree) ^ 2 * WPC ^ d
          = (C (B : ℂ) * (C 2 * Q₁C + C 3 * WQC)) ^ 2 * ((WPC ^ uQ.natDegree) ^ 2 * WPC ^ d) := by ring
      _ = (C (B : ℂ) * (C 2 * Q₁C + C 3 * WQC)) ^ 2 * WPC ^ k := by rw [← hpow_k]
      _ = WQC ^ 2 * ((homogPoly uC uQ.natDegree P₁C WPC) ^ 2 *
            (C vC.leadingCoeff * ∏ i : Fin d, (P₁C - C (α i) * WPC))) := hquad_C
      _ = (WQC * homogPoly uC uQ.natDegree P₁C WPC * C β) ^ 2 *
            ∏ i : Fin d, (P₁C - C (α i) * WPC) := by rw [← hβ, map_pow]; ring
  have hU_raw_ne : U_raw ≠ 0 := by
    intro h0
    have hB_C_ne : (C (B : ℂ) : Polynomial ℂ) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
    have hlin0 : C 2 * Q₁C + C 3 * WQC = 0 := by
      rcases mul_eq_zero.mp h0 with h1 | h2
      · exact (mul_eq_zero.mp h1).resolve_left hB_C_ne
      · exact absurd h2 (pow_ne_zero _ hWPC_ne)
    have hlinQ : C (2 : ℚ) * Q₁ + C (3 : ℚ) * WQ = 0 := by
      apply Polynomial.map_injective ψ hψ_inj
      simpa [Q₁C, WQC, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] using hlin0
    have hQ1_eq : Q₁ = C (-3 / 2 : ℚ) * WQ := by
      have h2ne : (2 : ℚ) ≠ 0 := by norm_num
      have h1 : C (2 : ℚ) * Q₁ = C (-3 : ℚ) * WQ := by
        have : C (-3 : ℚ) * WQ = -(C (3 : ℚ) * WQ) := by rw [map_neg]; ring
        rw [this]; exact eq_neg_of_add_eq_zero_left hlinQ
      calc
        Q₁ = C (2 : ℚ)⁻¹ * (C (2 : ℚ) * Q₁) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ h2ne, map_one, one_mul]
        _ = C (2 : ℚ)⁻¹ * (C (-3 : ℚ) * WQ) := by rw [h1]
        _ = C (-3 / 2 : ℚ) * WQ := by rw [← mul_assoc, ← map_mul]; congr 2; norm_num
    have hWQ_unit : IsUnit WQ := by
      rcases hcopQ with ⟨a, b, hab⟩
      rw [hQ1_eq] at hab
      exact isUnit_of_dvd_one ⟨a * C (-3 / 2 : ℚ) + b, by linear_combination hab.symm⟩
    have hWQ_deg0 : WQ.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hWQ_unit
    have hQ1_deg0 : Q₁.natDegree = 0 := by
      rw [hQ1_eq, Polynomial.natDegree_C_mul (by norm_num), hWQ_deg0]
    omega
  have hV_raw_ne : V_raw ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), zero_mul] at hUV_raw
    exact mul_ne_zero (pow_ne_zero 2 hU_raw_ne) (pow_ne_zero d hWPC_ne) hUV_raw
  have hP₁C_ne : P₁C ≠ 0 := by
    intro h0
    have hP10 : P₁ = 0 := Polynomial.map_injective ψ hψ_inj (by simpa [P₁C] using h0)
    rw [hP10] at hcopP
    have hWP_u : IsUnit WP := by
      rcases hcopP with ⟨a, b, hab⟩
      exact isUnit_of_dvd_one ⟨b, by linear_combination hab.symm⟩
    have hWP_d0 : WP.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hWP_u
    rw [hP10, Polynomial.natDegree_zero, hWP_d0] at hDP_pos
    omega
  set G : Polynomial ℂ := EuclideanDomain.gcd U_raw V_raw
  have hG_ne : G ≠ 0 := fun h0 => hU_raw_ne (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left U_raw V_raw))
  set U : Polynomial ℂ := U_raw / G
  set V : Polynomial ℂ := V_raw / G
  have hGU : G * U = U_raw := EuclideanDomain.mul_div_cancel' hG_ne (EuclideanDomain.gcd_dvd_left _ _)
  have hGV : G * V = V_raw := EuclideanDomain.mul_div_cancel' hG_ne (EuclideanDomain.gcd_dvd_right _ _)
  have hU_ne : U ≠ 0 := fun h0 => hU_raw_ne (by rw [← hGU, h0, mul_zero])
  have hV_ne : V ≠ 0 := fun h0 => hV_raw_ne (by rw [← hGV, h0, mul_zero])
  have hcopUV : IsCoprime U V := by
    have hbez := EuclideanDomain.gcd_eq_gcd_ab U_raw V_raw
    refine ⟨EuclideanDomain.gcdA U_raw V_raw, EuclideanDomain.gcdB U_raw V_raw, ?_⟩
    apply mul_left_cancel₀ hG_ne
    calc
      G * (EuclideanDomain.gcdA U_raw V_raw * U + EuclideanDomain.gcdB U_raw V_raw * V)
          = (G * U) * EuclideanDomain.gcdA U_raw V_raw + (G * V) * EuclideanDomain.gcdB U_raw V_raw := by ring
      _ = U_raw * EuclideanDomain.gcdA U_raw V_raw + V_raw * EuclideanDomain.gcdB U_raw V_raw := by rw [hGU, hGV]
      _ = G := hbez.symm
      _ = G * 1 := (mul_one G).symm
  have hUV_eq : U ^ 2 * WPC ^ d = V ^ 2 * ∏ i : Fin d, (P₁C - C (α i) * WPC) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hG_ne)
    calc
      G ^ 2 * (U ^ 2 * WPC ^ d) = (G * U) ^ 2 * WPC ^ d := by rw [mul_pow]; ring
      _ = U_raw ^ 2 * WPC ^ d := by rw [hGU]
      _ = V_raw ^ 2 * ∏ i : Fin d, (P₁C - C (α i) * WPC) := hUV_raw
      _ = (G * V) ^ 2 * ∏ i : Fin d, (P₁C - C (α i) * WPC) := by rw [hGV]
      _ = G ^ 2 * (V ^ 2 * ∏ i : Fin d, (P₁C - C (α i) * WPC)) := by rw [mul_pow]; ring
  have hgenus : d + d.gcd 2 ≤ 2 * (d - 1) := by
    have hg2 : d.gcd 2 ≤ 2 := Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_right d 2)
    by_cases hd3 : d = 3
    · rw [hd3]; decide
    · omega
  have ⟨hP₁C_d0, hWPC_d0⟩ := Path10.polynomial_superelliptic_genus_ge_one_constant
    (by omega : 2 ≤ d) (le_refl 2) hgenus α hα_inj hP₁C_ne hWPC_ne hU_ne hV_ne hcopPC hcopUV hUV_eq
  rw [Polynomial.natDegree_map_eq_of_injective hψ_inj] at hP₁C_d0 hWPC_d0
  omega

set_option maxHeartbeats 600000 in
/-- **Theorem 12.10 (100% Unconditional — Cross-Length Erdős #677 Curve Non-Rationality
for ALL `k > ℓ ≥ 2` and ALL `A, B ≥ 1` Except the Single Degenerate Identity `(4, 2, B = 4A)`)**:
Powered by unconditional `Path10.poly_ATG_theoremB` and `Path10.polynomial_superelliptic_genus_ge_one_constant`:
for EVERY `k > ℓ ≥ 2` and EVERY `A, B ≥ 1` with `¬ (k = 4 ∧ l = 2 ∧ B = 4 * A)`,
the homogenized cross-length curve
`C B * WP ^ k * ∏_{i=1}^ℓ (Q₁ + i * WQ) = C A * WQ ^ ℓ * ∏_{i=1}^k (P₁ + i * WP)`
(with `WP, WQ ≠ 0`, `IsCoprime P₁ WP`, `IsCoprime Q₁ WQ`) has **ZERO nonconstant `ℚ(t)`-solutions**
(`P₁, WP, Q₁, WQ` are all constant — NO irreducible component has genus `0`!)! -/
theorem cross_length_erdos677_curve_nonrational_all {k l A B : ℕ}
    (hl : 2 ≤ l) (hkl : l < k) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hno4 : ¬ (k = 4 ∧ l = 2 ∧ B = 4 * A))
    {P₁ WP Q₁ WQ : Polynomial ℚ}
    (hWP : WP ≠ 0) (hWQ : WQ ≠ 0)
    (hcopP : IsCoprime P₁ WP) (hcopQ : IsCoprime Q₁ WQ)
    (heq : C (B : ℚ) * WP ^ k * (∏ i ∈ Finset.Icc 1 l, (Q₁ + C (i : ℚ) * WQ)) =
           C (A : ℚ) * WQ ^ l * (∏ i ∈ Finset.Icc 1 k, (P₁ + C (i : ℚ) * WP))) :
    P₁.natDegree = 0 ∧ WP.natDegree = 0 ∧ Q₁.natDegree = 0 ∧ WQ.natDegree = 0 := by
  -- Step 1: Prove `WP ^ k` and `WQ ^ l` are associates over `ℚ`, so `k * WP.natDegree = l * WQ.natDegree`
  have hcop_Pprod : IsCoprime WP (∏ i ∈ Finset.Icc 1 k, (P₁ + C (i : ℚ) * WP)) := by
    refine IsCoprime.prod_right fun i _ => ?_
    rcases hcopP with ⟨u, v, huv⟩
    refine ⟨v - u * C (i : ℚ), u, ?_⟩
    calc
      (v - u * C (i : ℚ)) * WP + u * (P₁ + C (i : ℚ) * WP) = u * P₁ + v * WP := by ring
      _ = 1 := huv
  have hcop_Qprod : IsCoprime WQ (∏ i ∈ Finset.Icc 1 l, (Q₁ + C (i : ℚ) * WQ)) := by
    refine IsCoprime.prod_right fun i _ => ?_
    rcases hcopQ with ⟨u, v, huv⟩
    refine ⟨v - u * C (i : ℚ), u, ?_⟩
    calc
      (v - u * C (i : ℚ)) * WQ + u * (Q₁ + C (i : ℚ) * WQ) = u * Q₁ + v * WQ := by ring
      _ = 1 := huv
  have hA_ne : (A : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hB_ne : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hWPk_dvd : WP ^ k ∣ WQ ^ l := by
    have h1 : WP ^ k ∣ WQ ^ l * (C (A : ℚ) * ∏ i ∈ Finset.Icc 1 k, (P₁ + C (i : ℚ) * WP)) := by
      refine ⟨C (B : ℚ) * ∏ i ∈ Finset.Icc 1 l, (Q₁ + C (i : ℚ) * WQ), ?_⟩
      calc
        WQ ^ l * (C (A : ℚ) * ∏ i ∈ Finset.Icc 1 k, (P₁ + C (i : ℚ) * WP))
            = C (A : ℚ) * WQ ^ l * ∏ i ∈ Finset.Icc 1 k, (P₁ + C (i : ℚ) * WP) := by ring
        _ = C (B : ℚ) * WP ^ k * ∏ i ∈ Finset.Icc 1 l, (Q₁ + C (i : ℚ) * WQ) := heq.symm
        _ = WP ^ k * (C (B : ℚ) * ∏ i ∈ Finset.Icc 1 l, (Q₁ + C (i : ℚ) * WQ)) := by ring
    have hcopA : IsCoprime (WP ^ k) (C (A : ℚ)) :=
      ⟨0, C (A : ℚ)⁻¹, by rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ hA_ne, map_one]⟩
    have hcop_rhs : IsCoprime (WP ^ k) (C (A : ℚ) * ∏ i ∈ Finset.Icc 1 k, (P₁ + C (i : ℚ) * WP)) :=
      hcopA.mul_right (hcop_Pprod.pow_left)
    exact hcop_rhs.dvd_of_dvd_mul_right h1
  have hWQl_dvd : WQ ^ l ∣ WP ^ k := by
    have h1 : WQ ^ l ∣ WP ^ k * (C (B : ℚ) * ∏ i ∈ Finset.Icc 1 l, (Q₁ + C (i : ℚ) * WQ)) := by
      refine ⟨C (A : ℚ) * ∏ i ∈ Finset.Icc 1 k, (P₁ + C (i : ℚ) * WP), ?_⟩
      calc
        WP ^ k * (C (B : ℚ) * ∏ i ∈ Finset.Icc 1 l, (Q₁ + C (i : ℚ) * WQ))
            = C (B : ℚ) * WP ^ k * ∏ i ∈ Finset.Icc 1 l, (Q₁ + C (i : ℚ) * WQ) := by ring
        _ = C (A : ℚ) * WQ ^ l * ∏ i ∈ Finset.Icc 1 k, (P₁ + C (i : ℚ) * WP) := heq
        _ = WQ ^ l * (C (A : ℚ) * ∏ i ∈ Finset.Icc 1 k, (P₁ + C (i : ℚ) * WP)) := by ring
    have hcopB : IsCoprime (WQ ^ l) (C (B : ℚ)) :=
      ⟨0, C (B : ℚ)⁻¹, by rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ hB_ne, map_one]⟩
    have hcop_rhs : IsCoprime (WQ ^ l) (C (B : ℚ) * ∏ i ∈ Finset.Icc 1 l, (Q₁ + C (i : ℚ) * WQ)) :=
      hcopB.mul_right (hcop_Qprod.pow_left)
    exact hcop_rhs.dvd_of_dvd_mul_right h1
  -- Extract nonzero constant `γ ∈ ℚ` with `C γ * WP ^ k = WQ ^ l`!
  obtain ⟨uW, huW⟩ := hWPk_dvd
  have hWPk_dvd' : WP ^ k ∣ WQ ^ l := ⟨uW, huW⟩
  have huW_ne : uW ≠ 0 := fun h0 => (pow_ne_zero l hWQ) (by rw [huW, h0, mul_zero])
  have hdeg_W : k * WP.natDegree = l * WQ.natDegree := by
    have h1 := Polynomial.natDegree_le_of_dvd hWPk_dvd' (pow_ne_zero l hWQ)
    have h2 := Polynomial.natDegree_le_of_dvd hWQl_dvd (pow_ne_zero k hWP)
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow] at h1 h2
    omega
  have huW_deg0 : uW.natDegree = 0 := by
    have hm := Polynomial.natDegree_mul (pow_ne_zero k hWP) huW_ne
    rw [← huW, Polynomial.natDegree_pow, Polynomial.natDegree_pow] at hm
    omega
  set γ : ℚ := uW.coeff 0
  have hγ_ne : γ ≠ 0 := by
    intro h0
    apply huW_ne
    rw [Polynomial.eq_C_of_natDegree_eq_zero huW_deg0]
    change C γ = 0
    rw [h0, map_zero]
  have hW_assoc : C γ * WP ^ k = WQ ^ l := by
    rw [huW, Polynomial.eq_C_of_natDegree_eq_zero huW_deg0, mul_comm]
  -- Cancel `WP ^ k` from `heq` to get `C (B / (A * γ)) * ∏(Q₁ + i WQ) = ∏(P₁ + i WP)`!
  have hprod_eq : C (B : ℚ) * (∏ i ∈ Finset.Icc 1 l, (Q₁ + C (i : ℚ) * WQ)) =
      C ((A : ℚ) * γ) * (∏ i ∈ Finset.Icc 1 k, (P₁ + C (i : ℚ) * WP)) := by
    apply mul_left_cancel₀ (pow_ne_zero k hWP)
    calc
      WP ^ k * (C (B : ℚ) * ∏ i ∈ Finset.Icc 1 l, (Q₁ + C (i : ℚ) * WQ))
          = C (B : ℚ) * WP ^ k * ∏ i ∈ Finset.Icc 1 l, (Q₁ + C (i : ℚ) * WQ) := by ring
      _ = C (A : ℚ) * WQ ^ l * ∏ i ∈ Finset.Icc 1 k, (P₁ + C (i : ℚ) * WP) := heq
      _ = C (A : ℚ) * (C γ * WP ^ k) * ∏ i ∈ Finset.Icc 1 k, (P₁ + C (i : ℚ) * WP) := by rw [← hW_assoc]
      _ = WP ^ k * (C ((A : ℚ) * γ) * ∏ i ∈ Finset.Icc 1 k, (P₁ + C (i : ℚ) * WP)) := by rw [map_mul]; ring
  -- Helper: `max (∏_{i=1}^m (X₁ + i Y)).natDegree (Y ^ m).natDegree = m * max X₁.natDegree Y.natDegree`
  have hmax_block_deg : ∀ (m : ℕ) (X₁ Y : Polynomial ℚ), 1 ≤ m → Y ≠ 0 →
      max (∏ i ∈ Finset.Icc 1 m, (X₁ + C (i : ℚ) * Y)).natDegree (Y ^ m).natDegree =
        m * max X₁.natDegree Y.natDegree := by
    intro m X₁ Y hm hY
    by_cases hgt : Y.natDegree < X₁.natDegree
    · have hprod_deg : (∏ i ∈ Finset.Icc 1 m, (X₁ + C (i : ℚ) * Y)).natDegree = m * X₁.natDegree := by
        have hne_each : ∀ i ∈ Finset.Icc 1 m, X₁ + C (i : ℚ) * Y ≠ 0 := by
          intro i hi h0
          have hi_ne : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := Finset.mem_Icc.mp hi; omega)
          have h1 : X₁ = -(C (i : ℚ) * Y) := eq_neg_of_add_eq_zero_left h0
          have hd := congrArg Polynomial.natDegree h1
          rw [Polynomial.natDegree_neg, Polynomial.natDegree_C_mul hi_ne] at hd
          omega
        rw [Polynomial.natDegree_prod _ _ hne_each]
        have heach : ∀ i ∈ Finset.Icc 1 m, (X₁ + C (i : ℚ) * Y).natDegree = X₁.natDegree := by
          intro i hi
          have hi_ne : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := Finset.mem_Icc.mp hi; omega)
          exact Polynomial.natDegree_add_eq_left_of_natDegree_lt
            (by rw [Polynomial.natDegree_C_mul hi_ne]; exact hgt)
        rw [Finset.sum_congr rfl heach, Finset.sum_const, Nat.card_Icc,
          show m + 1 - 1 = m by omega, smul_eq_mul]
      rw [hprod_deg, Polynomial.natDegree_pow, max_eq_left hgt.le,
        max_eq_left (Nat.mul_le_mul_left m hgt.le)]
    · have hle : X₁.natDegree ≤ Y.natDegree := by omega
      have hprod_le : (∏ i ∈ Finset.Icc 1 m, (X₁ + C (i : ℚ) * Y)).natDegree ≤ m * Y.natDegree := by
        calc
          (∏ i ∈ Finset.Icc 1 m, (X₁ + C (i : ℚ) * Y)).natDegree
              ≤ ∑ i ∈ Finset.Icc 1 m, (X₁ + C (i : ℚ) * Y).natDegree := Polynomial.natDegree_prod_le _ _
          _ ≤ ∑ _i ∈ Finset.Icc 1 m, Y.natDegree := by
                refine Finset.sum_le_sum fun i hi => ?_
                have hi_ne : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := Finset.mem_Icc.mp hi; omega)
                exact le_trans (Polynomial.natDegree_add_le _ _)
                  (max_le hle (by rw [Polynomial.natDegree_C_mul hi_ne]))
          _ = m * Y.natDegree := by rw [Finset.sum_const, Nat.card_Icc, show m + 1 - 1 = m by omega, smul_eq_mul]
      rw [Polynomial.natDegree_pow, max_eq_right hle, max_eq_right hprod_le]
  set DP := max P₁.natDegree WP.natDegree
  set DQ := max Q₁.natDegree WQ.natDegree
  have hDP_DQ : k * DP = l * DQ := by
    have h1 := hmax_block_deg k P₁ WP (by omega) hWP
    have h2 := hmax_block_deg l Q₁ WQ (by omega) hWQ
    have hprod_deg_eq : (∏ i ∈ Finset.Icc 1 l, (Q₁ + C (i : ℚ) * WQ)).natDegree =
        (∏ i ∈ Finset.Icc 1 k, (P₁ + C (i : ℚ) * WP)).natDegree := by
      have hc := congrArg Polynomial.natDegree hprod_eq
      rw [Polynomial.natDegree_C_mul hB_ne, Polynomial.natDegree_C_mul (mul_ne_zero hA_ne hγ_ne)] at hc
      exact hc
    have hpow_deg_eq : (WP ^ k).natDegree = (WQ ^ l).natDegree := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow]; exact hdeg_W
    dsimp only [DP, DQ]
    rw [← h1, ← h2, hprod_deg_eq, hpow_deg_eq]
  -- If `DP = 0`, then `DQ = 0`, and all 4 degrees are `0`!
  by_cases hDP0 : DP = 0
  · have hDQ0 : DQ = 0 := by
      rw [hDP0, mul_zero] at hDP_DQ
      exact (mul_eq_zero.mp hDP_DQ.symm).resolve_left (by omega)
    dsimp only [DP, DQ] at hDP0 hDQ0
    exact ⟨by omega, by omega, by omega, by omega⟩
  exfalso
  have hDP_pos : 1 ≤ DP := by omega
  have hDQ_pos : 1 ≤ DQ := by
    by_contra h0
    have hDQ0 : DQ = 0 := by omega
    rw [hDQ0, mul_zero] at hDP_DQ
    exact hDP0 ((mul_eq_zero.mp hDP_DQ).resolve_left (by omega))
  -- Split into `l = 2` (hyperelliptic over `ℂ`) vs `3 ≤ l` (critical-value dichotomy over `ℝ`)!
  by_cases hl2 : l = 2
  · subst hl2
    exact cross_length_erdos677_curve_nonrational_l2 (by omega : 3 ≤ k) hA hB
      (fun ⟨h1, h2⟩ => hno4 ⟨h1, rfl, h2⟩) hWP hWQ hcopP hcopQ hDP_pos hDQ_pos heq
  · -- Case `3 ≤ l < k`: apply `cross_length_critical_overlap_dichotomy` + `Path10.poly_ATG_theoremB`!
    have hl3 : 3 ≤ l := by omega
    let φ : ℚ →+* ℝ := Rat.castHom ℝ
    have hφ_inj : Function.Injective φ := Rat.cast_injective
    set R : ℝ := (A : ℝ) / (B : ℝ)
    have hR_pos : 0 < R := by dsimp only [R]; positivity
    obtain ⟨ck, cl, hck_inj, hcl_inj, hck_deriv, hcl_deriv, _, _, _, _, hdich⟩ :=
      cross_length_critical_overlap_dichotomy hl3 hkl hR_pos
    set P₁R : Polynomial ℝ := P₁.map φ
    set WPR : Polynomial ℝ := WP.map φ
    set Q₁R : Polynomial ℝ := Q₁.map φ
    set WQR : Polynomial ℝ := WQ.map φ
    have hWPR_ne : WPR ≠ 0 := fun h => hWP (Polynomial.map_injective φ hφ_inj (by simpa [WPR] using h))
    have hWQR_ne : WQR ≠ 0 := fun h => hWQ (Polynomial.map_injective φ hφ_inj (by simpa [WQR] using h))
    have hcopPR : IsCoprime P₁R WPR := hcopP.map (Polynomial.mapRingHom φ)
    have hDP_R : max P₁R.natDegree WPR.natDegree = DP := by
      dsimp only [P₁R, WPR, DP]
      rw [Polynomial.natDegree_map_eq_of_injective hφ_inj, Polynomial.natDegree_map_eq_of_injective hφ_inj]
    have hDQ_R : max Q₁R.natDegree WQR.natDegree = DQ := by
      dsimp only [Q₁R, WQR, DQ]
      rw [Polynomial.natDegree_map_eq_of_injective hφ_inj, Polynomial.natDegree_map_eq_of_injective hφ_inj]
    have hγR_ne : φ γ ≠ 0 := fun h => hγ_ne (hφ_inj (by simpa using h))
    have hW_assoc_R : C (φ γ) * WPR ^ k = WQR ^ l := by
      have hm := congrArg (Polynomial.map φ) hW_assoc
      simpa [WPR, WQR, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow] using hm
    have hprod_eq_R : C (B : ℝ) * (∏ i ∈ Finset.Icc 1 l, (Q₁R + C (i : ℝ) * WQR)) =
        C ((A : ℝ) * φ γ) * (∏ i ∈ Finset.Icc 1 k, (P₁R + C (i : ℝ) * WPR)) := by
      have hm := congrArg (Polynomial.map φ) hprod_eq
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, Polynomial.map_add] at hm
      have hB_R : φ (B : ℚ) = (B : ℝ) := by simp [φ]
      have hA_R : φ ((A : ℚ) * γ) = (A : ℝ) * φ γ := by simp [φ]
      have hPL : (∏ i ∈ Finset.Icc 1 l, (Q₁.map φ + C (φ (i : ℚ)) * WQ.map φ)) =
          ∏ i ∈ Finset.Icc 1 l, (Q₁R + C (i : ℝ) * WQR) :=
        Finset.prod_congr rfl fun i _ => by simp [Q₁R, WQR, φ]
      have hPK : (∏ i ∈ Finset.Icc 1 k, (P₁.map φ + C (φ (i : ℚ)) * WP.map φ)) =
          ∏ i ∈ Finset.Icc 1 k, (P₁R + C (i : ℝ) * WPR) :=
        Finset.prod_congr rfl fun i _ => by simp [P₁R, WPR, φ]
      rw [hB_R, hA_R, hPL, hPK] at hm
      exact hm
    set Z₁ : Polynomial ℝ := ∏ i ∈ Finset.Icc 1 k, (P₁R + C (i : ℝ) * WPR)
    set Z₂ : Polynomial ℝ := WPR ^ k
    have hZ₂_ne : Z₂ ≠ 0 := pow_ne_zero k hWPR_ne
    have hcop_Z : IsCoprime Z₁ Z₂ := by
      have h1 : IsCoprime WPR Z₁ := by
        refine IsCoprime.prod_right fun i _ => ?_
        rcases hcopPR with ⟨u, v, huv⟩
        refine ⟨v - u * C (i : ℝ), u, ?_⟩
        calc
          (v - u * C (i : ℝ)) * WPR + u * (P₁R + C (i : ℝ) * WPR) = u * P₁R + v * WPR := by ring
          _ = 1 := huv
      exact (h1.pow_left).symm
    have hZ₁_ne : Z₁ ≠ 0 := by
      intro h0
      rw [h0] at hcop_Z
      have hZ2_u : IsUnit Z₂ := by
        rcases hcop_Z with ⟨a, b, hab⟩
        exact isUnit_of_dvd_one ⟨b, by linear_combination hab.symm⟩
      have hZ2_d0 : Z₂.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hZ2_u
      dsimp only [Z₂] at hZ2_d0
      rw [Polynomial.natDegree_pow] at hZ2_d0
      have hWPR_d0 : WPR.natDegree = 0 := (mul_eq_zero.mp hZ2_d0).resolve_left (by omega)
      rw [Finset.prod_eq_zero_iff] at h0
      rcases h0 with ⟨i, _, hi0⟩
      have hP1_eq : P₁R = -(C (i : ℝ) * WPR) := eq_neg_of_add_eq_zero_left hi0
      have hP1_d0 : P₁R.natDegree = 0 := by
        have hle := Polynomial.natDegree_mul_le (p := C (i : ℝ)) (q := WPR)
        rw [hP1_eq, Polynomial.natDegree_neg]
        rw [Polynomial.natDegree_C, hWPR_d0, add_zero] at hle
        omega
      omega
    have hZ_max_deg : max Z₁.natDegree Z₂.natDegree = k * DP := by
      have hZ1_eq : Z₁ = (∏ i ∈ Finset.Icc 1 k, (P₁ + C (i : ℚ) * WP)).map φ := by
        rw [Polynomial.map_prod]
        exact Finset.prod_congr rfl fun i _ => by simp [P₁R, WPR, φ]
      have hZ2_eq : Z₂ = (WP ^ k).map φ := by simp [Z₂, WPR]
      rw [hZ1_eq, hZ2_eq, Polynomial.natDegree_map_eq_of_injective hφ_inj,
        Polynomial.natDegree_map_eq_of_injective hφ_inj]
      exact hmax_block_deg k P₁ WP (by omega) hWP
    have hshift_Z : ∀ α : ℝ,
        C ((A : ℝ) * φ γ) * (Z₁ - C α * Z₂) =
          C (B : ℝ) * ((∏ i ∈ Finset.Icc 1 l, (Q₁R + C (i : ℝ) * WQR)) - C (R * α) * WQR ^ l) := by
      intro α
      have hB_neR : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hBR : (B : ℝ) * (R * α) = (A : ℝ) * α := by dsimp only [R]; field_simp [hB_neR]
      calc
        C ((A : ℝ) * φ γ) * (Z₁ - C α * Z₂)
            = C ((A : ℝ) * φ γ) * Z₁ - C ((A : ℝ) * α) * (C (φ γ) * WPR ^ k) := by
              simp only [Z₂, map_mul]; ring
        _ = C (B : ℝ) * (∏ i ∈ Finset.Icc 1 l, (Q₁R + C (i : ℝ) * WQR)) -
              C ((B : ℝ) * (R * α)) * WQR ^ l := by rw [← hprod_eq_R, hW_assoc_R, hBR]
        _ = C (B : ℝ) * ((∏ i ∈ Finset.Icc 1 l, (Q₁R + C (i : ℝ) * WQR)) - C (R * α) * WQR ^ l) := by
              simp only [map_mul]; ring
    have hZ_sub_ne : ∀ α : ℝ, Z₁ - C α * Z₂ ≠ 0 := by
      intro α h0
      have h1 : Z₁ = C α * Z₂ := sub_eq_zero.mp h0
      rw [h1] at hcop_Z
      have hZ2_u : IsUnit Z₂ := by
        rcases hcop_Z with ⟨a, b, hab⟩
        exact isUnit_of_dvd_one ⟨a * C α + b, by linear_combination hab.symm⟩
      have hZ2_d0 : Z₂.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hZ2_u
      have hZ1_d0 : Z₁.natDegree = 0 := by
        rw [h1]
        have hle := Polynomial.natDegree_mul_le (p := C α) (q := Z₂)
        rw [Polynomial.natDegree_C, hZ2_d0, add_zero] at hle; omega
      rw [hZ1_d0, hZ2_d0, max_self] at hZ_max_deg
      have : 1 ≤ k * DP := Nat.mul_pos (by omega) hDP_pos
      omega
    have hrad_C_mul : ∀ {c : ℝ}, c ≠ 0 → ∀ {P : Polynomial ℝ}, P ≠ 0 →
        Path10.polyRadDeg (C c * P) = Path10.polyRadDeg P := by
      intro c hc P hP
      have hle1 : Path10.polyRadDeg (C c * P) ≤ Path10.polyRadDeg P := by
        have h1 := polyRadDeg_mul_le (Polynomial.C_ne_zero.mpr hc) hP
        have hc0 : Path10.polyRadDeg (C c) = 0 := by
          have := Path10.polyRadDeg_le_natDegree (C c)
          rw [Polynomial.natDegree_C] at this; omega
        omega
      have hle2 : Path10.polyRadDeg P ≤ Path10.polyRadDeg (C c * P) := by
        have hP_eq : P = C c⁻¹ * (C c * P) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
        have h1 := polyRadDeg_mul_le (Polynomial.C_ne_zero.mpr (inv_ne_zero hc))
          (mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hP)
        have hc0 : Path10.polyRadDeg (C c⁻¹) = 0 := by
          have := Path10.polyRadDeg_le_natDegree (C c⁻¹)
          rw [Polynomial.natDegree_C] at this; omega
        rw [← hP_eq] at h1
        omega
      exact le_antisymm hle1 hle2
    have hrad_Z_eq_Q : ∀ α : ℝ,
        Path10.polyRadDeg (Z₁ - C α * Z₂) =
          Path10.polyRadDeg ((∏ i ∈ Finset.Icc 1 l, (Q₁R + C (i : ℝ) * WQR)) - C (R * α) * WQR ^ l) := by
      intro α
      have hAγ_ne : (A : ℝ) * φ γ ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hγR_ne
      have hB_neR : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hQ_ne : (∏ i ∈ Finset.Icc 1 l, (Q₁R + C (i : ℝ) * WQR)) - C (R * α) * WQR ^ l ≠ 0 := by
        intro h0
        have h1 := hshift_Z α
        rw [h0, mul_zero] at h1
        exact mul_ne_zero (Polynomial.C_ne_zero.mpr hAγ_ne) (hZ_sub_ne α) h1
      calc
        Path10.polyRadDeg (Z₁ - C α * Z₂)
            = Path10.polyRadDeg (C ((A : ℝ) * φ γ) * (Z₁ - C α * Z₂)) :=
              (hrad_C_mul hAγ_ne (hZ_sub_ne α)).symm
        _ = Path10.polyRadDeg (C (B : ℝ) * ((∏ i ∈ Finset.Icc 1 l, (Q₁R + C (i : ℝ) * WQR)) - C (R * α) * WQR ^ l)) := by
              rw [hshift_Z α]
        _ = Path10.polyRadDeg ((∏ i ∈ Finset.Icc 1 l, (Q₁R + C (i : ℝ) * WQR)) - C (R * α) * WQR ^ l) :=
              hrad_C_mul hB_neR hQ_ne
    have hrad_Z₂_le : l * Path10.polyRadDeg Z₂ ≤ Nat.gcd k l * DP := by
      have hpow_rad : Path10.polyRadDeg Z₂ ≤ Path10.polyRadDeg WPR := by
        have hrad_deg_eq : ∀ P : Polynomial ℝ, P ≠ 0 → (Path10.radPoly P).natDegree = Path10.polyRadDeg P := by
          intro P hP
          have hm := Polynomial.natDegree_mul (Path10.radPoly_ne_zero hP) (Path10.gcd_deriv_ne_zero hP)
          rw [Path10.radPoly_mul_gcd' hP] at hm
          unfold Path10.polyRadDeg; omega
        have h1 : ∀ m : ℕ, 1 ≤ m → Path10.polyRadDeg (WPR ^ m) ≤ Path10.polyRadDeg WPR := by
          intro m hm
          have hdvd : Path10.radPoly (WPR ^ m) ∣ Path10.radPoly WPR := by
            have h := Path10.pow_dvd_of_squarefree_of_irreducible_pow_dvd
              (Path10.radPoly (WPR ^ m)).natDegree (Path10.radPoly (WPR ^ m)) (Path10.radPoly WPR) 1 le_rfl
              (Path10.radPoly_ne_zero (pow_ne_zero m hWPR_ne)) (Path10.radPoly_ne_zero hWPR_ne)
              (Path10.squarefree_radPoly (pow_ne_zero m hWPR_ne)) fun q hq hqR => by
                rw [pow_one]
                have hqm := (Path10.irreducible_dvd_radPoly_iff (pow_ne_zero m hWPR_ne) hq).1.mp hqR
                exact (Path10.irreducible_dvd_radPoly_iff hWPR_ne hq).1.mpr (hq.prime.dvd_of_dvd_pow hqm)
            simpa using h
          rw [← hrad_deg_eq (WPR ^ m) (pow_ne_zero m hWPR_ne), ← hrad_deg_eq WPR hWPR_ne]
          exact Polynomial.natDegree_le_of_dvd hdvd (Path10.radPoly_ne_zero hWPR_ne)
        exact h1 k (by omega)
      have hgcd_rad := polyRadDeg_le_gcd_mul_deg_of_pow_assoc (by omega : 1 ≤ k) (by omega : 1 ≤ l)
        hγR_ne hWPR_ne hWQR_ne hW_assoc_R
      have hWPR_le_DP : WPR.natDegree ≤ DP := by rw [← hDP_R]; exact le_max_right _ _
      calc
        l * Path10.polyRadDeg Z₂ ≤ l * Path10.polyRadDeg WPR := Nat.mul_le_mul_left l hpow_rad
        _ ≤ Nat.gcd k l * WPR.natDegree := hgcd_rad
        _ ≤ Nat.gcd k l * DP := Nat.mul_le_mul_left _ hWPR_le_DP
    classical
    set Ul := Finset.univ.filter (fun j : Fin (l - 1) =>
      ∀ i : Fin (k - 1), (risingBlockPoly ℝ l).eval (cl j) ≠ R * (risingBlockPoly ℝ k).eval (ck i))
    set Uk := Finset.univ.filter (fun i : Fin (k - 1) =>
      ∀ j : Fin (l - 1), R * (risingBlockPoly ℝ k).eval (ck i) ≠ (risingBlockPoly ℝ l).eval (cl j))
    set Sk : Finset ℝ := Finset.univ.image (fun i : Fin (k - 1) => (risingBlockPoly ℝ k).eval (ck i))
    set Sl' : Finset ℝ := Finset.univ.image (fun j : Fin (l - 1) => R⁻¹ * (risingBlockPoly ℝ l).eval (cl j))
    set S : Finset ℝ := Sk ∪ Sl'
    have hSk_ne : Sk.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, by omega⟩)⟩
    have hSl'_ne : Sl'.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, by omega⟩)⟩
    have hS_ge2 : 2 ≤ S.card := by
      rcases hdich with ⟨hUl1, _⟩ | ⟨hUk1, _⟩
      · obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < Ul.card)
        have hj₀_not : R⁻¹ * (risingBlockPoly ℝ l).eval (cl j₀) ∉ Sk := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨i₀, _, hi₀⟩
          have hne := (Finset.mem_filter.mp hj₀).2 i₀
          apply hne
          have h1 := congrArg (fun t => R * t) hi₀
          rw [← mul_assoc, mul_inv_cancel₀ hR_pos.ne', one_mul] at h1
          exact h1.symm
        obtain ⟨α₀, hα₀⟩ := hSk_ne
        have hsub : ({α₀, R⁻¹ * (risingBlockPoly ℝ l).eval (cl j₀)} : Finset ℝ) ⊆ S := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_union_left _ hα₀
          · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j₀))
        have hne : α₀ ≠ R⁻¹ * (risingBlockPoly ℝ l).eval (cl j₀) := fun h => hj₀_not (h ▸ hα₀)
        have hc := Finset.card_le_card hsub
        rwa [Finset.card_pair hne] at hc
      · obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < Uk.card)
        have hi₀_not : (risingBlockPoly ℝ k).eval (ck i₀) ∉ Sl' := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨j₀, _, hj₀⟩
          have hne := (Finset.mem_filter.mp hi₀).2 j₀
          apply hne
          have h1 := congrArg (fun t => R * t) hj₀
          rw [← mul_assoc, mul_inv_cancel₀ hR_pos.ne', one_mul] at h1
          exact h1.symm
        obtain ⟨β₀, hβ₀⟩ := hSl'_ne
        have hsub : ({β₀, (risingBlockPoly ℝ k).eval (ck i₀)} : Finset ℝ) ⊆ S := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_union_right _ hβ₀
          · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i₀))
        have hne : β₀ ≠ (risingBlockPoly ℝ k).eval (ck i₀) := fun h => hi₀_not (h ▸ hβ₀)
        have hc := Finset.card_le_card hsub
        rwa [Finset.card_pair hne] at hc
    set d := S.card
    let αS : Fin d → ℝ := fun idx => (S.equivFin.symm idx).val
    have hαS_inj : Function.Injective αS := fun i₁ i₂ h =>
      S.equivFin.symm.injective (Subtype.ext h)
    have hATG := Path10.poly_ATG_theoremB hS_ge2 αS hαS_inj hZ₁_ne hZ₂_ne hcop_Z
      (by rw [hZ_max_deg]; exact Nat.mul_pos (by omega) hDP_pos) (fun idx => hZ_sub_ne (αS idx))
    rw [hZ_max_deg] at hATG
    have hprod_S_eq : ∏ idx : Fin d, (Z₁ - C (αS idx) * Z₂) = ∏ α ∈ S, (Z₁ - C α * Z₂) := by
      rw [← Finset.prod_coe_sort S (fun α => Z₁ - C α * Z₂)]
      exact Fintype.prod_equiv S.equivFin.symm _ _ fun idx => rfl
    rw [hprod_S_eq] at hATG
    have hrad_split : Path10.polyRadDeg (Z₂ * ∏ α ∈ S, (Z₁ - C α * Z₂)) ≤
        Path10.polyRadDeg Z₂ + ∑ α ∈ S, Path10.polyRadDeg (Z₁ - C α * Z₂) := by
      have hprod_ne : (∏ α ∈ S, (Z₁ - C α * Z₂)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun α _ => hZ_sub_ne α
      have h1 := polyRadDeg_mul_le hZ₂_ne hprod_ne
      have h2 := polyRadDeg_prod_le S (fun α => Z₁ - C α * Z₂) (fun α _ => hZ_sub_ne α)
      omega
    have hbase : (d - 1) * (k * DP) + 1 ≤
        Path10.polyRadDeg Z₂ + ∑ α ∈ S, Path10.polyRadDeg (Z₁ - C α * Z₂) := le_trans hATG hrad_split
    rcases hdich with ⟨hUl1, hUl_ineq⟩ | ⟨hUk1, hUk_ineq⟩
    · -- Branch 1: split `S = Sk ⊔ (Sl' \ Sk)`!
      have hS_split : S = Sk ∪ (Sl' \ Sk) := by
        ext x; by_cases hx : x ∈ Sk <;> simp [S, hx]
      have hS_card_eq : d = Sk.card + (Sl' \ Sk).card := by
        dsimp only [d]; rw [hS_split, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
      have hsum_split : ∑ α ∈ S, Path10.polyRadDeg (Z₁ - C α * Z₂) =
          (∑ α ∈ Sk, Path10.polyRadDeg (Z₁ - C α * Z₂)) +
            (∑ α ∈ Sl' \ Sk, Path10.polyRadDeg (Z₁ - C α * Z₂)) := by
        rw [hS_split, Finset.sum_union Finset.disjoint_sdiff]
      have hSk_bound : ∑ α ∈ Sk, Path10.polyRadDeg (Z₁ - C α * Z₂) ≤
          (k * Sk.card - (k - 1)) * DP := by
        have hfib_sum : ∑ α ∈ Sk, (Finset.univ.filter (fun i : Fin (k - 1) =>
            (risingBlockPoly ℝ k).eval (ck i) = α)).card = k - 1 := by
          have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin (k - 1))),
              (risingBlockPoly ℝ k).eval (ck i) ∈ Sk := fun i hi => Finset.mem_image_of_mem _ hi
          have hc := Finset.card_eq_sum_card_fiberwise hmaps
          rw [Finset.card_univ, Fintype.card_fin] at hc
          exact hc.symm
        have heach : ∀ α ∈ Sk, Path10.polyRadDeg (Z₁ - C α * Z₂) ≤
            (k - (Finset.univ.filter (fun i : Fin (k - 1) =>
              (risingBlockPoly ℝ k).eval (ck i) = α)).card) * DP := by
          intro α _
          rw [← hDP_R]
          exact risingBlockPoly_crit_radical_drop (by omega) hck_inj hck_deriv α _
            (fun i hi => (Finset.mem_filter.mp hi).2) (hZ_sub_ne α)
        have hstep1 : ∑ α ∈ Sk, Path10.polyRadDeg (Z₁ - C α * Z₂) ≤
            (∑ α ∈ Sk, (k - (Finset.univ.filter (fun i : Fin (k - 1) =>
              (risingBlockPoly ℝ k).eval (ck i) = α)).card)) * DP := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum heach
        have hcard_le_k : ∀ α ∈ Sk, (Finset.univ.filter (fun i : Fin (k - 1) =>
            (risingBlockPoly ℝ k).eval (ck i) = α)).card ≤ k := by
          intro α _
          have := Finset.card_le_univ (Finset.univ.filter (fun i : Fin (k - 1) =>
            (risingBlockPoly ℝ k).eval (ck i) = α))
          simp only [Fintype.card_fin] at this; omega
        have hsum_sub : (∑ α ∈ Sk, (k - (Finset.univ.filter (fun i : Fin (k - 1) =>
            (risingBlockPoly ℝ k).eval (ck i) = α)).card)) + (k - 1) = k * Sk.card := by
          have hadd : (∑ α ∈ Sk, (k - (Finset.univ.filter (fun i : Fin (k - 1) =>
              (risingBlockPoly ℝ k).eval (ck i) = α)).card)) +
              (∑ α ∈ Sk, (Finset.univ.filter (fun i : Fin (k - 1) =>
                (risingBlockPoly ℝ k).eval (ck i) = α)).card) = k * Sk.card := by
            rw [← Finset.sum_add_distrib]
            calc
              ∑ α ∈ Sk, (k - (Finset.univ.filter (fun i : Fin (k - 1) =>
                  (risingBlockPoly ℝ k).eval (ck i) = α)).card +
                  (Finset.univ.filter (fun i : Fin (k - 1) =>
                    (risingBlockPoly ℝ k).eval (ck i) = α)).card)
                  = ∑ _α ∈ Sk, k := Finset.sum_congr rfl fun α hα => Nat.sub_add_cancel (hcard_le_k α hα)
              _ = k * Sk.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          rwa [hfib_sum] at hadd
        have hcoef : ∑ α ∈ Sk, (k - (Finset.univ.filter (fun i : Fin (k - 1) =>
            (risingBlockPoly ℝ k).eval (ck i) = α)).card) = k * Sk.card - (k - 1) := by omega
        rwa [hcoef] at hstep1
      have hSl_bound : ∑ α ∈ Sl' \ Sk, Path10.polyRadDeg (Z₁ - C α * Z₂) ≤
          (l * (Sl' \ Sk).card - Ul.card) * DQ := by
        have hmaps : ∀ j ∈ Ul, R⁻¹ * (risingBlockPoly ℝ l).eval (cl j) ∈ Sl' \ Sk := by
          intro j hj
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), ?_⟩
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
          apply (Finset.mem_filter.mp hj).2 i
          have h1 := congrArg (fun t => R * t) hi
          rw [← mul_assoc, mul_inv_cancel₀ hR_pos.ne', one_mul] at h1
          exact h1.symm
        have hfib_sum : ∑ α ∈ Sl' \ Sk, (Ul.filter (fun j =>
            R⁻¹ * (risingBlockPoly ℝ l).eval (cl j) = α)).card = Ul.card :=
          (Finset.card_eq_sum_card_fiberwise hmaps).symm
        have heach : ∀ α ∈ Sl' \ Sk, Path10.polyRadDeg (Z₁ - C α * Z₂) ≤
            (l - (Ul.filter (fun j => R⁻¹ * (risingBlockPoly ℝ l).eval (cl j) = α)).card) * DQ := by
          intro α _
          rw [hrad_Z_eq_Q α, ← hDQ_R]
          have hQ_ne : (∏ i ∈ Finset.Icc 1 l, (Q₁R + C (i : ℝ) * WQR)) - C (R * α) * WQR ^ l ≠ 0 := by
            intro h0
            have h1 := hshift_Z α
            rw [h0, mul_zero] at h1
            exact mul_ne_zero (Polynomial.C_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hγR_ne))
              (hZ_sub_ne α) h1
          refine risingBlockPoly_crit_radical_drop (by omega) hcl_inj hcl_deriv (R * α) _ ?_ hQ_ne
          intro j hj
          have h1 : R⁻¹ * (risingBlockPoly ℝ l).eval (cl j) = α := (Finset.mem_filter.mp hj).2
          have h2 := congrArg (fun t => R * t) h1
          rwa [← mul_assoc, mul_inv_cancel₀ hR_pos.ne', one_mul] at h2
        have hstep1 : ∑ α ∈ Sl' \ Sk, Path10.polyRadDeg (Z₁ - C α * Z₂) ≤
            (∑ α ∈ Sl' \ Sk, (l - (Ul.filter (fun j =>
              R⁻¹ * (risingBlockPoly ℝ l).eval (cl j) = α)).card)) * DQ := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum heach
        have hcard_le_l : ∀ α ∈ Sl' \ Sk,
            (Ul.filter (fun j => R⁻¹ * (risingBlockPoly ℝ l).eval (cl j) = α)).card ≤ l := by
          intro α _
          have := Finset.card_le_univ (Ul.filter (fun j => R⁻¹ * (risingBlockPoly ℝ l).eval (cl j) = α))
          simp only [Fintype.card_fin] at this; omega
        have hsum_sub : (∑ α ∈ Sl' \ Sk, (l - (Ul.filter (fun j =>
            R⁻¹ * (risingBlockPoly ℝ l).eval (cl j) = α)).card)) + Ul.card = l * (Sl' \ Sk).card := by
          rw [← hfib_sum, ← Finset.sum_add_distrib]
          calc
            ∑ α ∈ Sl' \ Sk, (l - (Ul.filter (fun j => R⁻¹ * (risingBlockPoly ℝ l).eval (cl j) = α)).card +
                (Ul.filter (fun j => R⁻¹ * (risingBlockPoly ℝ l).eval (cl j) = α)).card)
                = ∑ _α ∈ Sl' \ Sk, l := Finset.sum_congr rfl fun α hα => Nat.sub_add_cancel (hcard_le_l α hα)
            _ = l * (Sl' \ Sk).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        have hcoef : ∑ α ∈ Sl' \ Sk, (l - (Ul.filter (fun j =>
            R⁻¹ * (risingBlockPoly ℝ l).eval (cl j) = α)).card) = l * (Sl' \ Sk).card - Ul.card := by omega
        rwa [hcoef] at hstep1
      have hSk_ge1 : 1 ≤ Sk.card := Finset.card_pos.mpr hSk_ne
      have hSdiff_ge1 : 1 ≤ (Sl' \ Sk).card := by
        obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < Ul.card)
        refine Finset.card_pos.mpr ⟨R⁻¹ * (risingBlockPoly ℝ l).eval (cl j₀), ?_⟩
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j₀), ?_⟩
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨i₀, _, hi₀⟩
        apply (Finset.mem_filter.mp hj₀).2 i₀
        have h1 := congrArg (fun t => R * t) hi₀
        rw [← mul_assoc, mul_inv_cancel₀ hR_pos.ne', one_mul] at h1; exact h1.symm
      have hUl_le_l : Ul.card ≤ l := by
        have := Finset.card_le_univ Ul; simp only [Fintype.card_fin] at this; omega
      have hsub1_ok : k - 1 ≤ k * Sk.card := by
        have : k ≤ k * Sk.card := Nat.le_mul_of_pos_right k (by omega); omega
      have hsub2_ok : Ul.card ≤ l * (Sl' \ Sk).card := by
        have : l ≤ l * (Sl' \ Sk).card := Nat.le_mul_of_pos_right l (by omega); omega
      have hmul_base : l * ((d - 1) * (k * DP) + 1) ≤
          Nat.gcd k l * DP + l * ((k * Sk.card - (k - 1)) * DP) +
            (l * (Sl' \ Sk).card - Ul.card) * (k * DP) := by
        have h1 : l * ((d - 1) * (k * DP) + 1) ≤
            l * Path10.polyRadDeg Z₂ + l * (∑ α ∈ Sk, Path10.polyRadDeg (Z₁ - C α * Z₂)) +
              l * (∑ α ∈ Sl' \ Sk, Path10.polyRadDeg (Z₁ - C α * Z₂)) := by
          have := Nat.mul_le_mul_left l hbase
          rw [hsum_split] at this
          linarith
        have h2 : l * (∑ α ∈ Sl' \ Sk, Path10.polyRadDeg (Z₁ - C α * Z₂)) ≤
            (l * (Sl' \ Sk).card - Ul.card) * (k * DP) := by
          calc
            l * (∑ α ∈ Sl' \ Sk, Path10.polyRadDeg (Z₁ - C α * Z₂))
                ≤ l * ((l * (Sl' \ Sk).card - Ul.card) * DQ) := Nat.mul_le_mul_left l hSl_bound
            _ = (l * (Sl' \ Sk).card - Ul.card) * (l * DQ) := by ring
            _ = (l * (Sl' \ Sk).card - Ul.card) * (k * DP) := by rw [← hDP_DQ]
        exact le_trans h1 (Nat.add_le_add (Nat.add_le_add hrad_Z₂_le (Nat.mul_le_mul_left l hSk_bound)) h2)
      have hZ_ineq : ((l : ℤ) * (((d : ℤ) - 1) * ((k : ℤ) * (DP : ℤ)) + 1)) ≤
          (Nat.gcd k l : ℤ) * (DP : ℤ) +
            (l : ℤ) * (((k : ℤ) * (Sk.card : ℤ) - ((k : ℤ) - 1)) * (DP : ℤ)) +
            ((l : ℤ) * ((Sl' \ Sk).card : ℤ) - (Ul.card : ℤ)) * ((k : ℤ) * (DP : ℤ)) := by
        have hc : ((l * ((d - 1) * (k * DP) + 1) : ℕ) : ℤ) ≤
            ((Nat.gcd k l * DP + l * ((k * Sk.card - (k - 1)) * DP) +
              (l * (Sl' \ Sk).card - Ul.card) * (k * DP) : ℕ) : ℤ) := by exact_mod_cast hmul_base
        have hd1 : 1 ≤ d := by omega
        push_cast [Nat.cast_sub hd1, Nat.cast_sub hsub1_ok, Nat.cast_sub (by omega : 1 ≤ k),
          Nat.cast_sub hsub2_ok] at hc
        exact hc
      have hcardZ : (d : ℤ) = (Sk.card : ℤ) + ((Sl' \ Sk).card : ℤ) := by exact_mod_cast hS_card_eq
      have hUlZ : (l : ℤ) + (Nat.gcd k l : ℤ) ≤ (k : ℤ) * (Ul.card : ℤ) := by exact_mod_cast hUl_ineq
      have hDPZ : (1 : ℤ) ≤ (DP : ℤ) := by exact_mod_cast hDP_pos
      have hlZ : (1 : ℤ) ≤ (l : ℤ) := by exact_mod_cast (by omega : 1 ≤ l)
      have hdiff : ((k : ℤ) * (Ul.card : ℤ) - (l : ℤ) - (Nat.gcd k l : ℤ)) * (DP : ℤ) + (l : ℤ) ≤ 0 := by
        rw [hcardZ] at hZ_ineq; linarith
      have hnn : (0 : ℤ) ≤ ((k : ℤ) * (Ul.card : ℤ) - (l : ℤ) - (Nat.gcd k l : ℤ)) * (DP : ℤ) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    · -- Branch 2: split `S = Sl' ⊔ (Sk \ Sl')`!
      have hS_split : S = Sl' ∪ (Sk \ Sl') := by
        ext x; by_cases hx : x ∈ Sl' <;> simp [S, hx]
      have hS_card_eq : d = Sl'.card + (Sk \ Sl').card := by
        dsimp only [d]; rw [hS_split, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
      have hsum_split : ∑ α ∈ S, Path10.polyRadDeg (Z₁ - C α * Z₂) =
          (∑ α ∈ Sl', Path10.polyRadDeg (Z₁ - C α * Z₂)) +
            (∑ α ∈ Sk \ Sl', Path10.polyRadDeg (Z₁ - C α * Z₂)) := by
        rw [hS_split, Finset.sum_union Finset.disjoint_sdiff]
      have hSl'_bound : ∑ α ∈ Sl', Path10.polyRadDeg (Z₁ - C α * Z₂) ≤
          (l * Sl'.card - (l - 1)) * DQ := by
        have hfib_sum : ∑ α ∈ Sl', (Finset.univ.filter (fun j : Fin (l - 1) =>
            R⁻¹ * (risingBlockPoly ℝ l).eval (cl j) = α)).card = l - 1 := by
          have hmaps : ∀ j ∈ (Finset.univ : Finset (Fin (l - 1))),
              R⁻¹ * (risingBlockPoly ℝ l).eval (cl j) ∈ Sl' := fun j hj => Finset.mem_image_of_mem _ hj
          have hc := Finset.card_eq_sum_card_fiberwise hmaps
          rw [Finset.card_univ, Fintype.card_fin] at hc
          exact hc.symm
        have heach : ∀ α ∈ Sl', Path10.polyRadDeg (Z₁ - C α * Z₂) ≤
            (l - (Finset.univ.filter (fun j : Fin (l - 1) =>
              R⁻¹ * (risingBlockPoly ℝ l).eval (cl j) = α)).card) * DQ := by
          intro α _
          rw [hrad_Z_eq_Q α, ← hDQ_R]
          have hQ_ne : (∏ i ∈ Finset.Icc 1 l, (Q₁R + C (i : ℝ) * WQR)) - C (R * α) * WQR ^ l ≠ 0 := by
            intro h0
            have h1 := hshift_Z α; rw [h0, mul_zero] at h1
            exact mul_ne_zero (Polynomial.C_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hγR_ne))
              (hZ_sub_ne α) h1
          refine risingBlockPoly_crit_radical_drop (by omega) hcl_inj hcl_deriv (R * α) _ ?_ hQ_ne
          intro j hj
          have h1 : R⁻¹ * (risingBlockPoly ℝ l).eval (cl j) = α := (Finset.mem_filter.mp hj).2
          have h2 := congrArg (fun t => R * t) h1
          rwa [← mul_assoc, mul_inv_cancel₀ hR_pos.ne', one_mul] at h2
        have hstep1 : ∑ α ∈ Sl', Path10.polyRadDeg (Z₁ - C α * Z₂) ≤
            (∑ α ∈ Sl', (l - (Finset.univ.filter (fun j : Fin (l - 1) =>
              R⁻¹ * (risingBlockPoly ℝ l).eval (cl j) = α)).card)) * DQ := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum heach
        have hcard_le_l : ∀ α ∈ Sl', (Finset.univ.filter (fun j : Fin (l - 1) =>
            R⁻¹ * (risingBlockPoly ℝ l).eval (cl j) = α)).card ≤ l := by
          intro α _
          have := Finset.card_le_univ (Finset.univ.filter (fun j : Fin (l - 1) =>
            R⁻¹ * (risingBlockPoly ℝ l).eval (cl j) = α))
          simp only [Fintype.card_fin] at this; omega
        have hsum_sub : (∑ α ∈ Sl', (l - (Finset.univ.filter (fun j : Fin (l - 1) =>
            R⁻¹ * (risingBlockPoly ℝ l).eval (cl j) = α)).card)) + (l - 1) = l * Sl'.card := by
          have hadd : (∑ α ∈ Sl', (l - (Finset.univ.filter (fun j : Fin (l - 1) =>
              R⁻¹ * (risingBlockPoly ℝ l).eval (cl j) = α)).card)) +
              (∑ α ∈ Sl', (Finset.univ.filter (fun j : Fin (l - 1) =>
                R⁻¹ * (risingBlockPoly ℝ l).eval (cl j) = α)).card) = l * Sl'.card := by
            rw [← Finset.sum_add_distrib]
            calc
              ∑ α ∈ Sl', (l - (Finset.univ.filter (fun j : Fin (l - 1) =>
                  R⁻¹ * (risingBlockPoly ℝ l).eval (cl j) = α)).card +
                  (Finset.univ.filter (fun j : Fin (l - 1) =>
                    R⁻¹ * (risingBlockPoly ℝ l).eval (cl j) = α)).card)
                  = ∑ _α ∈ Sl', l := Finset.sum_congr rfl fun α hα => Nat.sub_add_cancel (hcard_le_l α hα)
              _ = l * Sl'.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          rwa [hfib_sum] at hadd
        have hcoef : ∑ α ∈ Sl', (l - (Finset.univ.filter (fun j : Fin (l - 1) =>
            R⁻¹ * (risingBlockPoly ℝ l).eval (cl j) = α)).card) = l * Sl'.card - (l - 1) := by omega
        rwa [hcoef] at hstep1
      have hSk_diff_bound : ∑ α ∈ Sk \ Sl', Path10.polyRadDeg (Z₁ - C α * Z₂) ≤
          (k * (Sk \ Sl').card - Uk.card) * DP := by
        have hmaps : ∀ i ∈ Uk, (risingBlockPoly ℝ k).eval (ck i) ∈ Sk \ Sl' := by
          intro i hi
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
          apply (Finset.mem_filter.mp hi).2 j
          have h1 := congrArg (fun t => R * t) hj
          rw [← mul_assoc, mul_inv_cancel₀ hR_pos.ne', one_mul] at h1
          exact h1.symm
        have hfib_sum : ∑ α ∈ Sk \ Sl', (Uk.filter (fun i =>
            (risingBlockPoly ℝ k).eval (ck i) = α)).card = Uk.card :=
          (Finset.card_eq_sum_card_fiberwise hmaps).symm
        have heach : ∀ α ∈ Sk \ Sl', Path10.polyRadDeg (Z₁ - C α * Z₂) ≤
            (k - (Uk.filter (fun i => (risingBlockPoly ℝ k).eval (ck i) = α)).card) * DP := by
          intro α _
          rw [← hDP_R]
          exact risingBlockPoly_crit_radical_drop (by omega) hck_inj hck_deriv α _
            (fun i hi => (Finset.mem_filter.mp hi).2) (hZ_sub_ne α)
        have hstep1 : ∑ α ∈ Sk \ Sl', Path10.polyRadDeg (Z₁ - C α * Z₂) ≤
            (∑ α ∈ Sk \ Sl', (k - (Uk.filter (fun i =>
              (risingBlockPoly ℝ k).eval (ck i) = α)).card)) * DP := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum heach
        have hcard_le_k : ∀ α ∈ Sk \ Sl',
            (Uk.filter (fun i => (risingBlockPoly ℝ k).eval (ck i) = α)).card ≤ k := by
          intro α _
          have := Finset.card_le_univ (Uk.filter (fun i => (risingBlockPoly ℝ k).eval (ck i) = α))
          simp only [Fintype.card_fin] at this; omega
        have hsum_sub : (∑ α ∈ Sk \ Sl', (k - (Uk.filter (fun i =>
            (risingBlockPoly ℝ k).eval (ck i) = α)).card)) + Uk.card = k * (Sk \ Sl').card := by
          rw [← hfib_sum, ← Finset.sum_add_distrib]
          calc
            ∑ α ∈ Sk \ Sl', (k - (Uk.filter (fun i => (risingBlockPoly ℝ k).eval (ck i) = α)).card +
                (Uk.filter (fun i => (risingBlockPoly ℝ k).eval (ck i) = α)).card)
                = ∑ _α ∈ Sk \ Sl', k := Finset.sum_congr rfl fun α hα => Nat.sub_add_cancel (hcard_le_k α hα)
            _ = k * (Sk \ Sl').card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        have hcoef : ∑ α ∈ Sk \ Sl', (k - (Uk.filter (fun i =>
            (risingBlockPoly ℝ k).eval (ck i) = α)).card) = k * (Sk \ Sl').card - Uk.card := by omega
        rwa [hcoef] at hstep1
      have hSl'_ge1 : 1 ≤ Sl'.card := Finset.card_pos.mpr hSl'_ne
      have hSdiff_ge1 : 1 ≤ (Sk \ Sl').card := by
        obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < Uk.card)
        refine Finset.card_pos.mpr ⟨(risingBlockPoly ℝ k).eval (ck i₀), ?_⟩
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i₀), ?_⟩
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨j₀, _, hj₀⟩
        apply (Finset.mem_filter.mp hi₀).2 j₀
        have h1 := congrArg (fun t => R * t) hj₀
        rw [← mul_assoc, mul_inv_cancel₀ hR_pos.ne', one_mul] at h1; exact h1.symm
      have hUk_le_k : Uk.card ≤ k := by
        have := Finset.card_le_univ Uk; simp only [Fintype.card_fin] at this; omega
      have hsub1_ok : l - 1 ≤ l * Sl'.card := by
        have : l ≤ l * Sl'.card := Nat.le_mul_of_pos_right l (by omega); omega
      have hsub2_ok : Uk.card ≤ k * (Sk \ Sl').card := by
        have : k ≤ k * (Sk \ Sl').card := Nat.le_mul_of_pos_right k (by omega); omega
      have hmul_base : l * ((d - 1) * (k * DP) + 1) ≤
          Nat.gcd k l * DP + (l * Sl'.card - (l - 1)) * (k * DP) +
            l * ((k * (Sk \ Sl').card - Uk.card) * DP) := by
        have h1 : l * ((d - 1) * (k * DP) + 1) ≤
            l * Path10.polyRadDeg Z₂ + l * (∑ α ∈ Sl', Path10.polyRadDeg (Z₁ - C α * Z₂)) +
              l * (∑ α ∈ Sk \ Sl', Path10.polyRadDeg (Z₁ - C α * Z₂)) := by
          have := Nat.mul_le_mul_left l hbase
          rw [hsum_split] at this
          linarith
        have h2 : l * (∑ α ∈ Sl', Path10.polyRadDeg (Z₁ - C α * Z₂)) ≤
            (l * Sl'.card - (l - 1)) * (k * DP) := by
          calc
            l * (∑ α ∈ Sl', Path10.polyRadDeg (Z₁ - C α * Z₂))
                ≤ l * ((l * Sl'.card - (l - 1)) * DQ) := Nat.mul_le_mul_left l hSl'_bound
            _ = (l * Sl'.card - (l - 1)) * (l * DQ) := by ring
            _ = (l * Sl'.card - (l - 1)) * (k * DP) := by rw [← hDP_DQ]
        exact le_trans h1 (Nat.add_le_add (Nat.add_le_add hrad_Z₂_le h2) (Nat.mul_le_mul_left l hSk_diff_bound))
      have hZ_ineq : ((l : ℤ) * (((d : ℤ) - 1) * ((k : ℤ) * (DP : ℤ)) + 1)) ≤
          (Nat.gcd k l : ℤ) * (DP : ℤ) +
            ((l : ℤ) * (Sl'.card : ℤ) - ((l : ℤ) - 1)) * ((k : ℤ) * (DP : ℤ)) +
            (l : ℤ) * (((k : ℤ) * ((Sk \ Sl').card : ℤ) - (Uk.card : ℤ)) * (DP : ℤ)) := by
        have hc : ((l * ((d - 1) * (k * DP) + 1) : ℕ) : ℤ) ≤
            ((Nat.gcd k l * DP + (l * Sl'.card - (l - 1)) * (k * DP) +
              l * ((k * (Sk \ Sl').card - Uk.card) * DP) : ℕ) : ℤ) := by exact_mod_cast hmul_base
        have hd1 : 1 ≤ d := by omega
        push_cast [Nat.cast_sub hd1, Nat.cast_sub hsub1_ok, Nat.cast_sub (by omega : 1 ≤ l),
          Nat.cast_sub hsub2_ok] at hc
        exact hc
      have hcardZ : (d : ℤ) = (Sl'.card : ℤ) + ((Sk \ Sl').card : ℤ) := by exact_mod_cast hS_card_eq
      have hUkZ : (k : ℤ) + (Nat.gcd k l : ℤ) ≤ (l : ℤ) * (Uk.card : ℤ) := by exact_mod_cast hUk_ineq
      have hDPZ : (1 : ℤ) ≤ (DP : ℤ) := by exact_mod_cast hDP_pos
      have hlZ : (1 : ℤ) ≤ (l : ℤ) := by exact_mod_cast (by omega : 1 ≤ l)
      have hdiff : ((l : ℤ) * (Uk.card : ℤ) - (k : ℤ) - (Nat.gcd k l : ℤ)) * (DP : ℤ) + (l : ℤ) ≤ 0 := by
        rw [hcardZ] at hZ_ineq; linarith
      have hnn : (0 : ℤ) ≤ ((l : ℤ) * (Uk.card : ℤ) - (k : ℤ) - (Nat.gcd k l : ℤ)) * (DP : ℤ) :=
        mul_nonneg (by linarith) (by linarith)
      linarith

end UnconditionalCrossLengthGeometry

/-! ============================================================================
    PART III-B (100% UNCONDITIONAL — ZERO ATG HYPOTHESES):
    Two-Sided Chebyshev Binomial-LCM Sandwich, Cross-Length 2-Adic Gap &
    Adjacent-Block Impossibility, Bertrand Lower Bound `ℓ < m`, and Universal
    All-Lengths / All-Defects Curve Non-Rationality Over `ℚ(t)`
============================================================================ -/

section UnconditionalDeepExtensions

/-- **Theorem 12.3b (100% Unconditional — Kummer Binomial Divisibility, Two-Sided
Chebyshev LCM Sandwich, and Exact Binomial-Cofactor Identity)**:
1. For ALL `r ≤ N`, `Nat.choose N r ∣ blockLcm 0 N`.
2. For ALL `m : ℕ`, `4 ^ m ≤ (2 * m + 1) * blockLcm 0 (2 * m)` (pairing with
   Theorem 12.3 `blockLcm 0 (2 * m) ≤ 4 ^ (2 * m)` for an exact two-sided Chebyshev sandwich).
3. For ALL `n` and `k ≥ 1`, `blockLcm n k = k * blockCofactor n k * Nat.choose (n + k) k`,
   so any Erdős #677 collision `blockLcm n k = blockLcm m k` forces the exact binomial-cofactor
   identity `blockCofactor n k * Nat.choose (n + k) k = blockCofactor m k * Nat.choose (m + k) k`
   with `blockCofactor · k ∣ blockLcm 0 (k - 1) ≤ 4 ^ (k - 1)`. -/
theorem choose_dvd_blockLcm_zero {N r : ℕ} (hr : r ≤ N) :
    Nat.choose N r ∣ blockLcm 0 N := by
  by_cases hN : N = 0
  · subst hN
    have hr0 : r = 0 := by omega
    subst hr0
    simp [blockLcm]
  have hc_pos : 0 < Nat.choose N r := Nat.choose_pos hr
  refine (Nat.factorization_le_iff_dvd hc_pos.ne' (blockLcm_pos 0 N).ne').mp ?_
  intro p
  by_cases hp : p.Prime
  · rw [factorization_blockLcm_zero hp (by omega)]
    exact factorization_choose_le_log hp hr
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _

theorem blockLcm_zero_lower_bound (m : ℕ) :
    4 ^ m ≤ (2 * m + 1) * blockLcm 0 (2 * m) := by
  have h1 : 4 ^ m ≤ (2 * m + 1) * Nat.centralBinom m :=
    Nat.four_pow_le_two_mul_add_one_mul_centralBinom m
  have hdvd : Nat.centralBinom m ∣ blockLcm 0 (2 * m) := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact choose_dvd_blockLcm_zero (by omega)
  have hle : Nat.centralBinom m ≤ blockLcm 0 (2 * m) :=
    Nat.le_of_dvd (blockLcm_pos 0 (2 * m)) hdvd
  exact le_trans h1 (Nat.mul_le_mul_left (2 * m + 1) hle)

theorem erdos677_binomial_cofactor_identity {n k : ℕ} (hk : 1 ≤ k) :
    blockLcm n k = k * blockCofactor n k * Nat.choose (n + k) k := by
  have hprod_fact : blockProd n k * n.factorial = (n + k).factorial := by
    induction k with
    | zero => omega
    | succ t ih =>
      by_cases ht : t = 0
      · subst ht
        simp [blockProd, Nat.factorial_succ, mul_comm]
      · have hsplit : Finset.Icc (n + 1) (n + (t + 1)) =
            insert (n + t + 1) (Finset.Icc (n + 1) (n + t)) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hbp : blockProd n (t + 1) = (n + t + 1) * blockProd n t := by
          unfold blockProd
          rw [hsplit, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
        calc
          blockProd n (t + 1) * n.factorial
              = (n + t + 1) * (blockProd n t * n.factorial) := by rw [hbp, mul_assoc]
          _ = (n + t + 1) * (n + t).factorial := by rw [ih (by omega)]
          _ = (n + (t + 1)).factorial := by rw [show n + (t + 1) = (n + t) + 1 by omega, Nat.factorial_succ]
  have hchoose_prod : Nat.choose (n + k) k * k.factorial = blockProd n k := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n + k)
    rw [Nat.add_sub_cancel] at h1
    apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos n)
    calc
      Nat.choose (n + k) k * k.factorial * n.factorial = (n + k).factorial := h1
      _ = blockProd n k * n.factorial := hprod_fact.symm
  have hkf : k.factorial = k * (k - 1).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, Nat.factorial_succ, Nat.sub_add_cancel hk]
  have hD_pos : 0 < blockDefect n k := blockDefect_pos n k
  apply Nat.eq_of_mul_eq_mul_right hD_pos
  calc
    blockLcm n k * blockDefect n k = blockProd n k := blockLcm_mul_blockDefect n k
    _ = Nat.choose (n + k) k * k.factorial := hchoose_prod.symm
    _ = Nat.choose (n + k) k * (k * (k - 1).factorial) := by rw [hkf]
    _ = Nat.choose (n + k) k * (k * (blockDefect n k * blockCofactor n k)) := by
          rw [blockDefect_mul_blockCofactor n hk]
    _ = k * blockCofactor n k * Nat.choose (n + k) k * blockDefect n k := by ring

theorem erdos677_binomial_cofactor_collision {n m k : ℕ} (hk : 1 ≤ k)
    (hlcm : blockLcm n k = blockLcm m k) :
    blockCofactor n k * Nat.choose (n + k) k = blockCofactor m k * Nat.choose (m + k) k := by
  have h1 := erdos677_binomial_cofactor_identity (n := n) hk
  have h2 := erdos677_binomial_cofactor_identity (n := m) hk
  have h3 : k * (blockCofactor n k * Nat.choose (n + k) k) =
      k * (blockCofactor m k * Nat.choose (m + k) k) := by
    calc
      k * (blockCofactor n k * Nat.choose (n + k) k)
          = k * blockCofactor n k * Nat.choose (n + k) k := by ring
      _ = blockLcm n k := h1.symm
      _ = blockLcm m k := hlcm
      _ = k * blockCofactor m k * Nat.choose (m + k) k := h2
      _ = k * (blockCofactor m k * Nat.choose (m + k) k) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) h3

/-- Helper: `blockLcm 0 k ∣ blockLcm n k` for EVERY `n, k` (every `d ∈ [1, k]` has a multiple in `[n + 1, n + k]`). -/
lemma blockLcm_zero_dvd_blockLcm (n k : ℕ) : blockLcm 0 k ∣ blockLcm n k := by
  unfold blockLcm
  refine Finset.lcm_dvd fun d hd => ?_
  have hd_b := Finset.mem_Icc.mp hd
  have hd_pos : 0 < d := by omega
  -- Take `q = n / d + 1`; then `n < q * d ≤ n + d ≤ n + k`!
  set q := n / d + 1
  have hqd_gt : n < q * d := by
    have := Nat.lt_div_mul_add hd_pos (a := n)
    dsimp only [q]; nlinarith
  have hqd_le : q * d ≤ n + k := by
    have hdiv := Nat.div_mul_le_self n d
    dsimp only [q]; nlinarith
  have hmem : q * d ∈ Finset.Icc (n + 1) (n + k) := Finset.mem_Icc.mpr ⟨by omega, hqd_le⟩
  exact dvd_trans (dvd_mul_left d q) (Finset.dvd_lcm (f := id) hmem)

/-- **Theorem 12.6b (100% Unconditional — Cross-Length 2-Adic Gap Obstruction &
Universal Adjacent-Block Impossibility for ALL Lengths `k, ℓ ≥ 1`)**:
For EVERY `n, m` and EVERY pair of lengths `k ≥ 1, ℓ ≥ 1` (not necessarily equal!):
1. If `n + k ≤ m` and `blockLcm n k = blockLcm m ℓ`, then writing `e = (blockLcm n k).factorization 2`,
   there exists `z` strictly inside `(n + k, m]` divisible by `2 ^ (e + 1)`, AND
   `max k ℓ < 2 ^ (e + 1) ≤ m - n + ℓ - 1`.
2. **Corollary:** Adjacent blocks NEVER share an LCM for ANY lengths `k, ℓ ≥ 1`:
   `blockLcm n k ≠ blockLcm (n + k) ℓ`! -/
theorem erdos677_cross_length_two_adic_gap {n m k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hdisj : n + k ≤ m) (hlcm : blockLcm n k = blockLcm m l) :
    (∃ z : ℕ, n + k < z ∧ z ≤ m ∧ 2 ^ ((blockLcm n k).factorization 2 + 1) ∣ z) ∧
    max k l < 2 ^ ((blockLcm n k).factorization 2 + 1) ∧
    2 ^ ((blockLcm n k).factorization 2 + 1) ≤ m - n + l - 1 := by
  set e := (blockLcm n k).factorization 2
  have h2p : Nat.Prime 2 := Nat.prime_two
  have hex_x : ∃ x ∈ Finset.Icc (n + 1) (n + k), 2 ^ e ∣ x := by
    by_cases he : e = 0
    · exact ⟨n + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by simp [he]⟩
    · exact (prime_pow_dvd_blockLcm_iff h2p (by omega)).mp
        ((h2p.pow_dvd_iff_le_factorization (blockLcm_pos n k).ne').mpr le_rfl)
  have hex_y : ∃ y ∈ Finset.Icc (m + 1) (m + l), 2 ^ e ∣ y := by
    by_cases he : e = 0
    · exact ⟨m + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by simp [he]⟩
    · have hpe_m : 2 ^ e ∣ blockLcm m l := by
        rw [← hlcm]
        exact (h2p.pow_dvd_iff_le_factorization (blockLcm_pos n k).ne').mpr le_rfl
      exact (prime_pow_dvd_blockLcm_iff h2p (by omega)).mp hpe_m
  obtain ⟨x, hx_mem, ⟨r, hr⟩⟩ := hex_x
  obtain ⟨y, hy_mem, ⟨s, hs⟩⟩ := hex_y
  have hx_bd := Finset.mem_Icc.mp hx_mem
  have hy_bd := Finset.mem_Icc.mp hy_mem
  have h2e_pos : 0 < 2 ^ e := pow_pos (by norm_num) e
  have hrs : r < s := by nlinarith
  have hr_odd : ¬ 2 ∣ r := by
    intro ⟨u, hu⟩
    have hdiv : 2 ^ (e + 1) ∣ blockLcm n k :=
      dvd_trans ⟨u, by dsimp only [id]; rw [hr, hu, pow_succ]; ring⟩ (Finset.dvd_lcm (f := id) hx_mem)
    have hle := (h2p.pow_dvd_iff_le_factorization (blockLcm_pos n k).ne').mp hdiv
    omega
  have hs_odd : ¬ 2 ∣ s := by
    intro ⟨u, hu⟩
    have hdiv : 2 ^ (e + 1) ∣ blockLcm n k := by
      rw [hlcm]; exact dvd_trans ⟨u, by dsimp only [id]; rw [hs, hu, pow_succ]; ring⟩ (Finset.dvd_lcm (f := id) hy_mem)
    have hle := (h2p.pow_dvd_iff_le_factorization (blockLcm_pos n k).ne').mp hdiv
    omega
  have hr1_even : 2 ∣ r + 1 := by omega
  have hrs2 : r + 2 ≤ s := by omega
  set z := (r + 1) * 2 ^ e
  have hz_dvd : 2 ^ (e + 1) ∣ z := by
    rcases hr1_even with ⟨u, hu⟩
    exact ⟨u, by dsimp only [z]; rw [hu, pow_succ]; ring⟩
  have hx_lt_z : x < z := by dsimp only [z]; rw [hr]; nlinarith
  have hz_lt_y : z < y := by dsimp only [z]; rw [hs]; nlinarith
  have hz_not_left : ¬ z ≤ n + k := by
    intro hle
    have hz_mem : z ∈ Finset.Icc (n + 1) (n + k) := Finset.mem_Icc.mpr ⟨by omega, hle⟩
    have hdiv : 2 ^ (e + 1) ∣ blockLcm n k := dvd_trans hz_dvd (Finset.dvd_lcm (f := id) hz_mem)
    have hle' := (h2p.pow_dvd_iff_le_factorization (blockLcm_pos n k).ne').mp hdiv
    omega
  have hz_not_right : ¬ m + 1 ≤ z := by
    intro hge
    have hz_mem : z ∈ Finset.Icc (m + 1) (m + l) := Finset.mem_Icc.mpr ⟨hge, by omega⟩
    have hdiv : 2 ^ (e + 1) ∣ blockLcm n k := by
      rw [hlcm]; exact dvd_trans hz_dvd (Finset.dvd_lcm (f := id) hz_mem)
    have hle' := (h2p.pow_dvd_iff_le_factorization (blockLcm_pos n k).ne').mp hdiv
    omega
  have hk_lt : k < 2 ^ (e + 1) := by
    have hdvd := blockLcm_zero_dvd_blockLcm n k
    have hfac := (Nat.factorization_le_iff_dvd (blockLcm_pos 0 k).ne' (blockLcm_pos n k).ne').mpr hdvd 2
    rw [factorization_blockLcm_zero h2p hk] at hfac
    have hlog := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) k
    exact lt_of_lt_of_le hlog (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hl_lt : l < 2 ^ (e + 1) := by
    have hdvd : blockLcm 0 l ∣ blockLcm n k := by rw [hlcm]; exact blockLcm_zero_dvd_blockLcm m l
    have hfac := (Nat.factorization_le_iff_dvd (blockLcm_pos 0 l).ne' (blockLcm_pos n k).ne').mpr hdvd 2
    rw [factorization_blockLcm_zero h2p hl] at hfac
    have hlog := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) l
    exact lt_of_lt_of_le hlog (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hyx_ge : 2 ^ (e + 1) ≤ y - x := by
    have hsub : y - x = (s - r) * 2 ^ e := by
      rw [hs, hr, Nat.mul_sub_right_distrib]; ring_nf
    rw [hsub, pow_succ]
    have : 2 ≤ s - r := by omega
    nlinarith
  exact ⟨⟨z, by omega, by omega, hz_dvd⟩, max_lt hk_lt hl_lt, by omega⟩

theorem erdos677_cross_length_adjacent_impossible (n : ℕ) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    blockLcm n k ≠ blockLcm (n + k) l := by
  intro hlcm
  obtain ⟨⟨z, hgt, hle, _⟩, _, _⟩ := erdos677_cross_length_two_adic_gap hk hl le_rfl hlcm
  omega

/-- **Theorem 12.6c (100% Unconditional — Cross-Length Bertrand Lower Bound `ℓ < m` &
Prime-Free Upper-Block / Half-Window Theorem)**:
Using Mathlib's Bertrand's Postulate (`Nat.exists_prime_lt_and_le_two_mul`):
for EVERY `k ≥ 1, ℓ : ℕ` and disjoint `n + k ≤ m` with `blockLcm n k = blockLcm m ℓ`:
1. `(m, m + ℓ]` contains NO prime number;
2. Every prime `p ∣ blockProd m ℓ` satisfies `p ≤ n + k`;
3. **`ℓ < m`** (for same-length `ℓ = k`: **`k < m`** unconditionally for ALL `k ≥ 1`!);
4. If `m < 2 * ℓ`, then `(n + k, (m + ℓ) / 2]` is ALSO prime-free and `m + ℓ < 4 * (n + k) + 1`. -/
theorem erdos677_bertrand_cross_length_lower_bound {n m k l : ℕ} (hk : 1 ≤ k)
    (hdisj : n + k ≤ m) (hlcm : blockLcm n k = blockLcm m l) :
    (∀ p : ℕ, m < p → p ≤ m + l → ¬ p.Prime) ∧
    (∀ p : ℕ, p.Prime → p ∣ blockProd m l → p ≤ n + k) ∧
    l < m ∧
    (m < 2 * l → (∀ p : ℕ, n + k < p → p ≤ (m + l) / 2 → ¬ p.Prime) ∧ m + l < 4 * (n + k) + 1) := by
  have hall_le : ∀ p : ℕ, p.Prime → p ∣ blockProd m l → p ≤ n + k := by
    intro p hp hpm
    have hdiv_m : p ∣ blockLcm m l := by
      have hmem : ∃ x ∈ Finset.Icc (m + 1) (m + l), p ∣ x :=
        hp.prime.dvd_finsetProd_iff id |>.mp hpm
      rcases hmem with ⟨x, hx_mem, hpx⟩
      exact dvd_trans hpx (Finset.dvd_lcm (f := id) hx_mem)
    have hdiv_n : p ∣ blockProd n k := by
      rw [← hlcm] at hdiv_m
      exact dvd_trans hdiv_m (blockLcm_dvd_blockProd n k)
    rcases (hp.prime.dvd_finsetProd_iff id).mp hdiv_n with ⟨x, hx_mem, hpx⟩
    have hx_b := Finset.mem_Icc.mp hx_mem
    change p ∣ x at hpx
    exact le_trans (Nat.le_of_dvd (by omega) hpx) hx_b.2
  have hpf : ∀ p : ℕ, m < p → p ≤ m + l → ¬ p.Prime := by
    intro p hgt hle hp
    have hp_mem : p ∈ Finset.Icc (m + 1) (m + l) := Finset.mem_Icc.mpr ⟨by omega, hle⟩
    have hp_dvd : p ∣ blockProd m l := Finset.dvd_prod_of_mem id hp_mem
    have hle_nk := hall_le p hp hp_dvd
    omega
  have hl_lt_m : l < m := by
    by_contra hle
    have hm_pos : m ≠ 0 := by omega
    obtain ⟨p, hp, hm_lt_p, hp_le_2m⟩ := Nat.exists_prime_lt_and_le_two_mul m hm_pos
    exact hpf p hm_lt_p (by omega) hp
  refine ⟨hpf, hall_le, hl_lt_m, ?_⟩
  intro hm_lt_2l
  have hhalf_pf : ∀ p : ℕ, n + k < p → p ≤ (m + l) / 2 → ¬ p.Prime := by
    intro p hgt hle hp
    by_cases hpl : p ≤ l
    · -- Any integer `p ≤ l` has a multiple in `[m + 1, m + l]`
      have hp_mem0 : p ∈ Finset.Icc (0 + 1) (0 + l) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hdvd0 : p ∣ blockLcm 0 l := Finset.dvd_lcm (f := id) hp_mem0
      have hdvd : p ∣ blockLcm m l := dvd_trans hdvd0 (blockLcm_zero_dvd_blockLcm m l)
      have hle_nk := hall_le p hp (dvd_trans hdvd (blockLcm_dvd_blockProd m l))
      omega
    · -- Since `l < p ≤ (m + l) / 2` and `m < 2 * l`, we have `m < 2 * p ≤ m + l`!
      have h2p_mem : 2 * p ∈ Finset.Icc (m + 1) (m + l) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hp_dvd : p ∣ blockProd m l :=
        dvd_trans (dvd_mul_left p 2) (Finset.dvd_prod_of_mem id h2p_mem)
      have hle_nk := hall_le p hp hp_dvd
      omega
  refine ⟨hhalf_pf, ?_⟩
  by_contra hge
  obtain ⟨p, hp, hnk_lt_p, hp_le_2nk⟩ := Nat.exists_prime_lt_and_le_two_mul (n + k) (by omega)
  exact hhalf_pf p hnk_lt_p (by omega) hp

/-- **Theorem 12.10b (100% Unconditional — `(4, 2)` Defect Avoidance & Universal All-Lengths /
All-Defects Erdős #677 Curve Non-Rationality Over `ℚ(t)`)**:
1. For EVERY `n, m : ℕ`, `blockDefect n 4 ≠ 4 * blockDefect m 2` (since `D(n, 4) ∈ {2, 6}`
   and `D(m, 2) = 1`), so Erdős #677 NEVER hits the degenerate polynomial identity `(4, 2, B = 4 A)`.
2. For **EVERY** pair of lengths `k ≥ 2, ℓ ≥ 2` and **EVERY** realizable Erdős #677 defect pair
   `A = blockDefect m₀ ℓ, B = blockDefect n₀ k` (with `k = ℓ → B < A`), the homogenized curve
   `C B * WP^k * ∏_{i=1}^ℓ (Q₁ + i WQ) = C A * WQ^ℓ * ∏_{i=1}^k (P₁ + i WP)`
   has **ZERO nonconstant `ℚ(t)`-parametrizations** — NO irreducible component has genus `0`,
   for ALL `(k, ℓ) ∈ ℕ_{≥ 2} × ℕ_{≥ 2}` with ZERO exceptions! -/
theorem erdos677_k4_l2_defect_avoidance (n m : ℕ) :
    blockDefect n 4 ≠ 4 * blockDefect m 2 := by
  have h4 := blockDefect_k4_mem n
  have h2 : blockDefect m 2 = 1 := by
    have hd := blockDefect_dvd_factorial m (by norm_num : 1 ≤ 2)
    have hpos := blockDefect_pos m 2
    have h1 : (2 - 1).factorial = 1 := rfl
    rw [h1] at hd
    exact Nat.dvd_one.mp hd
  rw [h2]
  omega

theorem erdos677_all_lengths_all_defects_nonrational {k l n₀ m₀ : ℕ}
    (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hne_eq : k = l → blockDefect n₀ k < blockDefect m₀ l)
    {P₁ WP Q₁ WQ : Polynomial ℚ}
    (hWP : WP ≠ 0) (hWQ : WQ ≠ 0)
    (hcopP : IsCoprime P₁ WP) (hcopQ : IsCoprime Q₁ WQ)
    (heq : C (blockDefect n₀ k : ℚ) * WP ^ k * (∏ i ∈ Finset.Icc 1 l, (Q₁ + C (i : ℚ) * WQ)) =
           C (blockDefect m₀ l : ℚ) * WQ ^ l * (∏ i ∈ Finset.Icc 1 k, (P₁ + C (i : ℚ) * WP))) :
    P₁.natDegree = 0 ∧ WP.natDegree = 0 ∧ Q₁.natDegree = 0 ∧ WQ.natDegree = 0 := by
  have hA : 1 ≤ blockDefect m₀ l := blockDefect_pos m₀ l
  have hB : 1 ≤ blockDefect n₀ k := blockDefect_pos n₀ k
  rcases lt_trichotomy l k with hlk | hkl_eq | hkl
  · -- `l < k`: apply Theorem 12.10 directly, using `erdos677_k4_l2_defect_avoidance`!
    refine cross_length_erdos677_curve_nonrational_all hl hlk hA hB ?_ hWP hWQ hcopP hcopQ heq
    rintro ⟨rfl, rfl, h42⟩
    exact erdos677_k4_l2_defect_avoidance n₀ m₀ h42
  · -- `l = k`: reduce to `Path11.erdos677_curve_nonrational_Q`!
    subst hkl_eq
    have hBA : blockDefect n₀ l < blockDefect m₀ l := hne_eq rfl
    have hl3 : 3 ≤ l := by
      by_contra hlt
      have hl2 : l = 2 := by omega
      subst hl2
      have h1 : blockDefect n₀ 2 = 1 := Nat.dvd_one.mp (blockDefect_dvd_factorial n₀ (by norm_num))
      have h2 : blockDefect m₀ 2 = 1 := Nat.dvd_one.mp (blockDefect_dvd_factorial m₀ (by norm_num))
      omega
    -- Prove `WP` and `WQ` are associates via `WP ^ l ∣ WQ ^ l` and `WQ ^ l ∣ WP ^ l`!
    have hcop_Pprod : IsCoprime WP (∏ i ∈ Finset.Icc 1 l, (P₁ + C (i : ℚ) * WP)) := by
      refine IsCoprime.prod_right fun i _ => ?_
      rcases hcopP with ⟨u, v, huv⟩
      refine ⟨v - u * C (i : ℚ), u, ?_⟩
      calc (v - u * C (i : ℚ)) * WP + u * (P₁ + C (i : ℚ) * WP) = u * P₁ + v * WP := by ring
        _ = 1 := huv
    have hcop_Qprod : IsCoprime WQ (∏ i ∈ Finset.Icc 1 l, (Q₁ + C (i : ℚ) * WQ)) := by
      refine IsCoprime.prod_right fun i _ => ?_
      rcases hcopQ with ⟨u, v, huv⟩
      refine ⟨v - u * C (i : ℚ), u, ?_⟩
      calc (v - u * C (i : ℚ)) * WQ + u * (Q₁ + C (i : ℚ) * WQ) = u * Q₁ + v * WQ := by ring
        _ = 1 := huv
    have hA_ne : (blockDefect m₀ l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hB_ne : (blockDefect n₀ l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hWP_pow_dvd : WP ^ l ∣ WQ ^ l := by
      have h1 : WP ^ l ∣ WQ ^ l * (C (blockDefect m₀ l : ℚ) * ∏ i ∈ Finset.Icc 1 l, (P₁ + C (i : ℚ) * WP)) := by
        refine ⟨C (blockDefect n₀ l : ℚ) * ∏ i ∈ Finset.Icc 1 l, (Q₁ + C (i : ℚ) * WQ), ?_⟩
        calc
          WQ ^ l * (C (blockDefect m₀ l : ℚ) * ∏ i ∈ Finset.Icc 1 l, (P₁ + C (i : ℚ) * WP))
              = C (blockDefect m₀ l : ℚ) * WQ ^ l * ∏ i ∈ Finset.Icc 1 l, (P₁ + C (i : ℚ) * WP) := by ring
          _ = C (blockDefect n₀ l : ℚ) * WP ^ l * ∏ i ∈ Finset.Icc 1 l, (Q₁ + C (i : ℚ) * WQ) := heq.symm
          _ = WP ^ l * (C (blockDefect n₀ l : ℚ) * ∏ i ∈ Finset.Icc 1 l, (Q₁ + C (i : ℚ) * WQ)) := by ring
      have hcopA : IsCoprime (WP ^ l) (C (blockDefect m₀ l : ℚ)) :=
        ⟨0, C (blockDefect m₀ l : ℚ)⁻¹, by rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ hA_ne, map_one]⟩
      exact (hcopA.mul_right hcop_Pprod.pow_left).dvd_of_dvd_mul_right h1
    have hWQ_pow_dvd : WQ ^ l ∣ WP ^ l := by
      have h1 : WQ ^ l ∣ WP ^ l * (C (blockDefect n₀ l : ℚ) * ∏ i ∈ Finset.Icc 1 l, (Q₁ + C (i : ℚ) * WQ)) := by
        refine ⟨C (blockDefect m₀ l : ℚ) * ∏ i ∈ Finset.Icc 1 l, (P₁ + C (i : ℚ) * WP), ?_⟩
        calc
          WP ^ l * (C (blockDefect n₀ l : ℚ) * ∏ i ∈ Finset.Icc 1 l, (Q₁ + C (i : ℚ) * WQ))
              = C (blockDefect n₀ l : ℚ) * WP ^ l * ∏ i ∈ Finset.Icc 1 l, (Q₁ + C (i : ℚ) * WQ) := by ring
          _ = C (blockDefect m₀ l : ℚ) * WQ ^ l * ∏ i ∈ Finset.Icc 1 l, (P₁ + C (i : ℚ) * WP) := heq
          _ = WQ ^ l * (C (blockDefect m₀ l : ℚ) * ∏ i ∈ Finset.Icc 1 l, (P₁ + C (i : ℚ) * WP)) := by ring
      have hcopB : IsCoprime (WQ ^ l) (C (blockDefect n₀ l : ℚ)) :=
        ⟨0, C (blockDefect n₀ l : ℚ)⁻¹, by rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ hB_ne, map_one]⟩
      exact (hcopB.mul_right hcop_Qprod.pow_left).dvd_of_dvd_mul_right h1
    -- Extract `WP ∣ WQ` and `WQ ∣ WP`, hence `WQ = C c * WP` with `c ≠ 0`!
    have hdvd_of_pow_dvd : ∀ {X Y : Polynomial ℚ}, X ≠ 0 → X ^ l ∣ Y ^ l → X ∣ Y := by
      intro X Y hX hpow
      set G := EuclideanDomain.gcd X Y
      have hG_ne : G ≠ 0 := fun h0 => hX (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left X Y))
      set U := X / G
      set V := Y / G
      have hGU : G * U = X := EuclideanDomain.mul_div_cancel' hG_ne (EuclideanDomain.gcd_dvd_left _ _)
      have hGV : G * V = Y := EuclideanDomain.mul_div_cancel' hG_ne (EuclideanDomain.gcd_dvd_right _ _)
      have hcopUV : IsCoprime U V := by
        have hbez := EuclideanDomain.gcd_eq_gcd_ab X Y
        refine ⟨EuclideanDomain.gcdA X Y, EuclideanDomain.gcdB X Y, ?_⟩
        apply mul_left_cancel₀ hG_ne
        calc
          G * (EuclideanDomain.gcdA X Y * U + EuclideanDomain.gcdB X Y * V)
              = (G * U) * EuclideanDomain.gcdA X Y + (G * V) * EuclideanDomain.gcdB X Y := by ring
          _ = X * EuclideanDomain.gcdA X Y + Y * EuclideanDomain.gcdB X Y := by rw [hGU, hGV]
          _ = G := hbez.symm
          _ = G * 1 := (mul_one G).symm
      have hU_pow : U ^ l ∣ V ^ l := by
        rcases hpow with ⟨W, hW⟩
        refine ⟨W, ?_⟩
        apply mul_left_cancel₀ (pow_ne_zero l hG_ne)
        calc
          G ^ l * V ^ l = (G * V) ^ l := (mul_pow _ _ _).symm
          _ = Y ^ l := by rw [hGV]
          _ = X ^ l * W := hW
          _ = (G * U) ^ l * W := by rw [hGU]
          _ = G ^ l * (U ^ l * W) := by rw [mul_pow, mul_assoc]
      have hUl_unit : IsUnit (U ^ l) := isUnit_of_dvd_one (by
        have h1 : U ^ l ∣ V ^ l * 1 := by simpa using hU_pow
        exact (hcopUV.pow_left.pow_right).dvd_of_dvd_mul_left h1)
      have hU_u : IsUnit U := isUnit_of_dvd_unit (dvd_pow_self U (by omega)) hUl_unit
      rcases hU_u.exists_left_inv with ⟨u', hu'⟩
      refine ⟨u' * V, ?_⟩
      calc
        Y = G * V := hGV.symm
        _ = G * ((u' * U) * V) := by rw [hu', one_mul]
        _ = (G * U) * (u' * V) := by ring
        _ = X * (u' * V) := by rw [hGU]
    obtain ⟨uW, huW⟩ := hdvd_of_pow_dvd hWP hWP_pow_dvd
    have hWQ_dvd_WP : WQ ∣ WP := hdvd_of_pow_dvd hWQ hWQ_pow_dvd
    have huW_ne : uW ≠ 0 := fun h0 => hWQ (by rw [huW, h0, mul_zero])
    have huW_deg0 : uW.natDegree = 0 := by
      have h1 := Polynomial.natDegree_le_of_dvd ⟨uW, huW⟩ hWQ
      have h2 := Polynomial.natDegree_le_of_dvd hWQ_dvd_WP hWP
      have hm := Polynomial.natDegree_mul hWP huW_ne
      rw [← huW] at hm; omega
    set c : ℚ := uW.coeff 0
    have hc_ne : c ≠ 0 := by
      intro h0; apply huW_ne; rw [Polynomial.eq_C_of_natDegree_eq_zero huW_deg0]; change C c = 0; rw [h0, map_zero]
    have hWQ_eq : WQ = C c * WP := by
      rw [huW, Polynomial.eq_C_of_natDegree_eq_zero huW_deg0, mul_comm]
    set Q₁' : Polynomial ℚ := C c⁻¹ * Q₁
    have hcopQ' : IsCoprime Q₁' WP := by
      rcases hcopQ with ⟨a, b, hab⟩
      rw [hWQ_eq] at hab
      refine ⟨a * C c, b * C c, ?_⟩
      dsimp only [Q₁']
      calc
        a * C c * (C c⁻¹ * Q₁) + b * C c * WP
            = a * (C (c * c⁻¹)) * Q₁ + b * (C c * WP) := by rw [map_mul]; ring
        _ = a * Q₁ + b * (C c * WP) := by rw [mul_inv_cancel₀ hc_ne, map_one, mul_one]
        _ = 1 := hab
    have hprod_Q' : ∏ i ∈ Finset.Icc 1 l, (Q₁ + C (i : ℚ) * WQ) =
        C (c ^ l) * ∏ i ∈ Finset.Icc 1 l, (Q₁' + C (i : ℚ) * WP) := by
      have hc_prod : C (c ^ l) = ∏ _i ∈ Finset.Icc 1 l, C c := by
        rw [Finset.prod_const, Nat.card_Icc, show l + 1 - 1 = l by omega, map_pow]
      rw [hc_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hWQ_eq]; dsimp only [Q₁']
      calc
        Q₁ + C (i : ℚ) * (C c * WP) = C (c * c⁻¹) * Q₁ + C c * (C (i : ℚ) * WP) := by
          rw [mul_inv_cancel₀ hc_ne, map_one, one_mul]; ring
        _ = C c * (C c⁻¹ * Q₁ + C (i : ℚ) * WP) := by rw [map_mul]; ring
    set R : ℚ := (blockDefect m₀ l : ℚ) / (blockDefect n₀ l : ℚ)
    have hR_gt1 : (1 : ℚ) < R := by
      dsimp only [R]; rw [one_lt_div (by positivity : (0 : ℚ) < (blockDefect n₀ l : ℚ))]
      exact_mod_cast hBA
    have hR_ne : R ≠ 0 := by linarith
    have hR_abs : |R| ≠ 1 := by rw [abs_of_pos (by linarith)]; linarith
    have heq' : ∏ i ∈ Finset.Icc 1 l, (Q₁' + C (i : ℚ) * WP) =
        C R * ∏ i ∈ Finset.Icc 1 l, (P₁ + C (i : ℚ) * WP) := by
      have hcancel : C (blockDefect n₀ l : ℚ) * ∏ i ∈ Finset.Icc 1 l, (Q₁' + C (i : ℚ) * WP) =
          C (blockDefect m₀ l : ℚ) * ∏ i ∈ Finset.Icc 1 l, (P₁ + C (i : ℚ) * WP) := by
        apply mul_left_cancel₀ (mul_ne_zero (Polynomial.C_ne_zero.mpr (pow_ne_zero l hc_ne)) (pow_ne_zero l hWP))
        calc
          (C (c ^ l) * WP ^ l) * (C (blockDefect n₀ l : ℚ) * ∏ i ∈ Finset.Icc 1 l, (Q₁' + C (i : ℚ) * WP))
              = C (blockDefect n₀ l : ℚ) * WP ^ l * (C (c ^ l) * ∏ i ∈ Finset.Icc 1 l, (Q₁' + C (i : ℚ) * WP)) := by ring
          _ = C (blockDefect n₀ l : ℚ) * WP ^ l * ∏ i ∈ Finset.Icc 1 l, (Q₁ + C (i : ℚ) * WQ) := by rw [← hprod_Q']
          _ = C (blockDefect m₀ l : ℚ) * WQ ^ l * ∏ i ∈ Finset.Icc 1 l, (P₁ + C (i : ℚ) * WP) := heq
          _ = (C (c ^ l) * WP ^ l) * (C (blockDefect m₀ l : ℚ) * ∏ i ∈ Finset.Icc 1 l, (P₁ + C (i : ℚ) * WP)) := by
                rw [hWQ_eq, mul_pow, ← map_pow]; ring
      calc
        ∏ i ∈ Finset.Icc 1 l, (Q₁' + C (i : ℚ) * WP)
            = C (blockDefect n₀ l : ℚ)⁻¹ * (C (blockDefect n₀ l : ℚ) * ∏ i ∈ Finset.Icc 1 l, (Q₁' + C (i : ℚ) * WP)) := by
              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hB_ne, map_one, one_mul]
        _ = C (blockDefect n₀ l : ℚ)⁻¹ * (C (blockDefect m₀ l : ℚ) * ∏ i ∈ Finset.Icc 1 l, (P₁ + C (i : ℚ) * WP)) := by
              rw [hcancel]
        _ = C R * ∏ i ∈ Finset.Icc 1 l, (P₁ + C (i : ℚ) * WP) := by
              rw [← mul_assoc, ← map_mul]; dsimp only [R]; rw [div_eq_inv_mul]
    obtain ⟨hP1_d, hQ1'_d, hWP_d⟩ :=
      erdos677_curve_nonrational_Q hl3 hR_ne hR_abs hWP hcopP hcopQ' heq'
    have hQ1_d : Q₁.natDegree = 0 := by
      dsimp only [Q₁'] at hQ1'_d
      rwa [Polynomial.natDegree_C_mul (inv_ne_zero hc_ne)] at hQ1'_d
    have hWQ_d : WQ.natDegree = 0 := by
      rw [hWQ_eq, Polynomial.natDegree_C_mul hc_ne, hWP_d]
    exact ⟨hP1_d, hWP_d, hQ1_d, hWQ_d⟩
  · -- `k < l`: symmetric swap to Theorem 12.10!
    have ⟨hQ1_d, hWQ_d, hP1_d, hWP_d⟩ :=
      cross_length_erdos677_curve_nonrational_all hk hkl hB hA (by
        rintro ⟨rfl, rfl, h42⟩
        exact erdos677_k4_l2_defect_avoidance m₀ n₀ h42) hWQ hWP hcopQ hcopP heq.symm
    exact ⟨hP1_d, hWP_d, hQ1_d, hWQ_d⟩

end UnconditionalDeepExtensions

/-! ============================================================================
    PART IV:
    1. Unconditional Cross-Length Critical-Value Factorization in `ℤ[X]` (Theorem 12.11)
    2. Conditional ONLY on `ATGTheoremB_Affine`:
       - `ℓ = 2` Cross-Length Ratio Finiteness (Theorem 12.12b)
       - General Cross-Length Ratio Finiteness for ALL `k > ℓ ≥ 2` (Theorem 12.13)
       - Headline Universal Generalized Erdős #677 Effective Finiteness for EVERY
         fixed pair `(k, ℓ)` with `k ≥ 2, ℓ ≥ 2` (Theorem 12.14)
============================================================================ -/

section CrossLengthFactorizationAndATG

/-- Shared 100% unconditional algebraic helper: given `k ≥ 3` and the distinct real critical
points `c : Fin (k - 1) → ℝ` of `f_k`, constructs monic `pQ = (1/k) f_k'` and squarefree
`Φ ∈ ℚ[T]` whose real roots are EXACTLY the critical values `{f_k(c j)}`, with `pQ ^ 2 ∣ Φ.comp f_k`! -/
private lemma exists_crit_radPoly {k : ℕ} (hk : 3 ≤ k) {c : Fin (k - 1) → ℝ}
    (hc_inj : Function.Injective c)
    (hc_deriv : ∀ j : Fin (k - 1), (risingBlockPoly ℝ k).derivative.eval (c j) = 0)
    (hf'_eq : (risingBlockPoly ℝ k).derivative = C (k : ℝ) * ∏ j : Fin (k - 1), (X - C (c j))) :
    let φ : ℚ →+* ℝ := Rat.castHom ℝ
    ∃ (pQ Φ : Polynomial ℚ),
      pQ.map φ = ∏ j : Fin (k - 1), (X - C (c j)) ∧
      pQ.Monic ∧ pQ.natDegree = k - 1 ∧ pQ ≠ 0 ∧
      Φ ≠ 0 ∧ IsCoprime Φ Φ.derivative ∧ Squarefree Φ ∧ 1 ≤ Φ.natDegree ∧
      (∀ j : Fin (k - 1), (Φ.map φ).eval ((risingBlockPoly ℝ k).eval (c j)) = 0) ∧
      (∀ x : ℝ, (Φ.map φ).eval x = 0 → ∃ j : Fin (k - 1), (risingBlockPoly ℝ k).eval (c j) = x) ∧
      pQ ^ 2 ∣ Φ.comp (risingBlockPoly ℚ k) := by
  let φ : ℚ →+* ℝ := Rat.castHom ℝ
  have hφ_inj : Function.Injective φ := Rat.cast_injective
  set fQ : Polynomial ℚ := risingBlockPoly ℚ k
  set fR : Polynomial ℝ := risingBlockPoly ℝ k
  have hfQ_map : fQ.map φ = fR := risingBlockPoly_map φ k
  have hkR_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set pQ : Polynomial ℚ := C (k : ℚ)⁻¹ * fQ.derivative
  have hpQ_map : pQ.map φ = ∏ j : Fin (k - 1), (X - C (c j)) := by
    dsimp only [pQ]
    rw [Polynomial.map_mul, Polynomial.map_C, ← Polynomial.derivative_map, hfQ_map, hf'_eq]
    have hinv : φ (k : ℚ)⁻¹ = (k : ℝ)⁻¹ := by simp [φ]
    rw [hinv, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hkR_ne, map_one, one_mul]
  have hpQ_mon : pQ.Monic := by
    have hmonR : (pQ.map φ).Monic := by
      rw [hpQ_map]; exact Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
    rw [Polynomial.Monic, Polynomial.leadingCoeff_map_of_injective hφ_inj] at hmonR
    exact hφ_inj (by simpa using hmonR)
  have hpQ_deg : pQ.natDegree = k - 1 := by
    have hdegR : (pQ.map φ).natDegree = k - 1 := by
      rw [hpQ_map, Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)]
      simp
    rwa [Polynomial.natDegree_map_eq_of_injective hφ_inj] at hdegR
  have hpQ_ne : pQ ≠ 0 := hpQ_mon.ne_zero
  let M : Matrix (Fin (k - 1)) (Fin (k - 1)) ℚ :=
    fun m i => ((fQ * X ^ i.val) %ₘ pQ).coeff m.val
  let V : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ := Matrix.vandermonde c
  let D : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ := Matrix.diagonal (fun j => fR.eval (c j))
  have hDV : D * V = V * M.map φ := by
    ext j i
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [D, V, Matrix.vandermonde_apply, Matrix.map_apply]
    set remQ := (fQ * X ^ i.val) %ₘ pQ
    have hrem_deg : remQ.natDegree < k - 1 := by
      by_cases hr0 : remQ = 0
      · rw [hr0, Polynomial.natDegree_zero]; omega
      · have hlt : remQ.degree < pQ.degree := Polynomial.degree_modByMonic_lt (fQ * X ^ i.val) hpQ_mon
        rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hpQ_ne, hpQ_deg] at hlt
        exact WithBot.coe_lt_coe.mp hlt
    have hrem_sum : remQ = ∑ m : Fin (k - 1), C (remQ.coeff m.val) * X ^ m.val := by
      conv_lhs => rw [Polynomial.as_sum_range' remQ (k - 1) hrem_deg]
      rw [Fin.sum_univ_eq_sum_range (fun m => C (remQ.coeff m) * X ^ m)]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Polynomial.C_mul_X_pow_eq_monomial]
    have hrem_eval : (remQ.map φ).eval (c j) = ∑ m : Fin (k - 1), (c j) ^ m.val * φ (M m i) := by
      conv_lhs => rw [hrem_sum]
      rw [Polynomial.map_sum, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        eval_mul, eval_C, eval_pow, eval_X, M, remQ]
      ring
    have hdiv_eq := Polynomial.modByMonic_add_div (fQ * X ^ i.val) pQ
    have hmap_eq := congrArg (fun P => (P.map φ).eval (c j)) hdiv_eq
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      eval_add, eval_mul, eval_pow, eval_X, hfQ_map] at hmap_eq
    have hp_zero : (pQ.map φ).eval (c j) = 0 := by
      rw [hpQ_map, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    rw [hp_zero, zero_mul, add_zero] at hmap_eq
    have hlhs : ∑ x : Fin (k - 1), Matrix.diagonal (fun j => fR.eval (c j)) j x * c x ^ i.val =
        fR.eval (c j) * c j ^ i.val := by simp [Matrix.diagonal_apply]
    rw [hlhs, ← hrem_eval, hmap_eq]
  have hV_det_ne : V.det ≠ 0 := by
    dsimp only [V]
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hij : i < j := Finset.mem_Ioi.mp hj
    exact sub_ne_zero.mpr fun h => hij.ne' (hc_inj h)
  have hV_unit : IsUnit V.det := isUnit_iff_ne_zero.mpr hV_det_ne
  set χ : Polynomial ℚ := M.charpoly
  have hχ_map : χ.map φ = ∏ j : Fin (k - 1), (X - C (fR.eval (c j))) := by
    dsimp only [χ]
    rw [← Matrix.charpoly_map M φ]
    have hconj : M.map φ = V⁻¹ * (D * V) := by
      rw [hDV, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul V hV_unit, Matrix.one_mul]
    rw [hconj, Matrix.charpoly_mul_comm, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv V hV_unit, Matrix.mul_one]
    exact Matrix.charpoly_diagonal _
  have hχ_ne : χ ≠ 0 := by
    intro h0
    have hm := congrArg Polynomial.natDegree hχ_map
    rw [h0, Polynomial.map_zero, Polynomial.natDegree_zero,
      Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)] at hm
    simp at hm; omega
  set Φ : Polynomial ℚ := Path10.radPoly χ
  have hΦ_ne : Φ ≠ 0 := Path10.radPoly_ne_zero hχ_ne
  have hΦ_cop : IsCoprime Φ Φ.derivative := isCoprime_radPoly_deriv hχ_ne
  have hΦ_sqf : Squarefree Φ := Path10.squarefree_radPoly hχ_ne
  have hΦ_eval_crit : ∀ j : Fin (k - 1), (Φ.map φ).eval (fR.eval (c j)) = 0 := by
    intro j
    rcases dvd_radPoly_pow χ hχ_ne with ⟨w, hw⟩
    have hmap_dvd : χ.map φ ∣ (Φ.map φ) ^ (χ.natDegree + 1) :=
      ⟨w.map φ, by rw [← Polynomial.map_pow, ← Polynomial.map_mul, hw]⟩
    have hχ0 : (χ.map φ).eval (fR.eval (c j)) = 0 := by
      rw [hχ_map, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    rcases hmap_dvd with ⟨u, hu⟩
    have hev := congrArg (Polynomial.eval (fR.eval (c j))) hu
    rw [eval_pow, eval_mul, hχ0, zero_mul] at hev
    exact eq_zero_of_pow_eq_zero hev
  have hΦ_root_mem : ∀ x : ℝ, (Φ.map φ).eval x = 0 → ∃ j : Fin (k - 1), fR.eval (c j) = x := by
    intro x hx
    have hΦ_dvd_χ : Φ ∣ χ := ⟨EuclideanDomain.gcd χ χ.derivative, (Path10.radPoly_mul_gcd' hχ_ne).symm⟩
    rcases hΦ_dvd_χ with ⟨w, hw⟩
    have hχ0 : (χ.map φ).eval x = 0 := by
      rw [hw, Polynomial.map_mul, eval_mul, hx, zero_mul]
    rw [hχ_map, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hχ0
    rcases hχ0 with ⟨j, _, hj⟩
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hj
    exact ⟨j, hj.symm⟩
  have hΦ_deg_ge1 : 1 ≤ Φ.natDegree := by
    have hroot : (X - C (fR.eval (c ⟨0, by omega⟩))) ∣ Φ.map φ :=
      Polynomial.dvd_iff_isRoot.mpr (hΦ_eval_crit ⟨0, by omega⟩)
    have hΦmap_ne : Φ.map φ ≠ 0 := fun h => hΦ_ne (Polynomial.map_injective φ hφ_inj (by simpa using h))
    have hle := Polynomial.natDegree_le_of_dvd hroot hΦmap_ne
    rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_map_eq_of_injective hφ_inj] at hle
    exact hle
  have hpQ_sq_dvd : pQ ^ 2 ∣ Φ.comp fQ := by
    refine dvd_of_map_dvd_Q_R (pow_ne_zero 2 hpQ_ne) ?_
    rw [Polynomial.map_pow, hpQ_map, ← Finset.prod_pow, Polynomial.map_comp, hfQ_map]
    have hind : ∀ s : Finset (Fin (k - 1)),
        (∏ j ∈ s, (X - C (c j)) ^ 2) ∣ (Φ.map φ).comp fR := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a u hau ih =>
        rw [Finset.prod_insert hau]
        have ha_dvd : (X - C (c a)) ^ 2 ∣ (Φ.map φ).comp fR := by
          have h1 : (X - C (c a)) ^ 2 ∣ (fR - C (fR.eval (c a))) :=
            double_root_dvd_of_deriv_eq_zero rfl (hc_deriv a)
          rcases Polynomial.dvd_iff_isRoot.mpr (hΦ_eval_crit a) with ⟨w, hw⟩
          exact dvd_trans h1 ⟨w.comp fR, by
            rw [hw, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]⟩
        have hcop : IsCoprime ((X - C (c a)) ^ 2) (∏ j ∈ u, (X - C (c j)) ^ 2) := by
          refine IsCoprime.prod_right fun j hj => ?_
          have hd_ne : c j - c a ≠ 0 := sub_ne_zero.mpr fun h => hau (hc_inj h.symm ▸ hj)
          have hlin : IsCoprime (X - C (c a)) (X - C (c j)) := by
            refine ⟨C (c j - c a)⁻¹, -C (c j - c a)⁻¹, ?_⟩
            have : C (c j - c a)⁻¹ * (X - C (c a)) + (-C (c j - c a)⁻¹) * (X - C (c j)) =
                C ((c j - c a)⁻¹ * (c j - c a)) := by simp only [map_mul, map_sub]; ring
            rw [this, inv_mul_cancel₀ hd_ne, map_one]
          exact hlin.pow_left.pow_right
        exact hcop.mul_dvd ha_dvd ih
    exact hind Finset.univ
  exact ⟨pQ, Φ, hpQ_map, hpQ_mon, hpQ_deg, hpQ_ne, hΦ_ne, hΦ_cop, hΦ_sqf, hΦ_deg_ge1,
    hΦ_eval_crit, hΦ_root_mem, hpQ_sq_dvd⟩

/-- Shared 100% unconditional algebraic helper: for any nonzero `Ψ ∈ ℚ[T]` vanishing at the
critical values `{f_k(c j) : j ∈ S}`, `qQ := gcd pQ (Ψ.comp f_k)` satisfies `S.card ≤ qQ.natDegree`
and `qQ ^ 2 ∣ Ψ.comp f_k`! -/
private lemma gcd_sq_dvd_comp_risingBlockPoly {k : ℕ} (_hk : 3 ≤ k) {c : Fin (k - 1) → ℝ}
    (hc_inj : Function.Injective c)
    (hc_deriv : ∀ j : Fin (k - 1), (risingBlockPoly ℝ k).derivative.eval (c j) = 0)
    {pQ Ψ : Polynomial ℚ} (hpQ_ne : pQ ≠ 0)
    (hpQ_map : pQ.map (Rat.castHom ℝ) = ∏ j : Fin (k - 1), (X - C (c j)))
    {S : Finset (Fin (k - 1))}
    (hΨ_S : ∀ j ∈ S, (Ψ.map (Rat.castHom ℝ)).eval ((risingBlockPoly ℝ k).eval (c j)) = 0) :
    let qQ := EuclideanDomain.gcd pQ (Ψ.comp (risingBlockPoly ℚ k))
    qQ ≠ 0 ∧ S.card ≤ qQ.natDegree ∧ qQ ^ 2 ∣ Ψ.comp (risingBlockPoly ℚ k) := by
  let φ : ℚ →+* ℝ := Rat.castHom ℝ
  have hφ_inj : Function.Injective φ := Rat.cast_injective
  set fQ : Polynomial ℚ := risingBlockPoly ℚ k
  set fR : Polynomial ℝ := risingBlockPoly ℝ k
  have hfQ_map : fQ.map φ = fR := risingBlockPoly_map φ k
  set qQ : Polynomial ℚ := EuclideanDomain.gcd pQ (Ψ.comp fQ)
  have hqQ_ne : qQ ≠ 0 := by
    intro h0
    have : qQ ∣ pQ := EuclideanDomain.gcd_dvd_left _ _
    rw [h0, zero_dvd_iff] at this
    exact hpQ_ne this
  have hqQ_map_ne : qQ.map φ ≠ 0 :=
    fun h0 => hqQ_ne (Polynomial.map_injective φ hφ_inj (by simpa using h0))
  have hqQ_root : ∀ j : Fin (k - 1), (Ψ.map φ).eval (fR.eval (c j)) = 0 →
      (qQ.map φ).eval (c j) = 0 := by
    intro j hj
    have hbez := EuclideanDomain.gcd_eq_gcd_ab pQ (Ψ.comp fQ)
    have hm := congrArg (fun P => (P.map φ).eval (c j)) hbez
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_comp, hfQ_map,
      eval_add, eval_mul, Polynomial.eval_comp] at hm
    have hp0 : (pQ.map φ).eval (c j) = 0 := by
      rw [hpQ_map, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    rw [hp0, zero_mul, zero_add, hj, zero_mul] at hm
    exact hm
  have hS_dvd : (∏ j ∈ S, (X - C (c j))) ∣ qQ.map φ := by
    have hind : ∀ s : Finset (Fin (k - 1)), (∀ j ∈ s, (qQ.map φ).eval (c j) = 0) →
        (∏ j ∈ s, (X - C (c j))) ∣ qQ.map φ := by
      intro s hs
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a u hau ih =>
        rw [Finset.prod_insert hau]
        have ha_dvd : (X - C (c a)) ∣ qQ.map φ :=
          Polynomial.dvd_iff_isRoot.mpr (hs a (Finset.mem_insert_self a u))
        have hcop : IsCoprime (X - C (c a)) (∏ j ∈ u, (X - C (c j))) := by
          refine IsCoprime.prod_right fun j hj => ?_
          have hd_ne : c j - c a ≠ 0 := sub_ne_zero.mpr fun h => hau (hc_inj h.symm ▸ hj)
          refine ⟨C (c j - c a)⁻¹, -C (c j - c a)⁻¹, ?_⟩
          have : C (c j - c a)⁻¹ * (X - C (c a)) + (-C (c j - c a)⁻¹) * (X - C (c j)) =
              C ((c j - c a)⁻¹ * (c j - c a)) := by simp only [map_mul, map_sub]; ring
          rw [this, inv_mul_cancel₀ hd_ne, map_one]
        exact hcop.mul_dvd ha_dvd (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))
    exact hind S fun j hj => hqQ_root j (hΨ_S j hj)
  have hqQ_deg : S.card ≤ qQ.natDegree := by
    have hle := Polynomial.natDegree_le_of_dvd hS_dvd hqQ_map_ne
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _),
      Polynomial.natDegree_map_eq_of_injective hφ_inj] at hle
    simpa using hle
  have hqQ_sq_dvd : qQ ^ 2 ∣ Ψ.comp fQ := by
    refine dvd_of_map_dvd_Q_R (pow_ne_zero 2 hqQ_ne) ?_
    rw [Polynomial.map_pow, Polynomial.map_comp, hfQ_map]
    classical
    set T : Finset (Fin (k - 1)) := Finset.univ.filter (fun j => (qQ.map φ).eval (c j) = 0)
    have hq_dvd_T : qQ.map φ ∣ ∏ j ∈ T, (X - C (c j)) := by
      have hq_dvd_p : qQ.map φ ∣ ∏ j : Fin (k - 1), (X - C (c j)) := by
        rcases EuclideanDomain.gcd_dvd_left pQ (Ψ.comp fQ) with ⟨w, hw⟩
        exact ⟨w.map φ, by rw [← hpQ_map, hw, Polynomial.map_mul]⟩
      have hsplit : (Finset.univ : Finset (Fin (k - 1))) = T ∪ (Finset.univ \ T) := by
        ext j; by_cases hj : j ∈ T <;> simp [hj]
      rw [hsplit, Finset.prod_union Finset.disjoint_sdiff] at hq_dvd_p
      have hcop_rest : IsCoprime (qQ.map φ) (∏ j ∈ Finset.univ \ T, (X - C (c j))) := by
        refine IsCoprime.prod_right fun j hj => ?_
        have hnotT : j ∉ T := (Finset.mem_sdiff.mp hj).2
        have hval_ne : (qQ.map φ).eval (c j) ≠ 0 := fun h0 => hnotT (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h0⟩)
        have hnot_dvd : ¬ (X - C (c j)) ∣ qQ.map φ := fun h => hval_ne (Polynomial.dvd_iff_isRoot.mp h)
        exact ((Polynomial.irreducible_X_sub_C (c j)).coprime_iff_not_dvd.mpr hnot_dvd).symm
      exact hcop_rest.dvd_of_dvd_mul_right hq_dvd_p
    have hT_sq_dvd : (∏ j ∈ T, (X - C (c j))) ^ 2 ∣ (Ψ.map φ).comp fR := by
      rw [← Finset.prod_pow]
      have hind : ∀ s : Finset (Fin (k - 1)), (∀ j ∈ s, (qQ.map φ).eval (c j) = 0) →
          (∏ j ∈ s, (X - C (c j)) ^ 2) ∣ (Ψ.map φ).comp fR := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a u hau ih =>
          rw [Finset.prod_insert hau]
          have ha_q0 : (qQ.map φ).eval (c a) = 0 := hs a (Finset.mem_insert_self a u)
          have ha_Ψ0 : (Ψ.map φ).eval (fR.eval (c a)) = 0 := by
            rcases EuclideanDomain.gcd_dvd_right pQ (Ψ.comp fQ) with ⟨w, hw⟩
            have hm := congrArg (fun P => (P.map φ).eval (c a)) hw
            simp only [Polynomial.map_comp, hfQ_map, Polynomial.map_mul, eval_mul,
              Polynomial.eval_comp] at hm
            change (Ψ.map φ).eval (fR.eval (c a)) = (qQ.map φ).eval (c a) * (w.map φ).eval (c a) at hm
            rw [ha_q0, zero_mul] at hm
            exact hm
          have ha_dvd : (X - C (c a)) ^ 2 ∣ (Ψ.map φ).comp fR := by
            have h1 : (X - C (c a)) ^ 2 ∣ (fR - C (fR.eval (c a))) :=
              double_root_dvd_of_deriv_eq_zero rfl (hc_deriv a)
            rcases Polynomial.dvd_iff_isRoot.mpr ha_Ψ0 with ⟨w, hw⟩
            exact dvd_trans h1 ⟨w.comp fR, by
              rw [hw, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]⟩
          have hcop : IsCoprime ((X - C (c a)) ^ 2) (∏ j ∈ u, (X - C (c j)) ^ 2) := by
            refine IsCoprime.prod_right fun j hj => ?_
            have hd_ne : c j - c a ≠ 0 := sub_ne_zero.mpr fun h => hau (hc_inj h.symm ▸ hj)
            have hlin : IsCoprime (X - C (c a)) (X - C (c j)) := by
              refine ⟨C (c j - c a)⁻¹, -C (c j - c a)⁻¹, ?_⟩
              have : C (c j - c a)⁻¹ * (X - C (c a)) + (-C (c j - c a)⁻¹) * (X - C (c j)) =
                  C ((c j - c a)⁻¹ * (c j - c a)) := by simp only [map_mul, map_sub]; ring
              rw [this, inv_mul_cancel₀ hd_ne, map_one]
            exact hlin.pow_left.pow_right
          exact hcop.mul_dvd ha_dvd (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))
      exact hind T fun j hj => (Finset.mem_filter.mp hj).2
    exact dvd_trans (pow_dvd_pow_of_dvd hq_dvd_T 2) hT_sq_dvd
  exact ⟨hqQ_ne, hqQ_deg, hqQ_sq_dvd⟩

/-- Helper: given squarefree `A, B ∈ ℚ[T]`, `A` and `B / gcd A B` are coprime and their product is squarefree. -/
private lemma squarefree_mul_div_gcd {A B : Polynomial ℚ}
    (hA : Squarefree A) (hB : Squarefree B) (hB_ne : B ≠ 0) :
    Squarefree (A * (B / EuclideanDomain.gcd A B)) := by
  set Δ := EuclideanDomain.gcd A B
  have hΔ_ne : Δ ≠ 0 := fun h0 => hB_ne (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right A B))
  set Ψ := B / Δ
  have hΔΨ : Δ * Ψ = B := EuclideanDomain.mul_div_cancel' hΔ_ne (EuclideanDomain.gcd_dvd_right A B)
  have hΔA : Δ * (A / Δ) = A := EuclideanDomain.mul_div_cancel' hΔ_ne (EuclideanDomain.gcd_dvd_left A B)
  have hcop_ΔΨ : IsCoprime Δ Ψ := by
    set G := EuclideanDomain.gcd Δ Ψ
    have hG_unit : IsUnit G := by
      have hG_sq : G * G ∣ B := by
        rw [← hΔΨ]
        exact mul_dvd_mul (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
      exact hB G hG_sq
    rcases hG_unit with ⟨u, hu⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab Δ Ψ
    refine ⟨↑u⁻¹ * EuclideanDomain.gcdA Δ Ψ, ↑u⁻¹ * EuclideanDomain.gcdB Δ Ψ, ?_⟩
    have h1 : (↑u⁻¹ : Polynomial ℚ) * G = 1 := by rw [← hu]; exact u.inv_mul
    calc
      ↑u⁻¹ * EuclideanDomain.gcdA Δ Ψ * Δ + ↑u⁻¹ * EuclideanDomain.gcdB Δ Ψ * Ψ
          = ↑u⁻¹ * (Δ * EuclideanDomain.gcdA Δ Ψ + Ψ * EuclideanDomain.gcdB Δ Ψ) := by ring
      _ = ↑u⁻¹ * G := by rw [← hbez]
      _ = 1 := h1
  have hcop_quot : IsCoprime (A / Δ) Ψ := by
    have hbez := EuclideanDomain.gcd_eq_gcd_ab A B
    refine ⟨EuclideanDomain.gcdA A B, EuclideanDomain.gcdB A B, ?_⟩
    apply mul_left_cancel₀ hΔ_ne
    calc
      Δ * (EuclideanDomain.gcdA A B * (A / Δ) + EuclideanDomain.gcdB A B * Ψ)
          = (Δ * (A / Δ)) * EuclideanDomain.gcdA A B + (Δ * Ψ) * EuclideanDomain.gcdB A B := by ring
      _ = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B := by rw [hΔA, hΔΨ]
      _ = Δ := hbez.symm
      _ = Δ * 1 := (mul_one Δ).symm
  have hcop_AΨ : IsCoprime A Ψ := by rw [← hΔA]; exact hcop_ΔΨ.mul_left hcop_quot
  have hΨ_sqf : Squarefree Ψ := by rw [← hΔΨ] at hB; exact hB.of_mul_right
  exact squarefree_mul_iff.mpr ⟨hcop_AΨ.isRelPrime, hA, hΨ_sqf⟩

/-- Helper: `blockProd r m = (risingBlockPoly ℚ m).eval r` in `ℚ`. -/
private lemma blockProd_eq_risingBlockPoly_eval (r m : ℕ) :
    (blockProd r m : ℚ) = (risingBlockPoly ℚ m).eval (r : ℚ) := by
  rw [risingBlockPoly_eval]
  unfold blockProd
  push_cast
  refine Finset.prod_bij (fun i _ => i - r) ?_ ?_ ?_ ?_
  · intro i hi; have := Finset.mem_Icc.mp hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i₁ hi₁ i₂ hi₂ heq; have := Finset.mem_Icc.mp hi₁; have := Finset.mem_Icc.mp hi₂; omega
  · intro j hj; have := Finset.mem_Icc.mp hj
    exact ⟨r + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi
    have := Finset.mem_Icc.mp hi
    have : ((i - r : ℕ) : ℚ) = (i : ℚ) - (r : ℚ) := Nat.cast_sub (by omega)
    rw [this]; ring

set_option maxHeartbeats 600000 in
/-- **Theorem 12.11 (100% Unconditional Algebra — Cross-Length Critical-Value Polynomial
Factorization in `ℤ[X]` with Unified Positive Degree Surplus for ALL `k > ℓ ≥ 3` and `A, B ≥ 1`)**:
For EVERY `k > ℓ ≥ 3` and EVERY `A, B ≥ 1`, there exist a squarefree integer polynomial `gZ ∈ ℤ[T]`
of degree `d ≥ 2`, integer polynomials `pZ, qZ, h1Z, h2Z ∈ ℤ[X]`, and positive integers `L₁, L₂ ≥ 1`
satisfying:
1. **Strict Unified Degree Surplus:**
   `l * (pZ.natDegree + h1Z.natDegree) + k * (qZ.natDegree + h2Z.natDegree) + k * l + 1 ≤ k * l * gZ.natDegree`,
2. **Exact Evaluation Factorization:** for ALL `n, m : ℕ` with `B * blockProd m l = A * blockProd n k`:
   `(L₁ : ℤ) * gZ.eval (blockProd n k : ℤ) = (L₂ : ℤ) * (pZ.eval n)^2 * h1Z.eval n * (qZ.eval m)^2 * h2Z.eval m`! -/
theorem cross_length_critical_value_factorization {k l A B : ℕ}
    (hl : 3 ≤ l) (hkl : l < k) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    ∃ (gZ pZ qZ h1Z h2Z : Polynomial ℤ) (L₁ L₂ : ℕ),
      2 ≤ gZ.natDegree ∧
      Squarefree (gZ.map (Int.castRingHom ℚ)) ∧
      1 ≤ L₁ ∧ 1 ≤ L₂ ∧
      l * (pZ.natDegree + h1Z.natDegree) + k * (qZ.natDegree + h2Z.natDegree) + k * l + 1 ≤
        k * l * gZ.natDegree ∧
      ∀ n m : ℕ, B * blockProd m l = A * blockProd n k →
        (L₁ : ℤ) * gZ.eval (blockProd n k : ℤ) =
          (L₂ : ℤ) * (pZ.eval (n : ℤ)) ^ 2 * h1Z.eval (n : ℤ) *
            (qZ.eval (m : ℤ)) ^ 2 * h2Z.eval (m : ℤ) := by
  let φ : ℚ →+* ℝ := Rat.castHom ℝ
  have hφ_inj : Function.Injective φ := Rat.cast_injective
  set RQ : ℚ := (A : ℚ) / (B : ℚ)
  have hRQ_pos : (0 : ℚ) < RQ := by dsimp only [RQ]; positivity
  have hRQ_ne : RQ ≠ 0 := hRQ_pos.ne'
  set R : ℝ := φ RQ
  have hR_eq : R = (A : ℝ) / (B : ℝ) := by dsimp only [R, RQ, φ]; simp
  have hR_pos : 0 < R := by rw [hR_eq]; positivity
  obtain ⟨ck, cl, hck_inj, hcl_inj, hck_deriv, hcl_deriv, _, _, hfk'_eq, hfl'_eq, hdich⟩ :=
    cross_length_critical_overlap_dichotomy hl hkl hR_pos
  obtain ⟨pkQ, Φk, hpkQ_map, _, hpkQ_deg, hpkQ_ne, hΦk_ne, _, hΦk_sqf, hΦk_deg1,
    hΦk_eval, hΦk_root, hpkQ_sq⟩ := exists_crit_radPoly (by omega : 3 ≤ k) hck_inj hck_deriv hfk'_eq
  obtain ⟨plQ, Φl, hplQ_map, _, hplQ_deg, hplQ_ne, hΦl_ne, hΦl_cop, hΦl_sqf, hΦl_deg1,
    hΦl_eval, hΦl_root, hplQ_sq⟩ := exists_crit_radPoly hl hcl_inj hcl_deriv hfl'_eq
  set fkQ := risingBlockPoly ℚ k
  set flQ := risingBlockPoly ℚ l
  set fkR := risingBlockPoly ℝ k
  set flR := risingBlockPoly ℝ l
  have hfkQ_deg : fkQ.natDegree = k := risingBlockPoly_natDegree ℚ k
  have hflQ_deg : flQ.natDegree = l := risingBlockPoly_natDegree ℚ l
  set ΦlR : Polynomial ℚ := Φl.comp (C RQ * X)
  have hlin_deg : (C RQ * X : Polynomial ℚ).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul hRQ_ne, Polynomial.natDegree_X]
  have hlin_inv_deg : (C RQ⁻¹ * X : Polynomial ℚ).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hRQ_ne), Polynomial.natDegree_X]
  have hΦlR_deg : ΦlR.natDegree = Φl.natDegree := by
    dsimp only [ΦlR]; rw [Polynomial.natDegree_comp, hlin_deg, mul_one]
  have hΦlR_ne : ΦlR ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hΦlR_deg; omega
  have hΦlR_sqf : Squarefree ΦlR := by
    refine squarefree_of_isCoprime_deriv ?_
    have hderiv : ΦlR.derivative = C RQ * (Φl.derivative.comp (C RQ * X)) := by
      dsimp only [ΦlR]
      rw [Polynomial.derivative_comp, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul, zero_add, Polynomial.derivative_X, mul_one, mul_comm]
    rcases hΦl_cop with ⟨u, v, huv⟩
    refine ⟨u.comp (C RQ * X), C RQ⁻¹ * v.comp (C RQ * X), ?_⟩
    rw [hderiv]
    have hc := congrArg (fun P => P.comp (C RQ * X)) huv
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.one_comp] at hc
    calc
      u.comp (C RQ * X) * Φl.comp (C RQ * X) +
          C RQ⁻¹ * v.comp (C RQ * X) * (C RQ * Φl.derivative.comp (C RQ * X))
          = u.comp (C RQ * X) * Φl.comp (C RQ * X) +
              C (RQ⁻¹ * RQ) * (v.comp (C RQ * X) * Φl.derivative.comp (C RQ * X)) := by rw [map_mul]; ring
      _ = u.comp (C RQ * X) * Φl.comp (C RQ * X) +
            v.comp (C RQ * X) * Φl.derivative.comp (C RQ * X) := by rw [inv_mul_cancel₀ hRQ_ne, map_one, one_mul]
      _ = 1 := hc
  -- First produce the rational factorization `(gQ, pQ, qQ, h1Q, h2Q)` from the two branches of `hdich`!
  have hQ_exists : ∃ (gQ pQ qQ h1Q h2Q : Polynomial ℚ),
      2 ≤ gQ.natDegree ∧ Squarefree gQ ∧
      l * (pQ.natDegree + h1Q.natDegree) + k * (qQ.natDegree + h2Q.natDegree) + k * l + 1 ≤
        k * l * gQ.natDegree ∧
      ∀ n m : ℕ, B * blockProd m l = A * blockProd n k →
        gQ.eval (blockProd n k : ℚ) =
          (pQ.eval (n : ℚ)) ^ 2 * h1Q.eval (n : ℚ) *
            (qQ.eval (m : ℚ)) ^ 2 * h2Q.eval (m : ℚ) := by
    have hRQ_block : ∀ n m : ℕ, B * blockProd m l = A * blockProd n k →
        RQ * fkQ.eval (n : ℚ) = flQ.eval (m : ℚ) := by
      intro n m hnm
      rw [← blockProd_eq_risingBlockPoly_eval n k, ← blockProd_eq_risingBlockPoly_eval m l]
      dsimp only [RQ]
      have hB_ne : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [div_mul_eq_mul_div, div_eq_iff hB_ne]
      have hcast : ((B * blockProd m l : ℕ) : ℚ) = ((A * blockProd n k : ℕ) : ℚ) := by exact_mod_cast hnm
      push_cast at hcast; linarith
    set Δ : Polynomial ℚ := EuclideanDomain.gcd Φk ΦlR
    have hΔ_ne : Δ ≠ 0 := fun h0 => hΦk_ne (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left Φk ΦlR))
    have hgcd_pos : 1 ≤ Nat.gcd k l := Nat.gcd_pos_of_pos_left l (by omega)
    classical
    rcases hdich with ⟨hUl1, hUl_ineq⟩ | ⟨hUk1, hUk_ineq⟩
    · -- Branch 1: `gQ = Φk * (ΦlR / Δ)`!
      set Ul := Finset.univ.filter (fun j : Fin (l - 1) =>
        ∀ i : Fin (k - 1), flR.eval (cl j) ≠ R * fkR.eval (ck i))
      set ΨlR : Polynomial ℚ := ΦlR / Δ
      have hΔΨlR : Δ * ΨlR = ΦlR := EuclideanDomain.mul_div_cancel' hΔ_ne (EuclideanDomain.gcd_dvd_right Φk ΦlR)
      have hΨlR_ne : ΨlR ≠ 0 := fun h0 => hΦlR_ne (by rw [← hΔΨlR, h0, mul_zero])
      set gQ : Polynomial ℚ := Φk * ΨlR
      have hgQ_sqf : Squarefree gQ := squarefree_mul_div_gcd hΦk_sqf hΦlR_sqf hΦlR_ne
      set Ψl : Polynomial ℚ := ΨlR.comp (C RQ⁻¹ * X)
      have hΨl_comp_back : Ψl.comp (C RQ * X) = ΨlR := by
        dsimp only [Ψl]
        rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
          ← mul_assoc, ← map_mul, inv_mul_cancel₀ hRQ_ne, map_one, one_mul, Polynomial.comp_X]
      have hΨl_deg : Ψl.natDegree = ΨlR.natDegree := by
        dsimp only [Ψl]; rw [Polynomial.natDegree_comp, hlin_inv_deg, mul_one]
      have hΨl_Ul : ∀ j ∈ Ul, (Ψl.map φ).eval (flR.eval (cl j)) = 0 := by
        intro j hj
        have hΦlR0 : (ΦlR.map φ).eval (R⁻¹ * flR.eval (cl j)) = 0 := by
          dsimp only [ΦlR]
          rw [Polynomial.map_comp, Polynomial.eval_comp, Polynomial.map_mul, Polynomial.map_C,
            Polynomial.map_X, eval_mul, eval_C, eval_X]
          change (Φl.map φ).eval (R * (R⁻¹ * flR.eval (cl j))) = 0
          rw [← mul_assoc, mul_inv_cancel₀ hR_pos.ne', one_mul]
          exact hΦl_eval j
        have hΔ_ne0 : (Δ.map φ).eval (R⁻¹ * flR.eval (cl j)) ≠ 0 := by
          intro hΔ0
          rcases EuclideanDomain.gcd_dvd_left Φk ΦlR with ⟨w, hw⟩
          have hΦk0 : (Φk.map φ).eval (R⁻¹ * flR.eval (cl j)) = 0 := by
            rw [hw, Polynomial.map_mul, eval_mul, hΔ0, zero_mul]
          obtain ⟨i, hi⟩ := hΦk_root _ hΦk0
          apply (Finset.mem_filter.mp hj).2 i
          have h1 := congrArg (fun t => R * t) hi
          rw [← mul_assoc, mul_inv_cancel₀ hR_pos.ne', one_mul] at h1
          exact h1.symm
        have hmul0 : (Δ.map φ).eval (R⁻¹ * flR.eval (cl j)) *
            (ΨlR.map φ).eval (R⁻¹ * flR.eval (cl j)) = 0 := by
          rw [← eval_mul, ← Polynomial.map_mul, hΔΨlR, hΦlR0]
        have hΨlR0 : (ΨlR.map φ).eval (R⁻¹ * flR.eval (cl j)) = 0 :=
          (mul_eq_zero.mp hmul0).resolve_left hΔ_ne0
        dsimp only [Ψl]
        rw [Polynomial.map_comp, Polynomial.eval_comp, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_X, eval_mul, eval_C, eval_X]
        have hinv : φ RQ⁻¹ = R⁻¹ := by dsimp only [R]; rw [map_inv₀]
        rwa [hinv]
      have hΨlR_deg1 : 1 ≤ ΨlR.natDegree := by
        obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < Ul.card)
        have hroot : (X - C (flR.eval (cl j₀))) ∣ Ψl.map φ :=
          Polynomial.dvd_iff_isRoot.mpr (hΨl_Ul j₀ hj₀)
        have hΨl_ne : Ψl ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hΨl_deg; exact hΨlR_ne (by
          -- Wait: directly get `Ψl ≠ 0` from `Ψl.comp (C RQ * X) = ΨlR`!
          rw [← hΨl_comp_back, h0, Polynomial.zero_comp])
        have hΨl_map_ne : Ψl.map φ ≠ 0 := fun h => hΨl_ne (Polynomial.map_injective φ hφ_inj (by simpa using h))
        have hle := Polynomial.natDegree_le_of_dvd hroot hΨl_map_ne
        rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_map_eq_of_injective hφ_inj, hΨl_deg] at hle
        exact hle
      have hgQ_deg : gQ.natDegree = Φk.natDegree + ΨlR.natDegree :=
        Polynomial.natDegree_mul hΦk_ne hΨlR_ne
      obtain ⟨h1Q, hh1Q⟩ := hpkQ_sq
      obtain ⟨hqQ_ne, hqQ_deg, hqQ_sq⟩ :=
        gcd_sq_dvd_comp_risingBlockPoly hl hcl_inj hcl_deriv hplQ_ne hplQ_map hΨl_Ul
      set qQ := EuclideanDomain.gcd plQ (Ψl.comp flQ)
      obtain ⟨h2Q, hh2Q⟩ := hqQ_sq
      have hh1Q_deg : 2 * (k - 1) + h1Q.natDegree ≤ k * Φk.natDegree := by
        by_cases h0 : h1Q = 0
        · exfalso
          have hne : Φk.comp fkQ ≠ 0 := by
            intro hc0; have hd := congrArg Polynomial.natDegree hc0
            rw [Polynomial.natDegree_comp, hfkQ_deg, Polynomial.natDegree_zero] at hd
            have : 1 ≤ Φk.natDegree * k := Nat.mul_pos hΦk_deg1 (by omega); omega
          rw [h0, mul_zero] at hh1Q; exact hne hh1Q
        · have hm := Polynomial.natDegree_mul (pow_ne_zero 2 hpkQ_ne) h0
          rw [← hh1Q, Polynomial.natDegree_comp, hfkQ_deg, Polynomial.natDegree_pow, hpkQ_deg,
            Nat.mul_comm Φk.natDegree k] at hm; omega
      have hh2Q_deg : 2 * qQ.natDegree + h2Q.natDegree ≤ l * ΨlR.natDegree := by
        by_cases h0 : h2Q = 0
        · exfalso
          have hne : Ψl.comp flQ ≠ 0 := by
            intro hc0; have hd := congrArg Polynomial.natDegree hc0
            rw [Polynomial.natDegree_comp, hflQ_deg, Polynomial.natDegree_zero, hΨl_deg] at hd
            have : 1 ≤ ΨlR.natDegree * l := Nat.mul_pos hΨlR_deg1 (by omega); omega
          rw [h0, mul_zero] at hh2Q; exact hne hh2Q
        · have hm := Polynomial.natDegree_mul (pow_ne_zero 2 hqQ_ne) h0
          rw [← hh2Q, Polynomial.natDegree_comp, hflQ_deg, Polynomial.natDegree_pow, hΨl_deg,
            Nat.mul_comm ΨlR.natDegree l] at hm; omega
      refine ⟨gQ, pkQ, qQ, h1Q, h2Q, by omega, hgQ_sqf, ?_, ?_⟩
      · rw [hgQ_deg, hpkQ_deg]
        have hk_qQ : l + 1 ≤ k * qQ.natDegree := by
          have : k * Ul.card ≤ k * qQ.natDegree := Nat.mul_le_mul_left k hqQ_deg
          omega
        have hk_sub : (k - 1) + 1 = k := by omega
        nlinarith
      · intro n m hnm
        dsimp only [gQ]
        rw [eval_mul, blockProd_eq_risingBlockPoly_eval n k]
        have h1 : Φk.eval (fkQ.eval (n : ℚ)) = (pkQ.eval (n : ℚ)) ^ 2 * h1Q.eval (n : ℚ) := by
          rw [← Polynomial.eval_comp, hh1Q, eval_mul, eval_pow]
        have h2 : ΨlR.eval (fkQ.eval (n : ℚ)) = (qQ.eval (m : ℚ)) ^ 2 * h2Q.eval (m : ℚ) := by
          rw [← hΨl_comp_back, Polynomial.eval_comp, eval_mul, eval_C, eval_X,
            hRQ_block n m hnm, ← Polynomial.eval_comp, hh2Q, eval_mul, eval_pow]
        rw [h1, h2]; ring
    · -- Branch 2: `gQ = ΦlR * (Φk / Δ)`!
      set Uk := Finset.univ.filter (fun i : Fin (k - 1) =>
        ∀ j : Fin (l - 1), R * fkR.eval (ck i) ≠ flR.eval (cl j))
      set Δ' : Polynomial ℚ := EuclideanDomain.gcd ΦlR Φk
      have hΔ'_ne : Δ' ≠ 0 := fun h0 => hΦk_ne (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right ΦlR Φk))
      set Ψk : Polynomial ℚ := Φk / Δ'
      have hΔΨk : Δ' * Ψk = Φk := EuclideanDomain.mul_div_cancel' hΔ'_ne (EuclideanDomain.gcd_dvd_right ΦlR Φk)
      have hΨk_ne : Ψk ≠ 0 := fun h0 => hΦk_ne (by rw [← hΔΨk, h0, mul_zero])
      set gQ : Polynomial ℚ := ΦlR * Ψk
      have hgQ_sqf : Squarefree gQ := squarefree_mul_div_gcd hΦlR_sqf hΦk_sqf hΦk_ne
      have hΨk_Uk : ∀ i ∈ Uk, (Ψk.map φ).eval (fkR.eval (ck i)) = 0 := by
        intro i hi
        have hΦk0 : (Φk.map φ).eval (fkR.eval (ck i)) = 0 := hΦk_eval i
        have hΔ'_ne0 : (Δ'.map φ).eval (fkR.eval (ck i)) ≠ 0 := by
          intro hΔ0
          rcases EuclideanDomain.gcd_dvd_left ΦlR Φk with ⟨w, hw⟩
          have hΦlR0 : (ΦlR.map φ).eval (fkR.eval (ck i)) = 0 := by
            rw [hw, Polynomial.map_mul, eval_mul, hΔ0, zero_mul]
          have hΦl0 : (Φl.map φ).eval (R * fkR.eval (ck i)) = 0 := by
            dsimp only [ΦlR] at hΦlR0
            rw [Polynomial.map_comp, Polynomial.eval_comp, Polynomial.map_mul, Polynomial.map_C,
              Polynomial.map_X, eval_mul, eval_C, eval_X] at hΦlR0
            exact hΦlR0
          obtain ⟨j, hj⟩ := hΦl_root _ hΦl0
          exact (Finset.mem_filter.mp hi).2 j hj.symm
        have hmul0 : (Δ'.map φ).eval (fkR.eval (ck i)) * (Ψk.map φ).eval (fkR.eval (ck i)) = 0 := by
          rw [← eval_mul, ← Polynomial.map_mul, hΔΨk, hΦk0]
        exact (mul_eq_zero.mp hmul0).resolve_left hΔ'_ne0
      have hΨk_deg1 : 1 ≤ Ψk.natDegree := by
        obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < Uk.card)
        have hroot : (X - C (fkR.eval (ck i₀))) ∣ Ψk.map φ :=
          Polynomial.dvd_iff_isRoot.mpr (hΨk_Uk i₀ hi₀)
        have hΨk_map_ne : Ψk.map φ ≠ 0 := fun h => hΨk_ne (Polynomial.map_injective φ hφ_inj (by simpa using h))
        have hle := Polynomial.natDegree_le_of_dvd hroot hΨk_map_ne
        rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_map_eq_of_injective hφ_inj] at hle
        exact hle
      have hgQ_deg : gQ.natDegree = Φl.natDegree + Ψk.natDegree := by
        dsimp only [gQ]; rw [Polynomial.natDegree_mul hΦlR_ne hΨk_ne, hΦlR_deg]
      obtain ⟨hpQ_ne, hpQ_deg, hpQ_sq⟩ :=
        gcd_sq_dvd_comp_risingBlockPoly (by omega : 3 ≤ k) hck_inj hck_deriv hpkQ_ne hpkQ_map hΨk_Uk
      set pQ := EuclideanDomain.gcd pkQ (Ψk.comp fkQ)
      obtain ⟨h1Q, hh1Q⟩ := hpQ_sq
      obtain ⟨h2Q, hh2Q⟩ := hplQ_sq
      have hh1Q_deg : 2 * pQ.natDegree + h1Q.natDegree ≤ k * Ψk.natDegree := by
        by_cases h0 : h1Q = 0
        · exfalso
          have hne : Ψk.comp fkQ ≠ 0 := by
            intro hc0; have hd := congrArg Polynomial.natDegree hc0
            rw [Polynomial.natDegree_comp, hfkQ_deg, Polynomial.natDegree_zero] at hd
            have : 1 ≤ Ψk.natDegree * k := Nat.mul_pos hΨk_deg1 (by omega); omega
          rw [h0, mul_zero] at hh1Q; exact hne hh1Q
        · have hm := Polynomial.natDegree_mul (pow_ne_zero 2 hpQ_ne) h0
          rw [← hh1Q, Polynomial.natDegree_comp, hfkQ_deg, Polynomial.natDegree_pow,
            Nat.mul_comm Ψk.natDegree k] at hm; omega
      have hh2Q_deg : 2 * (l - 1) + h2Q.natDegree ≤ l * Φl.natDegree := by
        by_cases h0 : h2Q = 0
        · exfalso
          have hne : Φl.comp flQ ≠ 0 := by
            intro hc0; have hd := congrArg Polynomial.natDegree hc0
            rw [Polynomial.natDegree_comp, hflQ_deg, Polynomial.natDegree_zero] at hd
            have : 1 ≤ Φl.natDegree * l := Nat.mul_pos hΦl_deg1 (by omega); omega
          rw [h0, mul_zero] at hh2Q; exact hne hh2Q
        · have hm := Polynomial.natDegree_mul (pow_ne_zero 2 hplQ_ne) h0
          rw [← hh2Q, Polynomial.natDegree_comp, hflQ_deg, Polynomial.natDegree_pow, hplQ_deg,
            Nat.mul_comm Φl.natDegree l] at hm; omega
      refine ⟨gQ, pQ, plQ, h1Q, h2Q, by omega, hgQ_sqf, ?_, ?_⟩
      · rw [hgQ_deg, hplQ_deg]
        have hl_pQ : k + 1 ≤ l * pQ.natDegree := by
          have : l * Uk.card ≤ l * pQ.natDegree := Nat.mul_le_mul_left l hpQ_deg
          omega
        have hl_sub : (l - 1) + 1 = l := by omega
        nlinarith
      · intro n m hnm
        dsimp only [gQ]
        rw [eval_mul, blockProd_eq_risingBlockPoly_eval n k]
        have h1 : Ψk.eval (fkQ.eval (n : ℚ)) = (pQ.eval (n : ℚ)) ^ 2 * h1Q.eval (n : ℚ) := by
          rw [← Polynomial.eval_comp, hh1Q, eval_mul, eval_pow]
        have h2 : ΦlR.eval (fkQ.eval (n : ℚ)) = (plQ.eval (m : ℚ)) ^ 2 * h2Q.eval (m : ℚ) := by
          dsimp only [ΦlR]
          rw [Polynomial.eval_comp, eval_mul, eval_C, eval_X, hRQ_block n m hnm,
            ← Polynomial.eval_comp, hh2Q, eval_mul, eval_pow]
        rw [h1, h2]; ring
  -- Clear denominators to `ℤ[X]`!
  obtain ⟨gQ, pQ, qQ, h1Q, h2Q, hgQ_deg2, hgQ_sqf, hdeg_ledger_Q, hgQ_eval⟩ := hQ_exists
  obtain ⟨Lg, gZ, hLg_pos, hgZ_map⟩ := exists_int_clear_denom gQ
  obtain ⟨Lp, pZ, hLp_pos, hpZ_map⟩ := exists_int_clear_denom pQ
  obtain ⟨Lq, qZ, hLq_pos, hqZ_map⟩ := exists_int_clear_denom qQ
  obtain ⟨Lh1, h1Z, hLh1_pos, hh1Z_map⟩ := exists_int_clear_denom h1Q
  obtain ⟨Lh2, h2Z, hLh2_pos, hh2Z_map⟩ := exists_int_clear_denom h2Q
  have hdeg_clear : ∀ (PZ : Polynomial ℤ) (PQ : Polynomial ℚ) (L : ℕ), 1 ≤ L →
      PZ.map (Int.castRingHom ℚ) = C (L : ℚ) * PQ → PZ.natDegree = PQ.natDegree := by
    intro PZ PQ L hL hmap
    have hL_ne : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 := congrArg Polynomial.natDegree hmap
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
      Polynomial.natDegree_C_mul hL_ne] at h1
    exact h1
  have hgZ_deg : gZ.natDegree = gQ.natDegree := hdeg_clear gZ gQ Lg hLg_pos hgZ_map
  have hpZ_deg : pZ.natDegree = pQ.natDegree := hdeg_clear pZ pQ Lp hLp_pos hpZ_map
  have hqZ_deg : qZ.natDegree = qQ.natDegree := hdeg_clear qZ qQ Lq hLq_pos hqZ_map
  have hh1Z_deg : h1Z.natDegree = h1Q.natDegree := hdeg_clear h1Z h1Q Lh1 hLh1_pos hh1Z_map
  have hh2Z_deg : h2Z.natDegree = h2Q.natDegree := hdeg_clear h2Z h2Q Lh2 hLh2_pos hh2Z_map
  have hgZ_sqf : Squarefree (gZ.map (Int.castRingHom ℚ)) := by
    rw [hgZ_map]
    have hL_ne : (Lg : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hunit : IsUnit (C (Lg : ℚ) : Polynomial ℚ) :=
      Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hL_ne)
    have hcop : IsCoprime (C (Lg : ℚ) : Polynomial ℚ) gQ :=
      ⟨C (Lg : ℚ)⁻¹, 0, by rw [← map_mul, inv_mul_cancel₀ hL_ne, map_one, zero_mul, add_zero]⟩
    exact squarefree_mul_iff.mpr ⟨hcop.isRelPrime, hunit.squarefree, hgQ_sqf⟩
  set L₁ : ℕ := Lp ^ 2 * Lh1 * Lq ^ 2 * Lh2
  set L₂ : ℕ := Lg
  have hL₁_pos : 1 ≤ L₁ :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) 2) (by omega)) (pow_pos (by omega) 2)) (by omega)
  refine ⟨gZ, pZ, qZ, h1Z, h2Z, L₁, L₂, by omega, hgZ_sqf, hL₁_pos, hLg_pos, ?_, ?_⟩
  · rw [hgZ_deg, hpZ_deg, hqZ_deg, hh1Z_deg, hh2Z_deg]; exact hdeg_ledger_Q
  · intro n m hnm_eq
    apply Int.cast_injective (α := ℚ)
    push_cast
    have hZ_cast : ∀ (PZ : Polynomial ℤ) (PQ : Polynomial ℚ) (L : ℕ) (z : ℤ),
        PZ.map (Int.castRingHom ℚ) = C (L : ℚ) * PQ →
        ((PZ.eval z : ℤ) : ℚ) = (L : ℚ) * PQ.eval (z : ℚ) := by
      intro PZ PQ L z hmap
      have h := congrArg (Polynomial.eval (z : ℚ)) hmap
      rw [eval_mul, eval_C] at h
      have hl' : (PZ.map (Int.castRingHom ℚ)).eval (z : ℚ) = ((PZ.eval z : ℤ) : ℚ) := by
        rw [Polynomial.eval_map]
        have h2 := Polynomial.hom_eval₂ PZ (RingHom.id ℤ) (Int.castRingHom ℚ) z
        simp only [RingHom.comp_id, eq_intCast] at h2
        exact h2.symm
      rw [← hl', h]
    rw [hZ_cast gZ gQ Lg _ hgZ_map,
      hZ_cast pZ pQ Lp _ hpZ_map,
      hZ_cast h1Z h1Q Lh1 _ hh1Z_map,
      hZ_cast qZ qQ Lq _ hqZ_map,
      hZ_cast h2Z h2Q Lh2 _ hh2Z_map]
    simp only [Int.cast_natCast, L₁, L₂]
    push_cast
    rw [hgQ_eval n m hnm_eq]
    ring

/-- Helper: if `a ∣ b` with `0 < b`, then `radical a ≤ radical b`. -/
private lemma radical_le_of_dvd {a b : ℕ} (hab : a ∣ b) (hb : 0 < b) :
    radical a ≤ radical b := by
  have ha : 0 < a := Nat.pos_of_dvd_of_pos hab hb
  have hsub : a.primeFactors ⊆ b.primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, dvd_trans hp.2.1 hab, hb.ne'⟩
  unfold radical
  exact Nat.le_of_dvd (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    (Finset.prod_dvd_prod_of_subset _ _ _ hsub)

/-- **Theorem 12.12b (Conditional ONLY on `ATGTheoremB_Affine` — Effective Finiteness for
ALL `ℓ = 2` Cross-Length Ratio Equations `B * blockProd m 2 = A * blockProd n k`)**:
Conditional ONLY on `ATGTheoremB_Affine`, for EVERY `k ≥ 3` and EVERY `A, B ≥ 1` with
`¬ (k = 4 ∧ B = 4 * A)`, there are only **effectively finitely many** `(n, m) ∈ ℕ × ℕ`
satisfying `B * blockProd m 2 = A * blockProd n k`! -/
theorem cross_length_l2_ratio_finite_of_ATG (hB_aff : ATGTheoremB_Affine)
    {k A B : ℕ} (hk : 3 ≤ k) (hA : 1 ≤ A) (hB : 1 ≤ B) (hno4 : ¬ (k = 4 ∧ B = 4 * A)) :
    { p : ℕ × ℕ | B * blockProd p.2 2 = A * blockProd p.1 k }.Finite := by
  obtain ⟨uQ, vQ, hvQ_sqf, hvQ_deg3, hvQ_eq⟩ := cross_length_l2_squarefree_kernel_Q hk hA hB hno4
  obtain ⟨Lu, uZ, hLu_pos, huZ_map⟩ := exists_int_clear_denom uQ
  obtain ⟨Lv, vZ, hLv_pos, hvZ_map⟩ := exists_int_clear_denom vQ
  have hvZ_deg : vZ.natDegree = vQ.natDegree := by
    have hL_ne : (Lv : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 := congrArg Polynomial.natDegree hvZ_map
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
      Polynomial.natDegree_C_mul hL_ne] at h1
    exact h1
  set d := vZ.natDegree
  have hd3 : 3 ≤ d := by dsimp only [d]; omega
  have hvZ_sqf : Squarefree (vZ.map (Int.castRingHom ℚ)) := by
    rw [hvZ_map]
    have hL_ne : (Lv : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hunit : IsUnit (C (Lv : ℚ) : Polynomial ℚ) :=
      Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hL_ne)
    have hcop : IsCoprime (C (Lv : ℚ) : Polynomial ℚ) vQ :=
      ⟨C (Lv : ℚ)⁻¹, 0, by rw [← map_mul, inv_mul_cancel₀ hL_ne, map_one, zero_mul, add_zero]⟩
    exact squarefree_mul_iff.mpr ⟨hcop.isRelPrime, hunit.squarefree, hvQ_sqf⟩
  set L₁ : ℕ := Lu ^ 2 * Lv
  have hL₁_pos : 1 ≤ L₁ := Nat.mul_pos (pow_pos (by omega) 2) (by omega)
  -- For EVERY solution `(n, m)`, `L₁ * (B * (2 * m + 3)) ^ 2 = (uZ.eval n).natAbs ^ 2 * (vZ.eval n).natAbs`!
  have heval_nat : ∀ n m : ℕ, B * blockProd m 2 = A * blockProd n k →
      L₁ * (B * (2 * m + 3)) ^ 2 = (uZ.eval (n : ℤ)).natAbs ^ 2 * (vZ.eval (n : ℤ)).natAbs := by
    intro n m hnm
    have hZ_eq : (L₁ : ℤ) * ((B * (2 * m + 3) : ℕ) : ℤ) ^ 2 =
        (uZ.eval (n : ℤ)) ^ 2 * vZ.eval (n : ℤ) := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      have hZ_cast : ∀ (PZ : Polynomial ℤ) (PQ : Polynomial ℚ) (L : ℕ) (z : ℤ),
          PZ.map (Int.castRingHom ℚ) = C (L : ℚ) * PQ →
          ((PZ.eval z : ℤ) : ℚ) = (L : ℚ) * PQ.eval (z : ℚ) := by
        intro PZ PQ L z hmap
        have h := congrArg (Polynomial.eval (z : ℚ)) hmap
        rw [eval_mul, eval_C] at h
        have hl' : (PZ.map (Int.castRingHom ℚ)).eval (z : ℚ) = ((PZ.eval z : ℤ) : ℚ) := by
          rw [Polynomial.eval_map]
          have h2 := Polynomial.hom_eval₂ PZ (RingHom.id ℤ) (Int.castRingHom ℚ) z
          simp only [RingHom.comp_id, eq_intCast] at h2
          exact h2.symm
        rw [← hl', h]
      rw [hZ_cast uZ uQ Lu _ huZ_map, hZ_cast vZ vQ Lv _ hvZ_map]
      have hev := congrArg (Polynomial.eval (n : ℚ)) hvQ_eq
      simp only [eval_add, eval_mul, eval_C, eval_pow] at hev
      rw [← blockProd_eq_risingBlockPoly_eval n k] at hev
      have hquad : ((B * (2 * m + 3) : ℕ) : ℚ) ^ 2 =
          4 * (A : ℚ) * (B : ℚ) * (blockProd n k : ℚ) + (B : ℚ) ^ 2 := by
        have hbp2 : blockProd m 2 = (m + 1) * (m + 2) := by
          unfold blockProd
          have : Finset.Icc (m + 1) (m + 2) = {m + 1, m + 2} := by
            ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
          rw [this, Finset.prod_insert (by simp), Finset.prod_singleton]
        have hcast : ((B * blockProd m 2 : ℕ) : ℚ) = ((A * blockProd n k : ℕ) : ℚ) := by exact_mod_cast hnm
        rw [hbp2] at hcast
        push_cast at hcast ⊢
        linear_combination 4 * (B : ℚ) * hcast
      simp only [L₁]; push_cast at hquad ⊢
      rw [hquad, hev]; ring
    have hna := congrArg Int.natAbs hZ_eq
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hna
    exact hna
  -- Key 5-line parity lemma: `(radical (vZ.eval n).natAbs) ^ 2 ≤ L₁ * (vZ.eval n).natAbs`!
  have hrad_sq : ∀ n m : ℕ, B * blockProd m 2 = A * blockProd n k →
      vZ.eval (n : ℤ) ≠ 0 ∧ (intRadical (vZ.eval (n : ℤ))) ^ 2 ≤ L₁ * (vZ.eval (n : ℤ)).natAbs := by
    intro n m hnm
    have hnat := heval_nat n m hnm
    set u := (uZ.eval (n : ℤ)).natAbs
    set v := (vZ.eval (n : ℤ)).natAbs
    have hlhs_pos : 0 < L₁ * (B * (2 * m + 3)) ^ 2 :=
      Nat.mul_pos (by omega) (pow_pos (Nat.mul_pos (by omega) (by omega)) 2)
    have hv_pos : 0 < v := by
      by_contra h0; have hv0 : v = 0 := by omega
      rw [hv0, mul_zero] at hnat; omega
    have hu_pos : 0 < u := by
      by_contra h0; have hu0 : u = 0 := by omega
      rw [hu0, zero_pow (by norm_num), zero_mul] at hnat; omega
    have hv_neZ : vZ.eval (n : ℤ) ≠ 0 := fun h0 => hv_pos.ne' (by dsimp [v]; rw [h0]; rfl)
    refine ⟨hv_neZ, ?_⟩
    have hdiv : (radical v) ^ 2 ∣ L₁ * v := by
      refine finset_prod_pow_dvd_of_prime (fun p hp => Nat.prime_of_mem_primeFactors hp) fun p hp => ?_
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd_v := Nat.dvd_of_mem_primeFactors hp
      rw [hp_prime.pow_dvd_iff_le_factorization (Nat.mul_pos (by omega) hv_pos).ne',
        Nat.factorization_mul (by omega : L₁ ≠ 0) hv_pos.ne', Finsupp.add_apply]
      have hv_ge1 : 1 ≤ v.factorization p :=
        (hp_prime.pow_dvd_iff_le_factorization hv_pos.ne').mp (by simpa using hp_dvd_v)
      by_cases hpL : p ∣ L₁
      · have hL_ge1 : 1 ≤ L₁.factorization p :=
          (hp_prime.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using hpL)
        omega
      · have hL0 : L₁.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpL
        have hf := congrArg (fun t => t.factorization p) hnat
        rw [Nat.factorization_mul (by omega : L₁ ≠ 0) (pow_pos (Nat.mul_pos (by omega) (by omega)) 2).ne',
          Nat.factorization_mul (pow_pos hu_pos 2).ne' hv_pos.ne',
          Nat.factorization_pow, Nat.factorization_pow] at hf
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hL0, zero_add] at hf
        omega
    exact Nat.le_of_dvd (Nat.mul_pos (by omega) hv_pos) hdiv
  -- Apply `ATGTheoremB_Affine` at `η = 1 / 4` to bound `n` effectively!
  set C₀ : ℝ := (Real.log (L₁ : ℝ) + Real.log (((d + 1) * (1 + polyMaxCoeff vZ) : ℕ) : ℝ)) / 2 +
    ((d : ℝ) / 2) * Real.log 2 + hB_aff.C d (1 / 4) * (1 + polyCoeffHeight vZ)
  have hn_bound : ∀ n m : ℕ, B * blockProd m 2 = A * blockProd n k →
      (n : ℝ) ≤ max 1 (Real.exp (4 * C₀)) := by
    intro n m hnm
    by_cases hn0 : n = 0
    · subst hn0; simp
    have hn1 : 1 ≤ n := by omega
    obtain ⟨hv_ne, hrad2⟩ := hrad_sq n m hnm
    have hATG := hB_aff.bound d (by omega) (1 / 4) (by norm_num) vZ rfl hvZ_sqf n hn1 hv_ne
    have hrad_pos : (0 : ℝ) < (intRadical (vZ.eval (n : ℤ)) : ℝ) := by
      exact_mod_cast radical_pos (vZ.eval (n : ℤ)).natAbs
    have hv_le := eval_int_natAbs_le vZ n
    have hprod_le : ((intRadical (vZ.eval (n : ℤ)) : ℝ)) ^ 2 ≤
        (L₁ : ℝ) * (((d + 1) * (1 + polyMaxCoeff vZ) : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ d := by
      have h1 : (intRadical (vZ.eval (n : ℤ))) ^ 2 ≤
          L₁ * ((d + 1) * (1 + polyMaxCoeff vZ) * (n + 1) ^ d) :=
        le_trans hrad2 (Nat.mul_le_mul_left L₁ hv_le)
      have h2 : (((intRadical (vZ.eval (n : ℤ))) ^ 2 : ℕ) : ℝ) ≤
          ((L₁ * ((d + 1) * (1 + polyMaxCoeff vZ) * (n + 1) ^ d) : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h2 ⊢
      linarith
    have hlog_rad : Real.log (intRadical (vZ.eval (n : ℤ)) : ℝ) ≤
        (Real.log (L₁ : ℝ) + Real.log (((d + 1) * (1 + polyMaxCoeff vZ) : ℕ) : ℝ)) / 2 +
          ((d : ℝ) / 2) * Real.log ((n + 1 : ℕ) : ℝ) := by
      have hposL : (0 : ℝ) < (L₁ : ℝ) := by exact_mod_cast (by omega : 0 < L₁)
      have hposM : (0 : ℝ) < (((d + 1) * (1 + polyMaxCoeff vZ) : ℕ) : ℝ) := by positivity
      have hposN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_log (sq_pos_of_pos hrad_pos) hprod_le
      rw [Real.log_pow, Real.log_mul (mul_pos hposL hposM).ne' (pow_pos hposN d).ne',
        Real.log_mul hposL.ne' hposM.ne', Real.log_pow] at hlog
      push_cast at hlog ⊢; linarith
    have hlog_n1 : Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log 2 + Real.log (n : ℝ) := by
      have h2n : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        have : n + 1 ≤ 2 * n := by omega
        exact_mod_cast this
      have h1 := Real.log_le_log (by positivity) h2n
      rw [Real.log_mul (by norm_num) (by positivity)] at h1
      exact h1
    have hlog_n_le : Real.log (n : ℝ) ≤ 4 * C₀ := by
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
      have hd3R : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := by positivity
      have hstep1 : ((d : ℝ) - 1 - 1 / 4) * Real.log (n : ℝ) ≤
          ((d : ℝ) / 2) * Real.log (n : ℝ) + C₀ := by
        dsimp only [C₀]
        nlinarith
      nlinarith
    have hle_exp : (n : ℝ) ≤ Real.exp (4 * C₀) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [← Real.exp_log hn_pos]
      exact Real.exp_le_exp.mpr hlog_n_le
    exact le_trans hle_exp (le_max_right 1 _)
  set N_max : ℕ := Nat.ceil (max 1 (Real.exp (4 * C₀)))
  set M_max : ℕ := A * (N_max + k) ^ k
  have hsub : { p : ℕ × ℕ | B * blockProd p.2 2 = A * blockProd p.1 k } ⊆
      (Finset.Icc 0 N_max ×ˢ Finset.Icc 0 M_max : Finset (ℕ × ℕ)) := by
    intro p hp
    have hn_le : p.1 ≤ N_max := by
      exact_mod_cast le_trans (hn_bound p.1 p.2 hp) (Nat.le_ceil _)
    have hm_le : p.2 ≤ M_max := by
      have h1 : (p.2 + 1) ^ 2 ≤ A * (p.1 + k) ^ k :=
        calc
          (p.2 + 1) ^ 2 ≤ blockProd p.2 2 := pow_le_blockProd p.2 2
          _ ≤ B * blockProd p.2 2 := Nat.le_mul_of_pos_left _ (by omega)
          _ = A * blockProd p.1 k := hp
          _ ≤ A * (p.1 + k) ^ k := Nat.mul_le_mul_left A (blockProd_le_pow p.1 k)
      have h2 : p.2 ≤ (p.2 + 1) ^ 2 := by nlinarith
      exact le_trans h2 (le_trans h1 (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) k)))
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hn_le⟩, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hm_le⟩⟩)
  exact (Finset.finite_toSet _).subset hsub

/-- **Theorem 12.13 (Conditional ONLY on `ATGTheoremB_Affine` — Effective Finiteness for
ALL Cross-Length Ratio Equations `B * blockProd m ℓ = A * blockProd n k` with `k > ℓ ≥ 2`)**:
Conditional ONLY on `ATGTheoremB_Affine`, for EVERY `k > ℓ ≥ 2` and EVERY `A, B ≥ 1` with
`¬ (k = 4 ∧ ℓ = 2 ∧ B = 4 * A)`, there are only **effectively finitely many** `(n, m) ∈ ℕ × ℕ`
satisfying `B * blockProd m ℓ = A * blockProd n k`! -/
theorem erdos677_cross_length_ratio_finite_of_ATG (hB_aff : ATGTheoremB_Affine)
    {k l A B : ℕ} (hl : 2 ≤ l) (hkl : l < k) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hno4 : ¬ (k = 4 ∧ l = 2 ∧ B = 4 * A)) :
    { p : ℕ × ℕ | B * blockProd p.2 l = A * blockProd p.1 k }.Finite := by
  by_cases hl2 : l = 2
  · subst hl2
    exact cross_length_l2_ratio_finite_of_ATG hB_aff (by omega : 3 ≤ k) hA hB
      (fun ⟨h1, h2⟩ => hno4 ⟨h1, rfl, h2⟩)
  have hl3 : 3 ≤ l := by omega
  obtain ⟨gZ, pZ, qZ, h1Z, h2Z, L₁, L₂, hd2, hsqf, hL₁, hL₂, hdeg_le, heval_eq⟩ :=
    cross_length_critical_value_factorization hl3 hkl hA hB
  set d := gZ.natDegree
  have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl_posR : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  set η : ℝ := 1 / (2 * (k : ℝ) * (l : ℝ))
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  -- Split into `gZ.eval (blockProd n k) = 0` (finite by polynomial roots + monotonicity) and `≠ 0` (bounded by ATG)!
  set S_zero : Set (ℕ × ℕ) :=
    { p : ℕ × ℕ | B * blockProd p.2 l = A * blockProd p.1 k ∧ gZ.eval (blockProd p.1 k : ℤ) = 0 }
  set S_nz : Set (ℕ × ℕ) :=
    { p : ℕ × ℕ | B * blockProd p.2 l = A * blockProd p.1 k ∧ gZ.eval (blockProd p.1 k : ℤ) ≠ 0 }
  have hS_sub : { p : ℕ × ℕ | B * blockProd p.2 l = A * blockProd p.1 k } ⊆ S_zero ∪ S_nz := by
    intro p hp
    by_cases hz : gZ.eval (blockProd p.1 k : ℤ) = 0
    · exact Or.inl ⟨hp, hz⟩
    · exact Or.inr ⟨hp, hz⟩
  have hfin_zero : S_zero.Finite := by
    have hgZ_ne : gZ ≠ 0 := by
      intro h0
      have hd0 : d = 0 := by dsimp only [d]; rw [h0, Polynomial.natDegree_zero]
      omega
    have hroots_fin : { z : ℤ | gZ.eval z = 0 }.Finite := by
      have hsub : { z : ℤ | gZ.eval z = 0 } ⊆ (gZ.roots.toFinset : Set ℤ) := by
        intro z hz; exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hgZ_ne).mpr hz))
      exact (Finset.finite_toSet _).subset hsub
    have hinj : Set.InjOn (fun p : ℕ × ℕ => (blockProd p.1 k : ℤ)) S_zero := by
      intro p₁ hp₁ p₂ hp₂ hbp
      dsimp only at hbp
      have hbp_nat : blockProd p₁.1 k = blockProd p₂.1 k := by exact_mod_cast hbp
      have hn_eq : p₁.1 = p₂.1 := (blockProd_strictMono (by omega : 1 ≤ k)).injective hbp_nat
      have hm_prod : blockProd p₁.2 l = blockProd p₂.2 l := by
        apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < B)
        rw [hp₁.1, hp₂.1, hn_eq]
      have hm_eq : p₁.2 = p₂.2 := (blockProd_strictMono (by omega : 1 ≤ l)).injective hm_prod
      exact Prod.ext hn_eq hm_eq
    refine Set.Finite.of_finite_image ?_ hinj
    refine hroots_fin.subset ?_
    rintro z ⟨p, hp, rfl⟩
    exact hp.2
  have hfin_nz : S_nz.Finite := by
    set Kp : ℕ := (pZ.natDegree + 1) * (1 + polyMaxCoeff pZ)
    set Kh1 : ℕ := (h1Z.natDegree + 1) * (1 + polyMaxCoeff h1Z)
    set Kq : ℕ := (qZ.natDegree + 1) * (1 + polyMaxCoeff qZ)
    set Kh2 : ℕ := (h2Z.natDegree + 1) * (1 + polyMaxCoeff h2Z)
    have hKp_pos : 0 < Kp := Nat.mul_pos (by omega) (by omega)
    have hKh1_pos : 0 < Kh1 := Nat.mul_pos (by omega) (by omega)
    have hKq_pos : 0 < Kq := Nat.mul_pos (by omega) (by omega)
    have hKh2_pos : 0 < Kh2 := Nat.mul_pos (by omega) (by omega)
    set K_all : ℕ := L₂ * Kp * Kh1 * Kq * Kh2
    have hKall_pos : 0 < K_all :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hKp_pos) hKh1_pos) hKq_pos) hKh2_pos
    set C_tot : ℝ := Real.log (K_all : ℝ) +
      (((qZ.natDegree + h2Z.natDegree : ℕ) : ℝ) / (l : ℝ)) * Real.log (A : ℝ) +
      hB_aff.C d η * (1 + polyCoeffHeight gZ)
    have hx_bound : ∀ p ∈ S_nz, (blockProd p.1 k : ℝ) ≤ Real.exp (2 * (k : ℝ) * (l : ℝ) * C_tot) := by
      intro p ⟨hnm, hgx_ne⟩
      set x := blockProd p.1 k
      have hx_pos : 1 ≤ x := blockProd_pos p.1 k
      have hATG := hB_aff.bound d hd2 η hη_pos gZ rfl hsqf x hx_pos hgx_ne
      have hev := heval_eq p.1 p.2 hnm
      have hna := congrArg Int.natAbs hev
      simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hna
      have hgx_pos : 0 < (gZ.eval (x : ℤ)).natAbs := Int.natAbs_pos.mpr hgx_ne
      have hrhs_pos : 0 < L₂ * (pZ.eval (p.1 : ℤ)).natAbs ^ 2 * (h1Z.eval (p.1 : ℤ)).natAbs *
          (qZ.eval (p.2 : ℤ)).natAbs ^ 2 * (h2Z.eval (p.2 : ℤ)).natAbs := by
        rw [← hna]; exact Nat.mul_pos (by omega) hgx_pos
      have hdvd_rhs : (gZ.eval (x : ℤ)).natAbs ∣
          L₂ * (pZ.eval (p.1 : ℤ)).natAbs ^ 2 * (h1Z.eval (p.1 : ℤ)).natAbs *
            (qZ.eval (p.2 : ℤ)).natAbs ^ 2 * (h2Z.eval (p.2 : ℤ)).natAbs :=
        ⟨L₁, by rw [← hna, mul_comm]⟩
      have hrad_le_prod : intRadical (gZ.eval (x : ℤ)) ≤
          L₂ * (pZ.eval (p.1 : ℤ)).natAbs * (h1Z.eval (p.1 : ℤ)).natAbs *
            (qZ.eval (p.2 : ℤ)).natAbs * (h2Z.eval (p.2 : ℤ)).natAbs := by
        unfold intRadical
        have h1 := radical_le_of_dvd hdvd_rhs hrhs_pos
        have hsq_rad : ∀ t : ℕ, 0 < t → radical (t ^ 2) ≤ t := by
          intro t ht
          have ht_rad : radical (t ^ 2) = radical t := by
            unfold radical; rw [Nat.primeFactors_pow t (by norm_num)]
          rw [ht_rad]
          exact radical_le_self ht
        have h2 : radical (L₂ * (pZ.eval (p.1 : ℤ)).natAbs ^ 2 * (h1Z.eval (p.1 : ℤ)).natAbs *
            (qZ.eval (p.2 : ℤ)).natAbs ^ 2 * (h2Z.eval (p.2 : ℤ)).natAbs) ≤
            radical L₂ * radical ((pZ.eval (p.1 : ℤ)).natAbs ^ 2) * radical (h1Z.eval (p.1 : ℤ)).natAbs *
            radical ((qZ.eval (p.2 : ℤ)).natAbs ^ 2) * radical (h2Z.eval (p.2 : ℤ)).natAbs := by
          calc
            _ ≤ radical (L₂ * (pZ.eval (p.1 : ℤ)).natAbs ^ 2 * (h1Z.eval (p.1 : ℤ)).natAbs *
                  (qZ.eval (p.2 : ℤ)).natAbs ^ 2) * radical (h2Z.eval (p.2 : ℤ)).natAbs := radical_mul_le _ _
            _ ≤ (radical (L₂ * (pZ.eval (p.1 : ℤ)).natAbs ^ 2 * (h1Z.eval (p.1 : ℤ)).natAbs) *
                  radical ((qZ.eval (p.2 : ℤ)).natAbs ^ 2)) * radical (h2Z.eval (p.2 : ℤ)).natAbs :=
                Nat.mul_le_mul_right _ (radical_mul_le _ _)
            _ ≤ ((radical (L₂ * (pZ.eval (p.1 : ℤ)).natAbs ^ 2) * radical (h1Z.eval (p.1 : ℤ)).natAbs) *
                  radical ((qZ.eval (p.2 : ℤ)).natAbs ^ 2)) * radical (h2Z.eval (p.2 : ℤ)).natAbs :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (radical_mul_le _ _))
            _ ≤ (((radical L₂ * radical ((pZ.eval (p.1 : ℤ)).natAbs ^ 2)) * radical (h1Z.eval (p.1 : ℤ)).natAbs) *
                  radical ((qZ.eval (p.2 : ℤ)).natAbs ^ 2)) * radical (h2Z.eval (p.2 : ℤ)).natAbs :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (radical_mul_le _ _)))
        have hp_pos : 0 < (pZ.eval (p.1 : ℤ)).natAbs := by
          by_contra h0; have : (pZ.eval (p.1 : ℤ)).natAbs = 0 := by omega
          rw [this, zero_pow (by norm_num), mul_zero, zero_mul, zero_mul, zero_mul] at hrhs_pos; omega
        have hh1_pos : 0 < (h1Z.eval (p.1 : ℤ)).natAbs := by
          by_contra h0; have : (h1Z.eval (p.1 : ℤ)).natAbs = 0 := by omega
          rw [this, mul_zero, zero_mul, zero_mul] at hrhs_pos; omega
        have hq_pos : 0 < (qZ.eval (p.2 : ℤ)).natAbs := by
          by_contra h0; have : (qZ.eval (p.2 : ℤ)).natAbs = 0 := by omega
          rw [this, zero_pow (by norm_num), mul_zero, zero_mul] at hrhs_pos; omega
        have hh2_pos : 0 < (h2Z.eval (p.2 : ℤ)).natAbs := by
          by_contra h0; have : (h2Z.eval (p.2 : ℤ)).natAbs = 0 := by omega
          rw [this, mul_zero] at hrhs_pos; omega
        exact le_trans h1 (le_trans h2
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (radical_le_self (by omega)) (hsq_rad _ hp_pos)) (radical_le_self hh1_pos)) (hsq_rad _ hq_pos))
            (radical_le_self hh2_pos)))
      have hrad_le_pow : intRadical (gZ.eval (x : ℤ)) ≤
          K_all * (p.1 + 1) ^ (pZ.natDegree + h1Z.natDegree) * (p.2 + 1) ^ (qZ.natDegree + h2Z.natDegree) := by
        have hp1 := eval_int_natAbs_le pZ p.1
        have hh1 := eval_int_natAbs_le h1Z p.1
        have hq2 := eval_int_natAbs_le qZ p.2
        have hh2 := eval_int_natAbs_le h2Z p.2
        calc
          intRadical (gZ.eval (x : ℤ))
              ≤ L₂ * (pZ.eval (p.1 : ℤ)).natAbs * (h1Z.eval (p.1 : ℤ)).natAbs *
                  (qZ.eval (p.2 : ℤ)).natAbs * (h2Z.eval (p.2 : ℤ)).natAbs := hrad_le_prod
          _ ≤ L₂ * (Kp * (p.1 + 1) ^ pZ.natDegree) * (Kh1 * (p.1 + 1) ^ h1Z.natDegree) *
                (Kq * (p.2 + 1) ^ qZ.natDegree) * (Kh2 * (p.2 + 1) ^ h2Z.natDegree) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left L₂ hp1) hh1) hq2) hh2
          _ = K_all * (p.1 + 1) ^ (pZ.natDegree + h1Z.natDegree) *
                (p.2 + 1) ^ (qZ.natDegree + h2Z.natDegree) := by
              dsimp only [K_all]; rw [pow_add, pow_add]; ring
      have hlog_rad : Real.log (intRadical (gZ.eval (x : ℤ)) : ℝ) ≤
          Real.log (K_all : ℝ) +
            ((pZ.natDegree + h1Z.natDegree : ℕ) : ℝ) * Real.log ((p.1 + 1 : ℕ) : ℝ) +
            ((qZ.natDegree + h2Z.natDegree : ℕ) : ℝ) * Real.log ((p.2 + 1 : ℕ) : ℝ) := by
        have hcast : (intRadical (gZ.eval (x : ℤ)) : ℝ) ≤
            (K_all : ℝ) * ((p.1 + 1 : ℕ) : ℝ) ^ (pZ.natDegree + h1Z.natDegree) *
              ((p.2 + 1 : ℕ) : ℝ) ^ (qZ.natDegree + h2Z.natDegree) := by
          have : ((intRadical (gZ.eval (x : ℤ)) : ℕ) : ℝ) ≤
              ((K_all * (p.1 + 1) ^ (pZ.natDegree + h1Z.natDegree) *
                (p.2 + 1) ^ (qZ.natDegree + h2Z.natDegree) : ℕ) : ℝ) := by exact_mod_cast hrad_le_pow
          push_cast at this ⊢; exact this
        have hpos_r : (0 : ℝ) < (intRadical (gZ.eval (x : ℤ)) : ℝ) := by exact_mod_cast radical_pos _
        have hpos_K : (0 : ℝ) < (K_all : ℝ) := by exact_mod_cast hKall_pos
        have hpos_n : (0 : ℝ) < ((p.1 + 1 : ℕ) : ℝ) := by positivity
        have hpos_m : (0 : ℝ) < ((p.2 + 1 : ℕ) : ℝ) := by positivity
        have h1 := Real.log_le_log hpos_r hcast
        rw [Real.log_mul (mul_pos hpos_K (pow_pos hpos_n _)).ne' (pow_pos hpos_m _).ne',
          Real.log_mul hpos_K.ne' (pow_pos hpos_n _).ne', Real.log_pow, Real.log_pow] at h1
        push_cast at h1 ⊢; linarith
      have hlog_n : Real.log ((p.1 + 1 : ℕ) : ℝ) ≤ Real.log (x : ℝ) / (k : ℝ) := by
        have h1 : (((p.1 + 1 : ℕ) : ℝ) ^ k) ≤ (x : ℝ) := by exact_mod_cast pow_le_blockProd p.1 k
        have h2 := Real.log_le_log (pow_pos (by positivity) k) h1
        rw [Real.log_pow] at h2
        rw [le_div_iff₀ hk_posR]
        linarith
      have hlog_m : Real.log ((p.2 + 1 : ℕ) : ℝ) ≤ (Real.log (A : ℝ) + Real.log (x : ℝ)) / (l : ℝ) := by
        have h1 : (p.2 + 1) ^ l ≤ A * x :=
          calc (p.2 + 1) ^ l ≤ blockProd p.2 l := pow_le_blockProd p.2 l
            _ ≤ B * blockProd p.2 l := Nat.le_mul_of_pos_left _ (by omega)
            _ = A * x := hnm
        have h1R : (((p.2 + 1 : ℕ) : ℝ) ^ l) ≤ (A : ℝ) * (x : ℝ) := by exact_mod_cast h1
        have h2 := Real.log_le_log (pow_pos (by positivity) l) h1R
        have hA_neR : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hx_neR : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Real.log_pow, Real.log_mul hA_neR hx_neR] at h2
        rw [le_div_iff₀ hl_posR]
        linarith
      -- Combine with `hATG` and `hdeg_le`!
      have hkl_posR : (0 : ℝ) < (k : ℝ) * (l : ℝ) := mul_pos hk_posR hl_posR
      have hlogx_nn : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast hx_pos)
      have hdegR : (l : ℝ) * ((pZ.natDegree + h1Z.natDegree : ℕ) : ℝ) +
          (k : ℝ) * ((qZ.natDegree + h2Z.natDegree : ℕ) : ℝ) + (k : ℝ) * (l : ℝ) + 1 ≤
          (k : ℝ) * (l : ℝ) * (d : ℝ) := by
        have : ((l * (pZ.natDegree + h1Z.natDegree) + k * (qZ.natDegree + h2Z.natDegree) + k * l + 1 : ℕ) : ℝ) ≤
            ((k * l * d : ℕ) : ℝ) := by exact_mod_cast hdeg_le
        push_cast at this ⊢; exact this
      have hcomb : ((d : ℝ) - 1 - η) * Real.log (x : ℝ) ≤
          (((pZ.natDegree + h1Z.natDegree : ℕ) : ℝ) / (k : ℝ) +
            ((qZ.natDegree + h2Z.natDegree : ℕ) : ℝ) / (l : ℝ)) * Real.log (x : ℝ) + C_tot := by
        have hterm1 : ((pZ.natDegree + h1Z.natDegree : ℕ) : ℝ) * Real.log ((p.1 + 1 : ℕ) : ℝ) ≤
            (((pZ.natDegree + h1Z.natDegree : ℕ) : ℝ) / (k : ℝ)) * Real.log (x : ℝ) := by
          have := mul_le_mul_of_nonneg_left hlog_n (Nat.cast_nonneg (pZ.natDegree + h1Z.natDegree))
          linarith [show ((pZ.natDegree + h1Z.natDegree : ℕ) : ℝ) * (Real.log (x : ℝ) / (k : ℝ)) =
            (((pZ.natDegree + h1Z.natDegree : ℕ) : ℝ) / (k : ℝ)) * Real.log (x : ℝ) by ring]
        have hterm2 : ((qZ.natDegree + h2Z.natDegree : ℕ) : ℝ) * Real.log ((p.2 + 1 : ℕ) : ℝ) ≤
            (((qZ.natDegree + h2Z.natDegree : ℕ) : ℝ) / (l : ℝ)) * Real.log (A : ℝ) +
            (((qZ.natDegree + h2Z.natDegree : ℕ) : ℝ) / (l : ℝ)) * Real.log (x : ℝ) := by
          have := mul_le_mul_of_nonneg_left hlog_m (Nat.cast_nonneg (qZ.natDegree + h2Z.natDegree))
          linarith [show ((qZ.natDegree + h2Z.natDegree : ℕ) : ℝ) * ((Real.log (A : ℝ) + Real.log (x : ℝ)) / (l : ℝ)) =
            (((qZ.natDegree + h2Z.natDegree : ℕ) : ℝ) / (l : ℝ)) * Real.log (A : ℝ) +
            (((qZ.natDegree + h2Z.natDegree : ℕ) : ℝ) / (l : ℝ)) * Real.log (x : ℝ) by ring]
        dsimp only [C_tot]
        linarith
      have hsurp : (1 / (2 * (k : ℝ) * (l : ℝ))) ≤
          ((d : ℝ) - 1 - η) -
            (((pZ.natDegree + h1Z.natDegree : ℕ) : ℝ) / (k : ℝ) +
              ((qZ.natDegree + h2Z.natDegree : ℕ) : ℝ) / (l : ℝ)) := by
        dsimp only [η]
        have hdiv : ((l : ℝ) * ((pZ.natDegree + h1Z.natDegree : ℕ) : ℝ) +
            (k : ℝ) * ((qZ.natDegree + h2Z.natDegree : ℕ) : ℝ) + (k : ℝ) * (l : ℝ) + 1) / ((k : ℝ) * (l : ℝ)) ≤
            ((k : ℝ) * (l : ℝ) * (d : ℝ)) / ((k : ℝ) * (l : ℝ)) :=
          div_le_div_of_nonneg_right hdegR hkl_posR.le
        field_simp [hk_posR.ne', hl_posR.ne'] at hdiv ⊢
        linarith
      have hlogx_le : Real.log (x : ℝ) ≤ 2 * (k : ℝ) * (l : ℝ) * C_tot := by
        have h1 : (1 / (2 * (k : ℝ) * (l : ℝ))) * Real.log (x : ℝ) ≤ C_tot := by
          have := mul_le_mul_of_nonneg_right hsurp hlogx_nn
          linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ) * (l : ℝ))
        field_simp [hk_posR.ne', hl_posR.ne'] at h2
        linarith
      have hx_posR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
      rw [← Real.exp_log hx_posR]
      exact Real.exp_le_exp.mpr hlogx_le
    set X_max : ℕ := Nat.ceil (Real.exp (2 * (k : ℝ) * (l : ℝ) * C_tot))
    have hsub : S_nz ⊆ (Finset.Icc 0 X_max ×ˢ Finset.Icc 0 (A * X_max) : Finset (ℕ × ℕ)) := by
      intro p hp
      have hx_le : blockProd p.1 k ≤ X_max := by
        have h1 := hx_bound p hp
        have h2 : (blockProd p.1 k : ℝ) ≤ (X_max : ℝ) := le_trans h1 (Nat.le_ceil _)
        exact_mod_cast h2
      have hn_le : p.1 ≤ X_max := by
        have h1 : p.1 + 1 ≤ (p.1 + 1) ^ k := Nat.le_self_pow (by omega : k ≠ 0) (p.1 + 1)
        have h2 := pow_le_blockProd p.1 k
        omega
      have hm_le : p.2 ≤ A * X_max := by
        have h1 : p.2 + 1 ≤ (p.2 + 1) ^ l := Nat.le_self_pow (by omega : l ≠ 0) (p.2 + 1)
        have h2 : (p.2 + 1) ^ l ≤ A * blockProd p.1 k :=
          calc (p.2 + 1) ^ l ≤ blockProd p.2 l := pow_le_blockProd p.2 l
            _ ≤ B * blockProd p.2 l := Nat.le_mul_of_pos_left _ (by omega)
            _ = A * blockProd p.1 k := hp.1
        have h3 : A * blockProd p.1 k ≤ A * X_max := Nat.mul_le_mul_left A hx_le
        omega
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hn_le⟩, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hm_le⟩⟩)
    exact (Finset.finite_toSet _).subset hsub
  exact (hfin_zero.union hfin_nz).subset hS_sub

/-- **Headline Theorem 12.14 (Conditional ONLY on `ATGTheoremB_Affine` — Universal Effective
Finiteness of Generalized Cross-Length Erdős #677 for EVERY Fixed Pair `(k, ℓ)` with `k, ℓ ≥ 2`)**:
Conditional ONLY on `ATGTheoremB_Affine`, for **EVERY** fixed pair of block lengths `k ≥ 2, ℓ ≥ 2`,
there are only **effectively finitely many** `(n, m) ∈ ℕ × ℕ` (with `n < m` when `k = ℓ`)
satisfying `blockLcm n k = blockLcm m ℓ`!
Unifies Path 11 (`k = ℓ`) and Theorem 12.13 (`k ≠ ℓ`), automatically dodging the sole degenerate
polynomial identity `(4, 2, B = 4A)` via Theorem 12.10b (`erdos677_k4_l2_defect_avoidance`)! -/
theorem erdos677_generalized_fixed_lengths_finite_of_ATG (hB_aff : ATGTheoremB_Affine)
    {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) :
    { p : ℕ × ℕ | (k = l → p.1 < p.2) ∧ blockLcm p.1 k = blockLcm p.2 l }.Finite := by
  rcases lt_trichotomy l k with hlk | hkl_eq | hkl
  · -- `l < k`: finite union over all realizable defect pairs `(A, B)` with `A ∣ (l - 1)!`, `B ∣ (k - 1)!`
    -- and excluding `(k = 4 ∧ l = 2 ∧ B = 4 * A)` via `erdos677_k4_l2_defect_avoidance`!
    set pairs : Finset (ℕ × ℕ) :=
      ((Finset.Icc 1 (l - 1).factorial) ×ˢ (Finset.Icc 1 (k - 1).factorial)).filter
        (fun ab => ¬ (k = 4 ∧ l = 2 ∧ ab.2 = 4 * ab.1))
    have hsub : { p : ℕ × ℕ | (k = l → p.1 < p.2) ∧ blockLcm p.1 k = blockLcm p.2 l } ⊆
        ⋃ ab ∈ (pairs : Set (ℕ × ℕ)), { p : ℕ × ℕ | ab.2 * blockProd p.2 l = ab.1 * blockProd p.1 k } := by
      intro p ⟨_, hlcm⟩
      set A := blockDefect p.2 l
      set B := blockDefect p.1 k
      have hA_pos : 1 ≤ A := blockDefect_pos p.2 l
      have hB_pos : 1 ≤ B := blockDefect_pos p.1 k
      have hA_le : A ≤ (l - 1).factorial :=
        Nat.le_of_dvd (Nat.factorial_pos _) (blockDefect_dvd_factorial p.2 (by omega))
      have hB_le : B ≤ (k - 1).factorial :=
        Nat.le_of_dvd (Nat.factorial_pos _) (blockDefect_dvd_factorial p.1 (by omega))
      have hno4 : ¬ (k = 4 ∧ l = 2 ∧ B = 4 * A) := by
        rintro ⟨rfl, rfl, h42⟩
        exact erdos677_k4_l2_defect_avoidance p.1 p.2 h42
      have hmem : (A, B) ∈ pairs := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hA_pos, hA_le⟩, Finset.mem_Icc.mpr ⟨hB_pos, hB_le⟩⟩, hno4⟩
      refine Set.mem_biUnion (Finset.mem_coe.mpr hmem) ?_
      change B * blockProd p.2 l = A * blockProd p.1 k
      calc
        B * blockProd p.2 l = B * (blockLcm p.2 l * A) := by rw [blockLcm_mul_blockDefect]
        _ = A * (blockLcm p.1 k * B) := by rw [hlcm]; ring
        _ = A * blockProd p.1 k := by rw [blockLcm_mul_blockDefect]
    refine (Set.Finite.biUnion (Finset.finite_toSet pairs) fun ab hab => ?_).subset hsub
    have hmem := Finset.mem_filter.mp (Finset.mem_coe.mp hab)
    have hA_b := Finset.mem_Icc.mp (Finset.mem_product.mp hmem.1).1
    have hB_b := Finset.mem_Icc.mp (Finset.mem_product.mp hmem.1).2
    exact erdos677_cross_length_ratio_finite_of_ATG hB_aff hl hlk hA_b.1 hB_b.1 hmem.2
  · -- `l = k`: delegate directly to Path 11 (`erdos677_fixed_k_finite_of_ATG`)!
    subst hkl_eq
    have h1 := erdos677_fixed_k_finite_of_ATG hB_aff (by omega : 1 ≤ l)
    refine h1.subset ?_
    intro p ⟨hlt, hlcm⟩
    exact ⟨hlt rfl, hlcm⟩
  · -- `k < l`: swap coordinates `(p.1, p.2) ↦ (p.2, p.1)` and apply the `l < k` case!
    have hswap : ({ p : ℕ × ℕ | (l = k → p.1 < p.2) ∧ blockLcm p.1 l = blockLcm p.2 k }).Finite := by
      set pairs : Finset (ℕ × ℕ) :=
        ((Finset.Icc 1 (k - 1).factorial) ×ˢ (Finset.Icc 1 (l - 1).factorial)).filter
          (fun ab => ¬ (l = 4 ∧ k = 2 ∧ ab.2 = 4 * ab.1))
      have hsub : { p : ℕ × ℕ | (l = k → p.1 < p.2) ∧ blockLcm p.1 l = blockLcm p.2 k } ⊆
          ⋃ ab ∈ (pairs : Set (ℕ × ℕ)), { p : ℕ × ℕ | ab.2 * blockProd p.2 k = ab.1 * blockProd p.1 l } := by
        intro p ⟨_, hlcm⟩
        set A := blockDefect p.2 k
        set B := blockDefect p.1 l
        have hA_pos : 1 ≤ A := blockDefect_pos p.2 k
        have hB_pos : 1 ≤ B := blockDefect_pos p.1 l
        have hA_le : A ≤ (k - 1).factorial :=
          Nat.le_of_dvd (Nat.factorial_pos _) (blockDefect_dvd_factorial p.2 (by omega))
        have hB_le : B ≤ (l - 1).factorial :=
          Nat.le_of_dvd (Nat.factorial_pos _) (blockDefect_dvd_factorial p.1 (by omega))
        have hno4 : ¬ (l = 4 ∧ k = 2 ∧ B = 4 * A) := by
          rintro ⟨rfl, rfl, h42⟩
          exact erdos677_k4_l2_defect_avoidance p.1 p.2 h42
        have hmem : (A, B) ∈ pairs := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hA_pos, hA_le⟩, Finset.mem_Icc.mpr ⟨hB_pos, hB_le⟩⟩, hno4⟩
        refine Set.mem_biUnion (Finset.mem_coe.mpr hmem) ?_
        change B * blockProd p.2 k = A * blockProd p.1 l
        calc
          B * blockProd p.2 k = B * (blockLcm p.2 k * A) := by rw [blockLcm_mul_blockDefect]
          _ = A * (blockLcm p.1 l * B) := by rw [hlcm]; ring
          _ = A * blockProd p.1 l := by rw [blockLcm_mul_blockDefect]
      refine (Set.Finite.biUnion (Finset.finite_toSet pairs) fun ab hab => ?_).subset hsub
      have hmem := Finset.mem_filter.mp (Finset.mem_coe.mp hab)
      have hA_b := Finset.mem_Icc.mp (Finset.mem_product.mp hmem.1).1
      have hB_b := Finset.mem_Icc.mp (Finset.mem_product.mp hmem.1).2
      exact erdos677_cross_length_ratio_finite_of_ATG hB_aff hk hkl hA_b.1 hB_b.1 hmem.2
    refine Set.Finite.of_finite_image (f := Prod.swap) ?_ (Prod.swap_injective.injOn)
    refine hswap.subset ?_
    rintro q ⟨p, ⟨_, hlcm⟩, rfl⟩
    exact ⟨fun h => absurd h (by omega), hlcm.symm⟩

end CrossLengthFactorizationAndATG

end ATGBreakthroughs.Path12
