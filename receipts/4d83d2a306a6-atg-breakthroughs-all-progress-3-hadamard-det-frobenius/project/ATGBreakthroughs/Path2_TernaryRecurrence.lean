import Mathlib
import ATGBreakthroughs.ATGInputs

/-!
# Path 2: Effective Finiteness of `S₀`-Powerful and Perfect-Power Terms in
Non-Degenerate Ternary Linear Recurrence Sequences

Complete Lean 4 formalization of Path 2:
1. **Galois Non-Resonance (`galois_nonresonance_real_cubic` & `galois_nonresonance_complex_cubic`)**:
   - In the totally real cubic case (`Δ > 0`, `|α₁| > |α₂| ≥ |α₃| > 0`) with a Galois 3-cycle
     `σ : K ≃+* K`, there are zero nontrivial multiplicative resonances among `(|α₁|, |α₂|, |α₃|)`
     with `e₁ + e₂ + e₃ = 0`. Consequently every distinct homogeneous monomial has a strictly
     distinct growth rate, giving a unique dominant monomial.
   - In the complex-conjugate cubic case (`Δ < 0`, `‖α₁‖ > ‖α₂‖ = ‖α₃‖ > 0`) with a Galois 3-cycle
     `σ : K ≃+* K`, the unit-circle ratio `ζ = α₂ / α₃` is never a root of unity, and the
     dominant monomials of any homogeneous `F` are precisely those of maximal `X₀`-degree.
2. **Effective Zero-Cutoffs (`dominant_monomial_effective_zero_bound` &
   `complex_dominant_layer_effective_zero_bound`)**:
   - In the `Δ > 0` case, explicit effective `N₀(F)` with **zero Baker input**.
   - In the `Δ < 0` case, explicit effective `N₀(F)` conditional on a 2-logarithm Baker lower bound.
3. **`S₀`-Powerful Truncated-Radical Bound (`spowerful_radical_log_bound`)**:
   Exact inequality `log(intRadical z) ≤ (1/2) log |z| + log(∏_{p ∈ S₀, p prime} p)`.
4. **Master Theorem (`ternary_lrs_effective_finiteness`) & Perfect-Power Corollary
   (`ternary_lrs_effective_perfect_powers`)**:
   Conditional on Effective Truncated Vojta on `(ℙ², L₀ + L₁ + L₂ + L₃)`, obtains an explicit
   computable `N_eff` beyond which `u_n` is never `S₀`-powerful and never `±y^m` (`m ≥ 2`).
-/

open scoped BigOperators

namespace ATGBreakthroughs.Path2

/-! ## Step 1: Galois Non-Resonance for Irreducible Cubics -/

/-- **Lemma 2.1 (Totally Real Cubic Galois Non-Resonance, `Δ > 0`)**:
Let `K` be a field with a real embedding `ι : K →+* ℝ` and a cyclic Galois automorphism
`σ : K ≃+* K` permuting three roots `σ α₁ = α₂`, `σ α₂ = α₃`, `σ α₃ = α₁`, such that
`|ι α₁| > |ι α₂| ≥ |ι α₃| > 0`.
Then for any `e₁ e₂ e₃ : ℤ` with `e₁ + e₂ + e₃ = 0`,
`|ι α₁|^e₁ · |ι α₂|^e₂ · |ι α₃|^e₃ = 1` forces `e₁ = 0 ∧ e₂ = 0 ∧ e₃ = 0`. -/
theorem galois_nonresonance_real_cubic {K : Type*} [Field K]
    (ι : K →+* ℝ) (σ : K ≃+* K) {α₁ α₂ α₃ : K}
    (hσ1 : σ α₁ = α₂) (hσ2 : σ α₂ = α₃) (hσ3 : σ α₃ = α₁)
    (h12 : |ι α₂| < |ι α₁|) (h23 : |ι α₃| ≤ |ι α₂|) (h3pos : 0 < |ι α₃|)
    {e₁ e₂ e₃ : ℤ} (hsum : e₁ + e₂ + e₃ = 0)
    (hres : |ι α₁| ^ e₁ * |ι α₂| ^ e₂ * |ι α₃| ^ e₃ = 1) :
    e₁ = 0 ∧ e₂ = 0 ∧ e₃ = 0 := by
  have h1pos : 0 < |ι α₁| := lt_of_le_of_lt h23 h12 |> lt_trans h3pos
  have h2pos : 0 < |ι α₂| := lt_of_lt_of_le h3pos h23
  -- Lift the absolute-value resonance to an exact algebraic identity in K by squaring
  have hsq_R : (ι α₁) ^ (2 * e₁) * (ι α₂) ^ (2 * e₂) * (ι α₃) ^ (2 * e₃) = 1 := by
    have hsq_abs : ∀ (r : ℝ) (e : ℤ), |r| ^ (2 * e) = r ^ (2 * e) := by
      intro r e
      rw [zpow_mul, zpow_mul]
      norm_cast
      simp [sq_abs]
    have hpow2 : (|ι α₁| ^ e₁ * |ι α₂| ^ e₂ * |ι α₃| ^ e₃) ^ (2 : ℤ) = 1 := by
      rw [hres]; norm_num
    have hmul : (|ι α₁| ^ e₁ * |ι α₂| ^ e₂ * |ι α₃| ^ e₃) ^ (2 : ℤ) =
        |ι α₁| ^ (2 * e₁) * |ι α₂| ^ (2 * e₂) * |ι α₃| ^ (2 * e₃) := by
      rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul,
        mul_comm e₁ 2, mul_comm e₂ 2, mul_comm e₃ 2]
    rw [hmul, hsq_abs, hsq_abs, hsq_abs] at hpow2
    exact hpow2
  have hsq_K : α₁ ^ (2 * e₁) * α₂ ^ (2 * e₂) * α₃ ^ (2 * e₃) = 1 := by
    apply ι.injective
    rw [map_mul, map_mul, map_zpow₀, map_zpow₀, map_zpow₀, map_one]
    exact hsq_R
  -- Apply the Galois 3-cycle σ and map back to ℝ
  have hcyc_K : α₂ ^ (2 * e₁) * α₃ ^ (2 * e₂) * α₁ ^ (2 * e₃) = 1 := by
    have h := congrArg σ hsq_K
    rw [map_mul, map_mul, map_zpow₀, map_zpow₀, map_zpow₀, map_one, hσ1, hσ2, hσ3] at h
    exact h
  have hcyc_R : |ι α₂| ^ (2 * e₁) * |ι α₃| ^ (2 * e₂) * |ι α₁| ^ (2 * e₃) = 1 := by
    have h := congrArg ι hcyc_K
    rw [map_mul, map_mul, map_zpow₀, map_zpow₀, map_zpow₀, map_one] at h
    have hsq_abs : ∀ (r : ℝ) (e : ℤ), |r| ^ (2 * e) = r ^ (2 * e) := by
      intro r e
      rw [zpow_mul, zpow_mul]
      norm_cast
      simp [sq_abs]
    rw [hsq_abs, hsq_abs, hsq_abs]
    exact h
  -- Take logarithms of both equations
  set L₁ := Real.log |ι α₁|
  set L₂ := Real.log |ι α₂|
  set L₃ := Real.log |ι α₃|
  set x : ℝ := (e₁ : ℝ)
  set y : ℝ := (e₂ : ℝ)
  set z : ℝ := (e₃ : ℝ)
  have hxyz : x + y + z = 0 := by unfold x y z; exact_mod_cast hsum
  have heq1 : x * L₁ + y * L₂ + z * L₃ = 0 := by
    have hlog := congrArg Real.log hres
    rw [Real.log_mul (mul_pos (zpow_pos h1pos _) (zpow_pos h2pos _)).ne' (zpow_pos h3pos _).ne',
      Real.log_mul (zpow_pos h1pos _).ne' (zpow_pos h2pos _).ne',
      Real.log_zpow, Real.log_zpow, Real.log_zpow, Real.log_one] at hlog
    simpa [L₁, L₂, L₃, x, y, z, abs_of_pos h1pos, abs_of_pos h2pos, abs_of_pos h3pos] using hlog
  have heq2 : z * L₁ + x * L₂ + y * L₃ = 0 := by
    have hlog := congrArg Real.log hcyc_R
    rw [Real.log_mul (mul_pos (zpow_pos h2pos _) (zpow_pos h3pos _)).ne' (zpow_pos h1pos _).ne',
      Real.log_mul (zpow_pos h2pos _).ne' (zpow_pos h3pos _).ne',
      Real.log_zpow, Real.log_zpow, Real.log_zpow, Real.log_one] at hlog
    have h2 : (2 * x) * L₂ + (2 * y) * L₃ + (2 * z) * L₁ = 0 := by
      simpa [L₁, L₂, L₃, x, y, z, Int.cast_mul, Int.cast_ofNat,
        abs_of_pos h1pos, abs_of_pos h2pos, abs_of_pos h3pos] using hlog
    linarith
  -- Eliminate v = L₂ - L₃: determinant is x² + xy + y² = (x² + y² + z²)/2
  set u := L₁ - L₃
  set v := L₂ - L₃
  have hu_pos : 0 < u := by
    have h13 : |ι α₃| < |ι α₁| := lt_of_le_of_lt h23 h12
    have hlog13 : L₃ < L₁ := Real.log_lt_log h3pos h13
    linarith
  have hlin1 : x * u + y * v = 0 := by
    have hz : z = -(x + y) := by linarith
    have : x * u + y * v = x * L₁ + y * L₂ + (-(x + y)) * L₃ := by unfold u v; ring
    rw [this, ← hz]; exact heq1
  have hlin2 : -(x + y) * u + x * v = 0 := by
    have hz : z = -(x + y) := by linarith
    have : -(x + y) * u + x * v = (-(x + y)) * L₁ + x * L₂ + y * L₃ := by unfold u v; ring
    rw [this, ← hz]; exact heq2
  have hdet : (x ^ 2 + x * y + y ^ 2) * u = 0 := by
    have : (x ^ 2 + x * y + y ^ 2) * u = x * (x * u + y * v) - y * (-(x + y) * u + x * v) := by
      ring
    rw [this, hlin1, hlin2]; ring
  have hquad0 : x ^ 2 + x * y + y ^ 2 = 0 := (mul_eq_zero.mp hdet).resolve_right hu_pos.ne'
  have hsumsq : x ^ 2 + y ^ 2 + (x + y) ^ 2 = 0 := by linarith
  have hx0 : x = 0 := by nlinarith
  have hy0 : y = 0 := by nlinarith
  have hz0 : z = 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast (show (e₁ : ℝ) = 0 from hx0)
  · exact_mod_cast (show (e₂ : ℝ) = 0 from hy0)
  · exact_mod_cast (show (e₃ : ℝ) = 0 from hz0)

/-- Corollary of Lemma 2.1: in the `Δ > 0` cubic case, distinct homogeneous monomials
of the same degree have strictly distinct exponential growth rates. -/
theorem distinct_monomial_rates_real_cubic {K : Type*} [Field K]
    (ι : K →+* ℝ) (σ : K ≃+* K) {α₁ α₂ α₃ : K}
    (hσ1 : σ α₁ = α₂) (hσ2 : σ α₂ = α₃) (hσ3 : σ α₃ = α₁)
    (h12 : |ι α₂| < |ι α₁|) (h23 : |ι α₃| ≤ |ι α₂|) (h3pos : 0 < |ι α₃|)
    {i₁ i₂ i₃ j₁ j₂ j₃ : ℕ} (hdeg : i₁ + i₂ + i₃ = j₁ + j₂ + j₃)
    (hne : (i₁, i₂, i₃) ≠ (j₁, j₂, j₃)) :
    |ι α₁| ^ i₁ * |ι α₂| ^ i₂ * |ι α₃| ^ i₃ ≠
      |ι α₁| ^ j₁ * |ι α₂| ^ j₂ * |ι α₃| ^ j₃ := by
  intro heq
  have h1pos : 0 < |ι α₁| := lt_trans h3pos (lt_of_le_of_lt h23 h12)
  have h2pos : 0 < |ι α₂| := lt_of_lt_of_le h3pos h23
  have hsum : ((i₁ : ℤ) - j₁) + ((i₂ : ℤ) - j₂) + ((i₃ : ℤ) - j₃) = 0 := by omega
  have hres : |ι α₁| ^ ((i₁ : ℤ) - j₁) * |ι α₂| ^ ((i₂ : ℤ) - j₂) * |ι α₃| ^ ((i₃ : ℤ) - j₃) = 1 := by
    rw [zpow_sub₀ h1pos.ne', zpow_sub₀ h2pos.ne', zpow_sub₀ h3pos.ne']
    simp only [zpow_natCast]
    have hden_ne : |ι α₁| ^ j₁ * |ι α₂| ^ j₂ * |ι α₃| ^ j₃ ≠ 0 := by positivity
    calc
      |ι α₁| ^ i₁ / |ι α₁| ^ j₁ * (|ι α₂| ^ i₂ / |ι α₂| ^ j₂) * (|ι α₃| ^ i₃ / |ι α₃| ^ j₃)
          = (|ι α₁| ^ i₁ * |ι α₂| ^ i₂ * |ι α₃| ^ i₃) /
              (|ι α₁| ^ j₁ * |ι α₂| ^ j₂ * |ι α₃| ^ j₃) := by ring
      _ = 1 := by rw [heq, div_self hden_ne]
  obtain ⟨h1, h2, h3⟩ :=
    galois_nonresonance_real_cubic ι σ hσ1 hσ2 hσ3 h12 h23 h3pos hsum hres
  apply hne
  ext <;> dsimp <;> omega

/-- **Lemma 2.2 (Complex-Conjugate Cubic Galois Non-Resonance, `Δ < 0`)**:
Let `K` be a field with a complex embedding `ι : K →+* ℂ` and a Galois 3-cycle
`σ : K ≃+* K` with `σ α₁ = α₂`, `σ α₂ = α₃`, `σ α₃ = α₁`, such that
`‖ι α₁‖ > ‖ι α₂‖ = ‖ι α₃‖ > 0`.
Then:
1. `α₂ / α₃` is NOT a root of unity (`∀ k ≥ 1, (α₂ / α₃)^k ≠ 1`);
2. A homogeneous norm product `‖ι α₁‖^e₁ · ‖ι α₂‖^e₂ · ‖ι α₃‖^e₃ = 1` (`e₁ + e₂ + e₃ = 0`)
   holds if and only if `e₁ = 0`. -/
theorem galois_nonresonance_complex_cubic {K : Type*} [Field K]
    (ι : K →+* ℂ) (σ : K ≃+* K) {α₁ α₂ α₃ : K}
    (hσ1 : σ α₁ = α₂) (hσ2 : σ α₂ = α₃) (_hσ3 : σ α₃ = α₁)
    (h12 : ‖ι α₂‖ < ‖ι α₁‖) (h23 : ‖ι α₂‖ = ‖ι α₃‖) (h3pos : 0 < ‖ι α₃‖) :
    (∀ k : ℕ, 1 ≤ k → (α₂ / α₃) ^ k ≠ 1) ∧
    (∀ e₁ e₂ e₃ : ℤ, e₁ + e₂ + e₃ = 0 →
      (‖ι α₁‖ ^ e₁ * ‖ι α₂‖ ^ e₂ * ‖ι α₃‖ ^ e₃ = 1 ↔ e₁ = 0)) := by
  have h2pos : 0 < ‖ι α₂‖ := by linarith
  have h1pos : 0 < ‖ι α₁‖ := lt_trans h2pos h12
  have hα3_ne : α₃ ≠ 0 := by
    intro h0; subst h0; simp at h3pos
  refine ⟨?_, ?_⟩
  · intro k hk hpow1
    have hpow_eq : α₂ ^ k = α₃ ^ k := by
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero k hα3_ne)] at hpow1
      exact hpow1
    -- Apply σ⁻¹: since σ α₁ = α₂ and σ α₂ = α₃, we get α₁^k = α₂^k
    have hσinv2 : σ.symm α₂ = α₁ := by rw [← hσ1, RingEquiv.symm_apply_apply]
    have hσinv3 : σ.symm α₃ = α₂ := by rw [← hσ2, RingEquiv.symm_apply_apply]
    have h12_eq : α₁ ^ k = α₂ ^ k := by
      have h := congrArg σ.symm hpow_eq
      rw [map_pow, map_pow, hσinv2, hσinv3] at h
      exact h
    have hnorm_eq : ‖ι α₁‖ ^ k = ‖ι α₂‖ ^ k := by
      have h := congrArg (fun x => ‖ι x‖) h12_eq
      simpa only [map_pow, norm_pow] using h
    have hlt : ‖ι α₂‖ ^ k < ‖ι α₁‖ ^ k := pow_lt_pow_left₀ h12 h2pos.le (by omega)
    linarith
  · intro e₁ e₂ e₃ hsum
    have hrewrite : ‖ι α₁‖ ^ e₁ * ‖ι α₂‖ ^ e₂ * ‖ι α₃‖ ^ e₃ = (‖ι α₁‖ / ‖ι α₂‖) ^ e₁ := by
      rw [← h23, mul_assoc, ← zpow_add₀ h2pos.ne']
      have he23 : e₂ + e₃ = -e₁ := by omega
      rw [he23, zpow_neg, div_zpow, div_eq_mul_inv]
    rw [hrewrite]
    constructor
    · intro h1
      have hratio_gt1 : 1 < ‖ι α₁‖ / ‖ι α₂‖ := (one_lt_div h2pos).mpr h12
      have hlog := congrArg Real.log h1
      rw [Real.log_zpow, Real.log_one] at hlog
      have hlog_pos : 0 < Real.log (‖ι α₁‖ / ‖ι α₂‖) := Real.log_pos hratio_gt1
      have he1_R : (e₁ : ℝ) = 0 := (mul_eq_zero.mp hlog).resolve_right hlog_pos.ne'
      exact_mod_cast he1_R
    · intro he1
      subst he1
      simp

/-! ## Step 2: Effective Zero-Cutoffs on Exceptional Curves (`Δ > 0` and `Δ < 0`) -/

/-- **Lemma 2.3 (Effective Zero-Cutoff with Unique Dominant Monomial — `Δ > 0`, Zero Baker)**:
If a finite exponential sum `∑_{m ∈ M} a_m · λ_m^n` (`a_m ∈ ℂ`, `λ_m > 0`) has a strictly
dominant term `m₀ ∈ M` (`a_{m₀} ≠ 0` and `∀ m ∈ M, m ≠ m₀ → λ_m < λ_{m₀}`), then there is
an **explicit computable `N₀`** such that the sum is nonzero for every `n > N₀`. -/
theorem dominant_monomial_effective_zero_bound {ι : Type*} [DecidableEq ι]
    (M : Finset ι) (a : ι → ℂ) (lam : ι → ℝ) (m₀ : ι)
    (hm₀ : m₀ ∈ M) (ha₀ : a m₀ ≠ 0) (hlam_pos : ∀ m ∈ M, 0 < lam m)
    (hdom : ∀ m ∈ M, m ≠ m₀ → lam m < lam m₀) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ < n →
      ∑ m ∈ M, a m * ((lam m : ℂ) ^ n) ≠ 0 := by
  set M' := M.erase m₀
  have hlam₀_pos : 0 < lam m₀ := hlam_pos m₀ hm₀
  by_cases hM' : M' = ∅
  · refine ⟨0, fun n _ => ?_⟩
    have hsplit := Finset.add_sum_erase M (fun m => a m * ((lam m : ℂ) ^ n)) hm₀
    rw [← hsplit]
    have hempty : ∑ m ∈ M.erase m₀, a m * ((lam m : ℂ) ^ n) = 0 := by
      change ∑ m ∈ M', _ = 0
      rw [hM', Finset.sum_empty]
    rw [hempty, add_zero]
    refine mul_ne_zero ha₀ (pow_ne_zero n ?_)
    exact_mod_cast hlam₀_pos.ne'
  · have hM'_nonempty : M'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hM'
    set ρ : ℝ := M'.sup' hM'_nonempty (fun m => lam m / lam m₀)
    have hρ_pos : 0 < ρ := by
      obtain ⟨m₁, hm₁⟩ := hM'_nonempty
      have hm₁_M : m₁ ∈ M := Finset.mem_of_mem_erase hm₁
      have hpos1 : 0 < lam m₁ / lam m₀ := div_pos (hlam_pos m₁ hm₁_M) hlam₀_pos
      exact lt_of_lt_of_le hpos1 (Finset.le_sup' (fun m => lam m / lam m₀) hm₁)
    have hρ_lt1 : ρ < 1 := by
      rw [Finset.sup'_lt_iff]
      intro m hm
      have hne : m ≠ m₀ := Finset.ne_of_mem_erase hm
      have hmM : m ∈ M := Finset.mem_of_mem_erase hm
      exact (div_lt_one hlam₀_pos).mpr (hdom m hmM hne)
    set S_tail : ℝ := ∑ m ∈ M', ‖a m‖
    have hStail_nonneg : 0 ≤ S_tail := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have ha0_pos : 0 < ‖a m₀‖ := norm_pos_iff.mpr ha₀
    have hlogρ_neg : Real.log ρ < 0 := Real.log_neg hρ_pos hρ_lt1
    have hden_pos : 0 < -Real.log ρ := by linarith
    set T : ℝ := (Real.log ((S_tail + 1) / ‖a m₀‖)) / (-Real.log ρ)
    refine ⟨⌈max 0 T⌉₊, fun n hn => ?_⟩
    have hn_gt_T : T < (n : ℝ) := by
      have h1 : max 0 T ≤ (⌈max 0 T⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈max 0 T⌉₊ : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hn
      linarith [le_max_right 0 T]
    have hρn_lt : ρ ^ n < ‖a m₀‖ / (S_tail + 1) := by
      have hmul : Real.log ((S_tail + 1) / ‖a m₀‖) < (n : ℝ) * (-Real.log ρ) :=
        (div_lt_iff₀ hden_pos).mp hn_gt_T
      have hlog_lt : Real.log (ρ ^ n) < Real.log (‖a m₀‖ / (S_tail + 1)) := by
        rw [Real.log_pow, Real.log_div ha0_pos.ne' (by positivity)]
        rw [Real.log_div (by positivity) ha0_pos.ne'] at hmul
        linarith
      exact (Real.log_lt_log_iff (pow_pos hρ_pos n) (div_pos ha0_pos (by positivity))).mp hlog_lt
    -- Divide the sum by (lam m₀)^n and apply the reverse triangle inequality
    intro hsum0
    have hsplit := Finset.add_sum_erase M (fun m => a m * ((lam m : ℂ) ^ n)) hm₀
    rw [hsum0] at hsplit
    have hneg : a m₀ * ((lam m₀ : ℂ) ^ n) = -∑ m ∈ M', a m * ((lam m : ℂ) ^ n) :=
      eq_neg_of_add_eq_zero_left hsplit
    have hnorm_eq : ‖a m₀‖ * (lam m₀) ^ n = ‖∑ m ∈ M', a m * ((lam m : ℂ) ^ n)‖ := by
      have h := congrArg norm hneg
      rw [norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hlam₀_pos.le] at h
      exact h
    have htail_le : ‖∑ m ∈ M', a m * ((lam m : ℂ) ^ n)‖ ≤ S_tail * (ρ * lam m₀) ^ n := by
      calc
        ‖∑ m ∈ M', a m * ((lam m : ℂ) ^ n)‖
            ≤ ∑ m ∈ M', ‖a m * ((lam m : ℂ) ^ n)‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ M', ‖a m‖ * (ρ * lam m₀) ^ n := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hmM : m ∈ M := Finset.mem_of_mem_erase hm
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hlam_pos m hmM).le]
            refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hlam_pos m hmM).le ?_ n) (norm_nonneg _)
            have hle : lam m / lam m₀ ≤ ρ := Finset.le_sup' (fun k => lam k / lam m₀) hm
            exact (div_le_iff₀ hlam₀_pos).mp hle
        _ = S_tail * (ρ * lam m₀) ^ n := by rw [← Finset.sum_mul]
    rw [mul_pow] at htail_le
    have h1 : ‖a m₀‖ * (lam m₀) ^ n ≤ S_tail * ρ ^ n * (lam m₀) ^ n := by
      linarith
    have h2 : ‖a m₀‖ ≤ S_tail * ρ ^ n :=
      le_of_mul_le_mul_right h1 (pow_pos hlam₀_pos n)
    have h3 : S_tail * ρ ^ n < (S_tail + 1) * (‖a m₀‖ / (S_tail + 1)) := by
      calc S_tail * ρ ^ n ≤ (S_tail + 1) * ρ ^ n :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hρ_pos.le n)
        _ < (S_tail + 1) * (‖a m₀‖ / (S_tail + 1)) :=
            mul_lt_mul_of_pos_left hρn_lt (by positivity)
    have hcancel : (S_tail + 1) * (‖a m₀‖ / (S_tail + 1)) = ‖a m₀‖ := by
      field_simp
    linarith

/-- Elementary exponential-beats-polynomial bound: for `0 < θ < 1`, `A > 0`, and `E : ℕ`,
there is an explicit `N₀` such that `A · n^E · θ^n < 1` for all `n > N₀`. -/
lemma exp_decay_beats_poly {θ A : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hA : 0 < A) (E : ℕ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ < n → A * (n : ℝ) ^ E * θ ^ n < 1 := by
  have hlog_pos : 0 < -Real.log θ := by
    have := Real.log_neg hθ0 hθ1
    linarith
  set δ := -Real.log θ
  -- Use Real.pow_div_factorial_le_exp: (δ * n)^(E + 1) / (E + 1)! ≤ exp(δ * n) = θ^(-n)
  set C : ℝ := A * ((Nat.factorial (E + 1) : ℝ) / δ ^ (E + 1))
  refine ⟨⌈max 0 C⌉₊, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hC_lt_n : C < (n : ℝ) := by
    have h1 : max 0 C ≤ (⌈max 0 C⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈max 0 C⌉₊ : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hn
    linarith [le_max_right 0 C]
  have hexp_ge : (δ * (n : ℝ)) ^ (E + 1) / (Nat.factorial (E + 1) : ℝ) ≤ Real.exp (δ * (n : ℝ)) :=
    Real.pow_div_factorial_le_exp (δ * (n : ℝ)) (mul_nonneg hlog_pos.le hn_pos.le) (E + 1)
  have hθ_inv : Real.exp (δ * (n : ℝ)) = (θ ^ n)⁻¹ := by
    have h1 : θ ^ n = Real.exp ((n : ℝ) * Real.log θ) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hθ0, mul_comm]
    rw [h1, ← Real.exp_neg]
    congr 1
    unfold δ
    ring
  rw [hθ_inv] at hexp_ge
  have hfact_pos : (0 : ℝ) < (Nat.factorial (E + 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hδpow_pos : (0 : ℝ) < δ ^ (E + 1) := pow_pos hlog_pos _
  have hθn_le : θ ^ n ≤ (Nat.factorial (E + 1) : ℝ) / (δ * (n : ℝ)) ^ (E + 1) := by
    have hpos_lhs : 0 < (δ * (n : ℝ)) ^ (E + 1) / (Nat.factorial (E + 1) : ℝ) := by positivity
    have hinv := (inv_le_inv₀ (inv_pos.mpr (pow_pos hθ0 n)) hpos_lhs).mpr hexp_ge
    simpa [inv_inv, inv_div] using hinv
  have hprod : A * (n : ℝ) ^ E * θ ^ n ≤ C / (n : ℝ) := by
    calc
      A * (n : ℝ) ^ E * θ ^ n
          ≤ A * (n : ℝ) ^ E * ((Nat.factorial (E + 1) : ℝ) / (δ * (n : ℝ)) ^ (E + 1)) :=
            mul_le_mul_of_nonneg_left hθn_le (by positivity)
      _ = C / (n : ℝ) := by
            unfold C
            rw [mul_pow, pow_succ, pow_succ]
            field_simp
  have hdiv_lt1 : C / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr hC_lt_n
  linarith

/-- **Lemma 2.4 (Effective Zero-Cutoff in Complex-Conjugate Case — `Δ < 0`, 2-Log Baker)**:
Suppose an exponential sequence `F_n = P_0(ζ^n) · R^n + tail_n` splits into:
- a dominant shell `P_0(ζ^n) = lead · ∏_{ρ ∈ roots} (ζ^n - ρ)` with `lead ≠ 0`, `R > 0`,
- a 2-logarithm Baker lower bound `∀ ρ ∈ roots, ∀ n ≥ 1, ‖ζ^n - ρ‖ ≥ C₁ / n^C₂`
  (applicable because `ζ = α₂/α₃` is not a root of unity by Lemma 2.2),
- and an exponentially smaller subdominant tail `‖tail_n‖ ≤ B · (θ · R)^n` (`0 < θ < 1`).
Then there is an **explicit effective `N₀`** such that `F_n ≠ 0` for all `n > N₀`. -/
theorem complex_dominant_layer_effective_zero_bound
    (F tail : ℕ → ℂ) (ζ lead : ℂ) (roots : List ℂ) (R θ B C₁ : ℝ) (C₂ : ℕ)
    (hlead : lead ≠ 0) (hR : 0 < R) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hB : 0 ≤ B)
    (hC₁ : 0 < C₁)
    (hdecomp : ∀ n : ℕ, F n = (lead * (roots.map (fun ρ => ζ ^ n - ρ)).prod) * ((R : ℂ) ^ n) + tail n)
    (hbaker : ∀ ρ ∈ roots, ∀ n : ℕ, 1 ≤ n → C₁ / (n : ℝ) ^ C₂ ≤ ‖ζ ^ n - ρ‖)
    (htail : ∀ n : ℕ, ‖tail n‖ ≤ B * (θ * R) ^ n) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ < n → F n ≠ 0 := by
  have hlead_pos : 0 < ‖lead‖ := norm_pos_iff.mpr hlead
  set r := roots.length
  set A : ℝ := (B + 1) / (‖lead‖ * C₁ ^ r)
  have hA_pos : 0 < A := by positivity
  obtain ⟨N₁, hN₁⟩ := exp_decay_beats_poly hθ0 hθ1 hA_pos (r * C₂)
  refine ⟨max 1 N₁, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_gt : N₁ < n := lt_of_le_of_lt (le_max_right 1 N₁) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Lower bound the product over roots via the Baker bound
  have hprod_ge : (C₁ / (n : ℝ) ^ C₂) ^ r ≤ ‖(roots.map (fun ρ => ζ ^ n - ρ)).prod‖ := by
    have haux : ∀ L : List ℂ,
        (∀ ρ ∈ L, C₁ / (n : ℝ) ^ C₂ ≤ ‖ζ ^ n - ρ‖) →
        (C₁ / (n : ℝ) ^ C₂) ^ L.length ≤ ‖(L.map (fun ρ => ζ ^ n - ρ)).prod‖ := by
      intro L hL
      induction L with
      | nil => simp
      | cons ρ rest ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, norm_mul, pow_succ']
        have hhead := hL ρ (List.mem_cons_self ..)
        have htail' := ih fun x hx => hL x (List.mem_cons_of_mem ρ hx)
        exact mul_le_mul hhead htail' (by positivity) (norm_nonneg _)
    exact haux roots fun ρ hρ => hbaker ρ hρ n hn1
  have hdom_ge : ‖lead‖ * (C₁ / (n : ℝ) ^ C₂) ^ r * R ^ n ≤
      ‖(lead * (roots.map (fun ρ => ζ ^ n - ρ)).prod) * ((R : ℂ) ^ n)‖ := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_ge hlead_pos.le) (pow_nonneg hR.le n)
  have hbeat := hN₁ n hn_gt
  have htail_lt : B * (θ * R) ^ n < ‖lead‖ * (C₁ / (n : ℝ) ^ C₂) ^ r * R ^ n := by
    rw [mul_pow]
    have hB_le : B * θ ^ n < ‖lead‖ * (C₁ / (n : ℝ) ^ C₂) ^ r := by
      have h1 : B * θ ^ n ≤ (B + 1) * θ ^ n :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hθ0.le n)
      have h2 : (B + 1) * θ ^ n < ‖lead‖ * (C₁ / (n : ℝ) ^ C₂) ^ r := by
        rw [div_pow, ← pow_mul]
        have hden_pos : (0 : ℝ) < ‖lead‖ * C₁ ^ r := by positivity
        have hnpow_pos : (0 : ℝ) < (n : ℝ) ^ (r * C₂) := by positivity
        have h3 : (B + 1) / (‖lead‖ * C₁ ^ r) * (n : ℝ) ^ (r * C₂) * θ ^ n < 1 := hbeat
        rw [mul_comm r C₂] at h3
        rw [mul_comm C₂ r] at h3
        have h4 : (B + 1) * θ ^ n * (n : ℝ) ^ (r * C₂) < ‖lead‖ * C₁ ^ r := by
          have := mul_lt_mul_of_pos_right h3 hden_pos
          have hlhs : (B + 1) / (‖lead‖ * C₁ ^ r) * (n : ℝ) ^ (r * C₂) * θ ^ n * (‖lead‖ * C₁ ^ r) =
              (B + 1) * θ ^ n * (n : ℝ) ^ (r * C₂) := by field_simp
          linarith
        have h5 : (B + 1) * θ ^ n < (‖lead‖ * C₁ ^ r) / (n : ℝ) ^ (r * C₂) :=
          (lt_div_iff₀ hnpow_pos).mpr h4
        have heq : (‖lead‖ * C₁ ^ r) / (n : ℝ) ^ (r * C₂) = ‖lead‖ * (C₁ ^ r / (n : ℝ) ^ (C₂ * r)) := by
          rw [mul_comm r C₂]; ring
        linarith
      linarith
    simpa [mul_assoc] using mul_lt_mul_of_pos_right hB_le (pow_pos hR n)
  intro hF0
  have hde := hdecomp n
  rw [hF0] at hde
  have hnorm_eq : ‖(lead * (roots.map (fun ρ => ζ ^ n - ρ)).prod) * ((R : ℂ) ^ n)‖ = ‖tail n‖ := by
    have hneg : (lead * (roots.map (fun ρ => ζ ^ n - ρ)).prod) * ((R : ℂ) ^ n) = -tail n :=
      eq_neg_of_add_eq_zero_left hde.symm
    rw [hneg, norm_neg]
  have ht := htail n
  linarith

/-! ## Step 3: Exact `S₀`-Powerful Radical Ledger -/

/-- **Lemma 2.5 (Exact `S₀`-Powerful Truncated-Radical Bound)**:
If `z ∈ ℤ` is `S₀`-powerful (`z ≠ 0` and every prime `p ∉ S₀` dividing `|z|` satisfies `p² ∣ |z|`),
then `log(intRadical z) ≤ (1 / 2) · log |z| + log(∏_{p ∈ S₀, p prime} p)`. -/
theorem spowerful_radical_log_bound (S₀ : Finset ℕ) {z : ℤ} (hpow : IsSPowerful S₀ z) :
    Real.log (intRadical z : ℝ) ≤
      (1 / 2 : ℝ) * Real.log (z.natAbs : ℝ) +
        Real.log (((S₀.filter Nat.Prime).prod id : ℕ) : ℝ) := by
  have hz_pos : 0 < z.natAbs := Int.natAbs_pos.mpr hpow.1
  set P := z.natAbs.primeFactors
  set A := P.filter (fun p => p ∈ S₀)
  set B := P.filter (fun p => p ∉ S₀)
  have hrad_split : intRadical z = A.prod id * B.prod id := by
    unfold intRadical radical
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_filter]
      intro p _ hp hnp
      exact hnp hp
    have hunion : A ∪ B = P := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, A, B]
      tauto
    rw [← Finset.prod_union hdisj, hunion]
  have hA_le : A.prod id ≤ (S₀.filter Nat.Prime).prod id := by
    have hsub : A ⊆ S₀.filter Nat.Prime := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hp'.2, Nat.prime_of_mem_primeFactors hp'.1⟩
    have hdvd : A.prod id ∣ (S₀.filter Nat.Prime).prod id :=
      Finset.prod_dvd_prod_of_subset _ _ _ hsub
    have hposS : 0 < (S₀.filter Nat.Prime).prod id :=
      Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
    exact Nat.le_of_dvd hposS hdvd
  have hB_sq_le : (B.prod id) ^ 2 ≤ z.natAbs := by
    have hdvd : (B.prod id) ^ 2 ∣ z.natAbs := by
      refine finset_prod_pow_dvd_of_prime ?_ ?_
      · intro p hp
        exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      · intro p hp
        have hp' := Finset.mem_filter.mp hp
        exact hpow.2 p (Nat.prime_of_mem_primeFactors hp'.1) hp'.2
          (Nat.dvd_of_mem_primeFactors hp'.1)
    exact Nat.le_of_dvd hz_pos hdvd
  have hsq_nat : (intRadical z) ^ 2 ≤ ((S₀.filter Nat.Prime).prod id) ^ 2 * z.natAbs := by
    rw [hrad_split, mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hA_le 2) hB_sq_le
  have hrad_pos : (0 : ℝ) < (intRadical z : ℝ) := Nat.cast_pos.mpr (radical_pos _)
  have hS_pos : (0 : ℝ) < (((S₀.filter Nat.Prime).prod id : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos)
  have hz_posR : (0 : ℝ) < (z.natAbs : ℝ) := Nat.cast_pos.mpr hz_pos
  have hsq_real : ((intRadical z : ℝ) ^ 2) ≤
      (((S₀.filter Nat.Prime).prod id : ℕ) : ℝ) ^ 2 * (z.natAbs : ℝ) := by
    exact_mod_cast hsq_nat
  have hlog := Real.log_le_log (pow_pos hrad_pos 2) hsq_real
  rw [Real.log_pow, Real.log_mul (pow_pos hS_pos 2).ne' hz_posR.ne', Real.log_pow] at hlog
  rw [Nat.cast_ofNat] at hlog
  linarith

/-! ## Step 4: Master Effective Finiteness Theorem for Ternary LRS -/

/-- **Master Theorem 2.6 (Effective Finiteness of `S₀`-Powerful Terms in Ternary LRS)**:
Given a non-degenerate ternary LRS `u : ℕ → ℤ` with dominant root radius `R₁ > 1`:
- height lower bound `h_x n ≥ n · log R₁ - C_h` on the projective orbit `x_n ∈ ℙ²`,
- recurrence growth upper bound `|u_n| ≤ B_u · R₁^n`,
- Effective Truncated Vojta on `(ℙ², L₀ + L₁ + L₂ + L₃)` at `ε = 1/4` off a finite
  computable family `Z` of exceptional algebraic curves (`(3/4) h_x n ≤ log(intRadical(u n)) + C_V`),
- and effective zero-cutoffs on every exceptional curve `i ∈ Z` (supplied by Lemma 2.3 in
  the `Δ > 0` case with zero Baker, or by Lemma 2.4 in the `Δ < 0` case with 2-log Baker),
there exists an **explicit computable `N_eff`** such that for all `n > N_eff`,
`u n` is NOT `S₀`-powerful. -/
theorem ternary_lrs_effective_finiteness {ι : Type*}
    (u : ℕ → ℤ) (h_x : ℕ → ℝ) (S₀ : Finset ℕ)
    (R₁ B_u C_h C_V : ℝ) (hR₁ : 1 < R₁) (hBu : 0 < B_u)
    (Z : Finset ι) (onCurve : ι → ℕ → Prop)
    (hheight : ∀ n : ℕ, (n : ℝ) * Real.log R₁ - C_h ≤ h_x n)
    (hgrowth : ∀ n : ℕ, ((u n).natAbs : ℝ) ≤ B_u * R₁ ^ n)
    (hvojta : ∀ n : ℕ, (∀ i ∈ Z, ¬ onCurve i n) →
      (3 / 4 : ℝ) * h_x n ≤ Real.log (intRadical (u n) : ℝ) + C_V)
    (hZ_eff : ∀ i ∈ Z, ∃ N_i : ℕ, ∀ n : ℕ, N_i < n → ¬ onCurve i n) :
    ∃ N_eff : ℕ, ∀ n : ℕ, N_eff < n → ¬ IsSPowerful S₀ (u n) := by
  classical
  -- Step A: Combine the effective cutoffs across all curves i ∈ Z
  have hZ_bound : ∃ N_Z : ℕ, ∀ n : ℕ, N_Z < n → ∀ i ∈ Z, ¬ onCurve i n := by
    choose fN hfN using fun i (hi : i ∈ Z) => hZ_eff i hi
    refine ⟨Z.attach.sup (fun x => fN x.1 x.2), fun n hn i hi => ?_⟩
    have hle : fN i hi ≤ Z.attach.sup (fun x => fN x.1 x.2) :=
      Finset.le_sup (f := fun x : {x // x ∈ Z} => fN x.1 x.2) (Finset.mem_attach Z ⟨i, hi⟩)
    exact hfN i hi n (lt_of_le_of_lt hle hn)
  obtain ⟨N_Z, hNZ⟩ := hZ_bound
  -- Step B: Compute the explicit Vojta cutoff N_V from the 3/4 - 1/2 = 1/4 surplus
  have hlogR₁_pos : 0 < Real.log R₁ := Real.log_pos hR₁
  set P_S : ℝ := (((S₀.filter Nat.Prime).prod id : ℕ) : ℝ)
  set K_tot : ℝ := (1 / 2 : ℝ) * Real.log B_u + Real.log P_S + C_V + (3 / 4 : ℝ) * C_h
  set N_V : ℕ := ⌈max 0 (4 * K_tot / Real.log R₁)⌉₊
  refine ⟨max N_Z N_V, fun n hn hpow => ?_⟩
  have hn_Z : N_Z < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hn_V : N_V < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hoff : ∀ i ∈ Z, ¬ onCurve i n := hNZ n hn_Z
  have hV := hvojta n hoff
  have hh := hheight n
  have hrad := spowerful_radical_log_bound S₀ hpow
  have hu_pos : (0 : ℝ) < ((u n).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr hpow.1)
  have hlog_u : Real.log ((u n).natAbs : ℝ) ≤ Real.log B_u + (n : ℝ) * Real.log R₁ := by
    have h1 := Real.log_le_log hu_pos (hgrowth n)
    rw [Real.log_mul hBu.ne' (pow_pos (by linarith) n).ne', Real.log_pow] at h1
    exact h1
  have hsurplus : (1 / 4 : ℝ) * ((n : ℝ) * Real.log R₁) ≤ K_tot := by
    unfold K_tot P_S
    linarith
  have hn_gt_bound : 4 * K_tot / Real.log R₁ < (n : ℝ) := by
    have h1 : max 0 (4 * K_tot / Real.log R₁) ≤ (N_V : ℝ) := Nat.le_ceil _
    have h2 : (N_V : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hn_V
    linarith [le_max_right 0 (4 * K_tot / Real.log R₁)]
  have hcontra : 4 * K_tot < (n : ℝ) * Real.log R₁ := (div_lt_iff₀ hlogR₁_pos).mp hn_gt_bound
  linarith

/-- Any nonzero perfect power `± y^m` (`m ≥ 2`) is `∅`-powerful. -/
lemma isSPowerful_empty_of_perfect_power {z y : ℤ} {m : ℕ}
    (hz : z ≠ 0) (hm : 2 ≤ m) (heq : z.natAbs = y.natAbs ^ m) :
    IsSPowerful ∅ z := by
  refine ⟨hz, fun p hp _ hdvd => ?_⟩
  rw [heq] at hdvd ⊢
  have hpy : p ∣ y.natAbs := hp.dvd_of_dvd_pow hdvd
  exact dvd_trans (pow_dvd_pow_of_dvd hpy 2) (pow_dvd_pow y.natAbs hm)

/-- **Corollary 2.7 (Effective Finiteness of Perfect Powers `u_n = ±y^m`, `m ≥ 2` varying)**:
Under the same hypotheses of Theorem 2.6 (with `S₀ = ∅`), there is an explicit computable
`N_eff` such that for all `n > N_eff`, `|u_n|` is never equal to `|y|^m` for any integer `y`
and any exponent `m ≥ 2`. -/
theorem ternary_lrs_effective_perfect_powers {ι : Type*}
    (u : ℕ → ℤ) (h_x : ℕ → ℝ)
    (R₁ B_u C_h C_V : ℝ) (hR₁ : 1 < R₁) (hBu : 0 < B_u)
    (Z : Finset ι) (onCurve : ι → ℕ → Prop)
    (hheight : ∀ n : ℕ, (n : ℝ) * Real.log R₁ - C_h ≤ h_x n)
    (hgrowth : ∀ n : ℕ, ((u n).natAbs : ℝ) ≤ B_u * R₁ ^ n)
    (hvojta : ∀ n : ℕ, (∀ i ∈ Z, ¬ onCurve i n) →
      (3 / 4 : ℝ) * h_x n ≤ Real.log (intRadical (u n) : ℝ) + C_V)
    (hZ_eff : ∀ i ∈ Z, ∃ N_i : ℕ, ∀ n : ℕ, N_i < n → ¬ onCurve i n) :
    ∃ N_eff : ℕ, ∀ n : ℕ, N_eff < n → u n ≠ 0 →
      ∀ (y : ℤ) (m : ℕ), 2 ≤ m → (u n).natAbs ≠ y.natAbs ^ m := by
  obtain ⟨N_eff, hN⟩ :=
    ternary_lrs_effective_finiteness u h_x ∅ R₁ B_u C_h C_V hR₁ hBu Z onCurve
      hheight hgrowth hvojta hZ_eff
  refine ⟨N_eff, fun n hn hne y m hm heq => ?_⟩
  exact hN n hn (isSPowerful_empty_of_perfect_power hne hm heq)

end ATGBreakthroughs.Path2
