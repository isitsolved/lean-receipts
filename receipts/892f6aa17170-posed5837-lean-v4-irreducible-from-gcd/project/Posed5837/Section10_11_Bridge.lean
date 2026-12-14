import Mathlib
import Posed5837.Section4_6
import Posed5837.Section7_11

/-!
# Posed5837 — Sections 10–11 Analytic Bridge to the Explicit Bound (Equation (8))

This file bridges the discriminant power-sum bound (`Section4_6.discriminant_power_sum_bound`)
and the telescoping coefficient series (`Section7_11.hasSum_mul_abs_coeffG`) directly into
`Section7_11.theorem2_explicit_E_bound`, proving Equation (8)
`E < 2^24 * L^2 * (log (2 * L))^3` from any putative monic integral factor `B` of the
trinomial `X^(N+1) - X^N - q^L` (Sections 10–11 of the note).
-/

open Polynomial Real Complex

namespace Posed5837

/-! ### Part 1: Elementary Real & Complex Bounds -/

/-- For `0 ≤ x ≤ Real.log 2`, we have `0 ≤ exp (2 * x) - 1 - 2 * x ≤ 8 * x ^ 2`. -/
lemma exp_two_sub_linear_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ Real.log 2) :
    0 ≤ Real.exp (2 * x) - 1 - 2 * x ∧ Real.exp (2 * x) - 1 - 2 * x ≤ 8 * x ^ 2 := by
  refine ⟨by linarith [Real.add_one_le_exp (2 * x)], ?_⟩
  -- Let g(t) = 8 * t^2 + 1 + 2 * t - exp(2 * t).
  -- g'(t) = 16 * t + 2 - 2 * exp(2 * t), g''(t) = 16 - 4 * exp(2 * t) ≥ 0 on [0, log 2].
  let g : ℝ → ℝ := fun t => 8 * t ^ 2 + 1 + 2 * t - Real.exp (2 * t)
  let g' : ℝ → ℝ := fun t => 16 * t + 2 - 2 * Real.exp (2 * t)
  let g'' : ℝ → ℝ := fun t => 16 - 4 * Real.exp (2 * t)
  have hg'_deriv : ∀ t : ℝ, HasDerivAt g' (g'' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 16 * s + 2) 16 t := by
      simpa using ((hasDerivAt_id t).const_mul 16).add_const 2
    have h2 : HasDerivAt (fun s : ℝ => 2 * Real.exp (2 * s)) (4 * Real.exp (2 * t)) t := by
      have h2s : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
        simpa using (hasDerivAt_id t).const_mul 2
      have hexp : HasDerivAt (fun s : ℝ => Real.exp (2 * s)) (Real.exp (2 * t) * 2) t :=
        (Real.hasDerivAt_exp (2 * t)).comp t h2s
      have hmul : HasDerivAt (fun s : ℝ => 2 * Real.exp (2 * s)) (2 * (Real.exp (2 * t) * 2)) t :=
        hexp.const_mul 2
      have hval : 2 * (Real.exp (2 * t) * 2) = 4 * Real.exp (2 * t) := by ring
      rwa [hval] at hmul
    simpa [g', g''] using h1.fun_sub h2
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 8 * s ^ 2 + 1 + 2 * s) (16 * t + 2) t := by
      have ha : HasDerivAt (fun s : ℝ => 8 * s ^ 2 + 1) (16 * t) t := by
        have hp : HasDerivAt (fun s : ℝ => 8 * s ^ 2) (8 * (2 * t ^ (2 - 1))) t :=
          (hasDerivAt_pow 2 t).const_mul 8
        have hval : 8 * (2 * t ^ (2 - 1)) = 16 * t := by ring
        rw [hval] at hp
        exact hp.add_const 1
      have hb : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
        simpa using (hasDerivAt_id t).const_mul 2
      exact ha.fun_add hb
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (2 * s)) (2 * Real.exp (2 * t)) t := by
      have h2s : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
        simpa using (hasDerivAt_id t).const_mul 2
      have hexp : HasDerivAt (fun s : ℝ => Real.exp (2 * s)) (Real.exp (2 * t) * 2) t :=
        (Real.hasDerivAt_exp (2 * t)).comp t h2s
      have hval : Real.exp (2 * t) * 2 = 2 * Real.exp (2 * t) := by ring
      rwa [hval] at hexp
    simpa [g, g'] using h1.fun_sub h2
  have hg''_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) (Real.log 2), 0 ≤ g'' t := by
    intro t ht
    have hle : Real.exp (2 * t) ≤ Real.exp (2 * Real.log 2) :=
      Real.exp_le_exp.mpr (by linarith [ht.2])
    have h4 : Real.exp (2 * Real.log 2) = 4 := by
      rw [show 2 * Real.log 2 = Real.log (2 ^ 2) by rw [Real.log_pow]; norm_num,
        Real.exp_log (by norm_num)]
      norm_num
    dsimp only [g'']; linarith
  have hg'_mono : MonotoneOn g' (Set.Icc (0 : ℝ) (Real.log 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.log 2))
      (fun t _ => (hg'_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hg'_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hg'_deriv t).deriv]
        exact hg''_nonneg t (interior_subset ht))
  have hg'_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) (Real.log 2), 0 ≤ g' t := by
    intro t ht
    have h0 : g' 0 = 0 := by simp [g']
    have hle := hg'_mono ⟨le_rfl, Real.log_nonneg (by norm_num)⟩ ht ht.1
    linarith
  have hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) (Real.log 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.log 2))
      (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hg_deriv t).deriv]
        exact hg'_nonneg t (interior_subset ht))
  have hg0 : g 0 = 0 := by simp [g]
  have hgx : g 0 ≤ g x := hg_mono ⟨le_rfl, Real.log_nonneg (by norm_num)⟩ ⟨hx0, hx2⟩ hx0
  dsimp only [g] at hgx hg0
  linarith

/-- Pointwise real-part identity: for any nonzero complex number `β`,
`β.re - (β⁻¹).re = (β⁻¹).re * (Real.exp (2 * Real.log ‖β‖) - 1)`. -/
lemma re_sub_inv_eq_re_inv_mul_exp {β : ℂ} (hβ : β ≠ 0) :
    β.re - (β⁻¹).re = (β⁻¹).re * (Real.exp (2 * Real.log ‖β‖) - 1) := by
  have hnorm_pos : 0 < ‖β‖ := norm_pos_iff.mpr hβ
  have hexp : Real.exp (2 * Real.log ‖β‖) = ‖β‖ ^ 2 := by
    rw [show 2 * Real.log ‖β‖ = Real.log (‖β‖ ^ 2) by rw [Real.log_pow]; norm_num,
      Real.exp_log (sq_pos_of_pos hnorm_pos)]
  rw [hexp, Complex.inv_re, Complex.normSq_eq_norm_sq]
  field_simp [hnorm_pos.ne']

/-- Bernoulli-type bound: if `2 ≤ d` and `ρ = √(1 - 1 / d)`, then for all `n : ℕ`,
`(d : ℝ) * (1 - ρ ^ n) ≤ n`. -/
lemma mul_one_sub_rho_pow_le {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    (d : ℝ) * (1 - (Real.sqrt (1 - 1 / (d : ℝ))) ^ n) ≤ (n : ℝ) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have h1md_nonneg : 0 ≤ 1 - 1 / (d : ℝ) := by
    have : 1 / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast (by omega : 1 ≤ d))
    linarith
  have h1md_le1 : 1 - 1 / (d : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (d : ℝ) := by positivity
    linarith
  set ρ : ℝ := Real.sqrt (1 - 1 / (d : ℝ))
  have hρ_nonneg : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ_le1 : ρ ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1md_le1
  have hρ2 : ρ ^ 2 = 1 - 1 / (d : ℝ) := Real.sq_sqrt h1md_nonneg
  have hbern : 1 - (n : ℝ) / (d : ℝ) ≤ (1 - 1 / (d : ℝ)) ^ n := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      have hsub : 1 - ((k + 1 : ℕ) : ℝ) / (d : ℝ) ≤ (1 - (k : ℝ) / (d : ℝ)) * (1 - 1 / (d : ℝ)) := by
        push_cast
        have hdiff : (1 - (k : ℝ) / (d : ℝ)) * (1 - 1 / (d : ℝ)) - (1 - ((k : ℝ) + 1) / (d : ℝ)) =
            ((k : ℝ) / (d : ℝ)) * (1 / (d : ℝ)) := by ring
        have hkn : 0 ≤ ((k : ℝ) / (d : ℝ)) * (1 / (d : ℝ)) := by positivity
        linarith
      exact hsub.trans (mul_le_mul_of_nonneg_right ih h1md_nonneg)
  have hpow_le : (ρ ^ 2) ^ n ≤ ρ ^ n := by
    apply pow_le_pow_left₀ (sq_nonneg ρ)
    nlinarith
  have h1 : 1 - ρ ^ n ≤ (n : ℝ) / (d : ℝ) := by
    rw [← hρ2] at hbern
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hd_pos.le
  rwa [mul_div_cancel₀ _ hd_pos.ne'] at h2

/-! ### Part 2: Taylor Expansion of `G(z) = (1 - Re z) * log ‖1 - z‖` (Section 10) -/

/-- The auxiliary function `G(z) = (1 - Re z) * log ‖1 - z‖` from Section 10. -/
noncomputable def funcG (z : ℂ) : ℝ :=
  (1 - z.re) * Real.log ‖1 - z‖

/-- Real-part Taylor series of `log ‖1 - z‖` for `‖z‖ < 1`. -/
lemma hasSum_re_pow_div_log {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => if n = 0 then (0 : ℝ) else (z ^ n).re / (n : ℝ)) (-Real.log ‖1 - z‖) := by
  have hC := Complex.hasSum_taylorSeries_neg_log hz
  have hR := Complex.reCLM.hasSum hC
  simp only [Complex.reCLM_apply] at hR
  have hre_log : (-(Complex.log (1 - z))).re = -Real.log ‖1 - z‖ := by
    rw [Complex.neg_re, Complex.log_re]
  rw [hre_log] at hR
  refine hR.congr_fun fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp
  · rw [if_neg hn]
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, Complex.div_ofReal_re]

/-- Real Taylor series `-log(1 - r) = ∑_{n ≥ 1} r^n / n` for `0 ≤ r < 1`. -/
lemma hasSum_real_pow_div_neg_log {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ => if n = 0 then (0 : ℝ) else r ^ n / (n : ℝ)) (-Real.log (1 - r)) := by
  have hz : ‖(r : ℂ)‖ < 1 := by rwa [Complex.norm_of_nonneg hr0]
  have h := hasSum_re_pow_div_log hz
  have hnorm : ‖(1 : ℂ) - (r : ℂ)‖ = 1 - r := by
    rw [show (1 : ℂ) - (r : ℂ) = ((1 - r : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (by linarith)]
  rw [hnorm] at h
  refine h.congr_fun fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn, ← Complex.ofReal_pow]

/-- **Section 10, Expansion of `G(z)`**: For `1 / 2 < ‖z‖ < 1`, there is a remainder `rem` with
`HasSum (fun n => coeffG n * (z ^ n).re) (funcG z - 1 / 2 + rem)` and
`|rem| ≤ (1 - ‖z‖ ^ 2) * (-Real.log (1 - ‖z‖))`. -/
theorem funcG_taylor_expansion {z : ℂ} (hz_lo : 1 / 2 < ‖z‖) (hz_hi : ‖z‖ < 1) :
    ∃ rem : ℝ,
      HasSum (fun n : ℕ => coeffG n * (z ^ n).re) (funcG z - 1 / 2 + rem) ∧
      |rem| ≤ (1 - ‖z‖ ^ 2) * (-Real.log (1 - ‖z‖)) := by
  have hz_pos : 0 < ‖z‖ := by linarith
  -- Base Taylor series S0(n) = (z^n).re / n for n ≥ 1, summing to -log ‖1 - z‖
  let S0 : ℕ → ℝ := fun n => if n = 0 then 0 else (z ^ n).re / (n : ℝ)
  have hS0 : HasSum S0 (-Real.log ‖1 - z‖) := hasSum_re_pow_div_log hz_hi
  -- Auxiliary series B(n) = (z^(n-1)).re / (2*n) for n ≥ 1
  let B : ℕ → ℝ := fun n => if n = 0 then 0 else (z ^ (n - 1)).re / (2 * (n : ℝ))
  have hB_bound : ∀ n : ℕ, |B n| ≤ if n = 0 then 0 else ‖z‖ ^ n / (n : ℝ) := by
    intro n
    by_cases hn : n = 0
    · simp [B, hn]
    · simp only [B, hn, ↓reduceIte]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hre_le : |(z ^ (n - 1)).re| ≤ ‖z‖ ^ (n - 1) := by
        calc |(z ^ (n - 1)).re| ≤ ‖z ^ (n - 1)‖ := Complex.abs_re_le_norm _
          _ = ‖z‖ ^ (n - 1) := norm_pow z (n - 1)
      have hpow_eq : ‖z‖ ^ n = ‖z‖ * ‖z‖ ^ (n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * n)]
      calc |(z ^ (n - 1)).re| / (2 * (n : ℝ))
          ≤ ‖z‖ ^ (n - 1) / (2 * (n : ℝ)) := div_le_div_of_nonneg_right hre_le (by positivity)
        _ ≤ (2 * ‖z‖ * ‖z‖ ^ (n - 1)) / (2 * (n : ℝ)) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            have h2z : 1 ≤ 2 * ‖z‖ := by linarith
            nlinarith [pow_nonneg hz_pos.le (n - 1)]
        _ = ‖z‖ ^ n / (n : ℝ) := by rw [hpow_eq]; field_simp [hn_pos.ne']
  have hdom : HasSum (fun n : ℕ => if n = 0 then 0 else ‖z‖ ^ n / (n : ℝ)) (-Real.log (1 - ‖z‖)) :=
    hasSum_real_pow_div_neg_log hz_pos.le hz_hi
  have hB_abs_summable : Summable (fun n : ℕ => |B n|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hB_bound hdom.summable
  have hB_summable : Summable B := hB_abs_summable.of_abs
  -- Auxiliary series V(n) = (z^(n+1)).re / (2*n) for n ≥ 1
  let V : ℕ → ℝ := fun n => if n = 0 then 0 else (z ^ (n + 1)).re / (2 * (n : ℝ))
  have hV_summable : Summable V := by
    have hV_bound : ∀ n : ℕ, |V n| ≤ ‖z‖ ^ n := by
      intro n
      by_cases hn : n = 0
      · simp [V, hn]
      · simp only [V, hn, ↓reduceIte]
        have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
        have hre_le : |(z ^ (n + 1)).re| ≤ ‖z‖ ^ (n + 1) := by
          calc |(z ^ (n + 1)).re| ≤ ‖z ^ (n + 1)‖ := Complex.abs_re_le_norm _
            _ = ‖z‖ ^ (n + 1) := norm_pow z (n + 1)
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * n)]
        calc |(z ^ (n + 1)).re| / (2 * (n : ℝ))
            ≤ ‖z‖ ^ (n + 1) / (2 * (n : ℝ)) := div_le_div_of_nonneg_right hre_le (by positivity)
          _ ≤ ‖z‖ ^ n / 1 := by
              rw [div_one, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * n), pow_succ]
              nlinarith [pow_nonneg hz_pos.le n]
          _ = ‖z‖ ^ n := div_one _
    exact (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hV_bound
      (summable_geometric_of_lt_one hz_pos.le hz_hi)).of_abs
  -- Combine: for all n : ℕ, (1 - z.re) * (-S0 n) + (1 - ‖z‖^2) * B n = -S0 n + V n + B n
  have hcomb_eq : ∀ n : ℕ,
      (1 - z.re) * (-S0 n) + (1 - ‖z‖ ^ 2) * B n = -S0 n + V n + B n := by
    intro n
    by_cases hn : n = 0
    · simp [S0, B, V, hn]
    · simp only [S0, B, V, hn, ↓reduceIte]
      have h2re := two_re_mul_re_pow z n (Nat.pos_of_ne_zero hn)
      have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      field_simp [hn_pos]
      linarith
  have hsum_lhs : HasSum (fun n => (1 - z.re) * (-S0 n) + (1 - ‖z‖ ^ 2) * B n)
      (funcG z + (1 - ‖z‖ ^ 2) * ∑' n, B n) := by
    have h1 : HasSum (fun n => (1 - z.re) * (-S0 n)) (funcG z) := by
      simpa [funcG, mul_neg] using hS0.neg.mul_left (1 - z.re)
    have h2 : HasSum (fun n => (1 - ‖z‖ ^ 2) * B n) ((1 - ‖z‖ ^ 2) * ∑' n, B n) :=
      hB_summable.hasSum.mul_left (1 - ‖z‖ ^ 2)
    exact h1.add h2
  have hsum_rhs : HasSum (fun n => -S0 n + V n + B n)
      (funcG z + (1 - ‖z‖ ^ 2) * ∑' n, B n) :=
    hsum_lhs.congr_fun fun n => (hcomb_eq n).symm
  -- Reindex V and B into V' and B' so every term is aligned at degree n
  let V' : ℕ → ℝ := fun n => if n ≤ 1 then 0 else (z ^ n).re / (2 * ((n : ℝ) - 1))
  let B' : ℕ → ℝ := fun n => if n = 0 then 0 else (z ^ n).re / (2 * ((n : ℝ) + 1))
  have hV'_hasSum : HasSum V' (∑' n, V n) := by
    have hshift : HasSum (fun n => V' (n + 1)) (∑' n, V n) := by
      refine hV_summable.hasSum.congr_fun fun n => ?_
      by_cases hn : n = 0
      · subst hn; simp [V, V']
      · have hgt1 : ¬ (n + 1 ≤ 1) := by omega
        simp only [V, V', hn, hgt1, ↓reduceIte]
        push_cast; ring
    have h0 : V' 0 = 0 := by simp [V']
    have hsub : (∑' n, V n) - ∑ i ∈ Finset.range 1, V' i = ∑' n, V n := by
      simp [h0]
    exact (hasSum_nat_add_iff' 1 (f := V')).mp (by rwa [hsub])
  have hB'_hasSum : HasSum B' ((∑' n, B n) - 1 / 2) := by
    have hB0 : B 0 = 0 := by simp [B]
    have hB1 : B 1 = 1 / 2 := by simp [B]
    have hB_shift2 : HasSum (fun n => B (n + 2)) ((∑' n, B n) - 1 / 2) := by
      have h := (hasSum_nat_add_iff' 2 (f := B)).mpr hB_summable.hasSum
      have hsum2 : ∑ i ∈ Finset.range 2, B i = 1 / 2 := by
        simp [Finset.sum_range_succ, hB0, hB1]
      rwa [hsum2] at h
    have hB'_shift1 : HasSum (fun n => B' (n + 1)) ((∑' n, B n) - 1 / 2) := by
      refine hB_shift2.congr_fun fun n => ?_
      simp only [B, B', Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
        one_ne_zero]
      push_cast; ring
    have h0 : B' 0 = 0 := by simp [B']
    have hsub : ((∑' n, B n) - 1 / 2) - ∑ i ∈ Finset.range 1, B' i = (∑' n, B n) - 1 / 2 := by
      simp [h0]
    exact (hasSum_nat_add_iff' 1 (f := B')).mp (by rwa [hsub])
  have hS0_neg_hasSum : HasSum (fun n => -S0 n) (∑' n, -S0 n) := hS0.neg.summable.hasSum
  have hsum_split : (∑' n, -S0 n) + (∑' n, V n) + (∑' n, B n) =
      funcG z + (1 - ‖z‖ ^ 2) * ∑' n, B n := by
    have h1 := (hS0_neg_hasSum.add hV_summable.hasSum).add hB_summable.hasSum
    exact h1.unique hsum_rhs
  have htotal : HasSum (fun n => -S0 n + V' n + B' n)
      (funcG z - 1 / 2 + (1 - ‖z‖ ^ 2) * ∑' n, B n) := by
    have h1 := (hS0_neg_hasSum.add hV'_hasSum).add hB'_hasSum
    have hval : (∑' n, -S0 n) + (∑' n, V n) + ((∑' n, B n) - 1 / 2) =
        funcG z - 1 / 2 + (1 - ‖z‖ ^ 2) * ∑' n, B n := by linarith
    rwa [hval] at h1
  -- Pointwise equality: -S0 n + V' n + B' n = coeffG n * (z ^ n).re
  have hterm : ∀ n : ℕ, -S0 n + V' n + B' n = coeffG n * (z ^ n).re := by
    intro n
    match n with
    | 0 => simp [S0, V', B', coeffG]
    | 1 => simp [S0, V', B', coeffG]; ring
    | n + 2 =>
      have h0 : n + 2 ≠ 0 := by omega
      have h1 : n + 2 ≠ 1 := by omega
      have hle : ¬ (n + 2 ≤ 1) := by omega
      simp only [S0, V', B', coeffG, h0, h1, hle, ↓reduceIte]
      have hn1 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hn2 : ((n + 2 : ℕ) : ℝ) - 1 ≠ 0 := by push_cast; linarith
      have hn3 : ((n + 2 : ℕ) : ℝ) + 1 ≠ 0 := by push_cast; linarith
      have hn4 : ((n + 2 : ℕ) : ℝ) ^ 2 - 1 ≠ 0 := by
        have : ((n + 2 : ℕ) : ℝ) ^ 2 - 1 = (((n + 2 : ℕ) : ℝ) - 1) * (((n + 2 : ℕ) : ℝ) + 1) := by ring
        rw [this]; exact mul_ne_zero hn2 hn3
      field_simp [hn1, hn2, hn3, hn4]
      ring
  refine ⟨(1 - ‖z‖ ^ 2) * ∑' n, B n, htotal.congr_fun fun n => (hterm n).symm, ?_⟩
  have h1mz2 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [hz_pos]
  rw [abs_mul, abs_of_nonneg h1mz2]
  apply mul_le_mul_of_nonneg_left _ h1mz2
  calc |∑' n, B n| ≤ ∑' n, |B n| := by
        have hbn : Summable (fun n => ‖B n‖) := by simpa [Real.norm_eq_abs] using hB_abs_summable
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hbn
    _ ≤ ∑' n : ℕ, (if n = 0 then (0 : ℝ) else ‖z‖ ^ n / (n : ℝ)) :=
        hB_abs_summable.tsum_le_tsum hB_bound hdom.summable
    _ = -Real.log (1 - ‖z‖) := hdom.tsum_eq

/-! ### Part 3: Full Sections 10–11 Analytic Bridge to Equation (8) -/

/-- **Sections 10–11 Main Theorem**: Any putative monic integral factor `B` of degree `d`
(`u * E ≤ d ≤ u * E + 1`) of the trinomial `X^(L*E + 1) - X^(L*E) - q^L` (with `4 ≤ L`, `2 ≤ E`,
`3 ≤ q < L^5`, `1 ≤ u ≤ L/2`) whose roots lie in `1 < ‖β‖ < 2` with `|B(0)| = q^u`,
`1 ≤ |B(1)| ≤ q^L`, and integer trace difference `D = ∑ (Re β_i - Re β_i⁻¹)` forces the
explicit bound `E < 2^24 * L^2 * (log (2 * L))^3`. -/
theorem section10_11_explicit_E_bound {L E u q d : ℕ}
    (hL : 4 ≤ L) (hE : 2 ≤ E) (hq : 3 ≤ q) (hqL : q < L ^ 5)
    (hu : 1 ≤ u) (huL : 2 * u ≤ L)
    (hd_lo : u * E ≤ d) (hd_hi : d ≤ u * E + 1)
    {B : ℤ[X]} (hBm : B.Monic) (hBd : B.natDegree = d)
    (β : Fin d → ℂ) (hinj : Function.Injective β)
    (hsplit : B.map (Int.castRingHom ℂ) = ∏ i : Fin d, (X - Polynomial.C (β i)))
    (hroot_f : ∀ i : Fin d, β i ^ (L * E + 1) - β i ^ (L * E) = (q : ℂ) ^ L)
    (hgt1 : ∀ i : Fin d, 1 < ‖β i‖) (hlt2 : ∀ i : Fin d, ‖β i‖ < 2)
    (hB0 : |((B.eval 0 : ℤ) : ℝ)| = (q : ℝ) ^ u)
    (hB1_lo : 1 ≤ |((B.eval 1 : ℤ) : ℝ)|) (hB1_hi : |((B.eval 1 : ℤ) : ℝ)| ≤ (q : ℝ) ^ L)
    (D : ℤ) (hD_eq : (D : ℝ) = ∑ i : Fin d, ((β i).re - ((β i)⁻¹).re)) :
    (E : ℝ) < (2 ^ 24 : ℝ) * (L : ℝ) ^ 2 * (Real.log (2 * (L : ℝ))) ^ 3 := by
  -- Notation matching Sections 10–11
  let N : ℕ := L * E
  let ℓ : ℝ := Real.log (q : ℝ)
  let M : ℝ := Real.log (2 * ((L * E : ℕ) : ℝ) * (q : ℝ))
  let z : Fin d → ℂ := fun i => (β i)⁻¹
  let lam : Fin d → ℝ := fun i => Real.log ‖β i‖
  let x : Fin d → ℝ := fun i => (z i).re
  have hd2 : 2 ≤ d := by nlinarith
  have hd_le_2uE : d ≤ 2 * u * E := by nlinarith
  have hd_le_N1 : d ≤ N + 1 := by dsimp only [N]; nlinarith
  have hLR : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have hER : (2 : ℝ) ≤ E := by exact_mod_cast hE
  have huR : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hN_ge8 : 8 ≤ N := by dsimp only [N]; nlinarith
  have hNR : (8 : ℝ) ≤ N := by exact_mod_cast hN_ge8
  have hq_pos : (0 : ℝ) < q := by linarith
  have hℓ_gt1 : 1 < ℓ := by
    dsimp only [ℓ]
    have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h1 : Real.log (Real.exp 1) < Real.log (q : ℝ) :=
      Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le hexp1 hqR)
    simpa [Real.log_exp] using h1
  have hℓ_pos : 0 < ℓ := by linarith
  have hlog2N_pos : 0 < Real.log (2 * (N : ℝ)) :=
    Real.log_pos (by linarith)
  have hM_eq : M = Real.log (2 * (N : ℝ)) + ℓ := by
    dsimp only [M, N, ℓ]
    rw [Real.log_mul (by positivity) hq_pos.ne']
  have hM_gt3 : 3 < M := by
    dsimp only [M]
    have h32 : (32 : ℝ) ≤ 2 * ((L * E : ℕ) : ℝ) * (q : ℝ) := by
      have : (8 : ℝ) ≤ ((L * E : ℕ) : ℝ) := by exact_mod_cast hN_ge8
      nlinarith
    have hlog32 : Real.log 32 = 5 * Real.log 2 := by
      rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 32) h32
    linarith
  have hM_pos : 0 < M := by linarith
  have hℓ_lt_M : ℓ < M := by linarith
  have hlog2N_lt_M : Real.log (2 * (N : ℝ)) < M := by linarith
  -- Step 1: Lower bound |(N + 1) * D - d| ≥ u * E
  have hlower : (u : ℝ) * (E : ℝ) ≤ |((N : ℝ) + 1) * (D : ℝ) - (d : ℝ)| := by
    have huE_le_d : (u : ℝ) * (E : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_lo
    have hN_cast : (N : ℝ) = (L : ℝ) * (E : ℝ) := by dsimp only [N]; push_cast; rfl
    have huE_le_comp : (u : ℝ) * (E : ℝ) ≤ ((N : ℝ) + 1) - (d : ℝ) := by
      have : u * E + d ≤ L * E + 1 := by nlinarith
      have hcast : ((u * E + d : ℕ) : ℝ) ≤ ((L * E + 1 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hcast
      linarith
    have huE_nn : (0 : ℝ) ≤ (u : ℝ) * (E : ℝ) := by positivity
    by_cases hD0 : D ≤ 0
    · have hDR : (D : ℝ) ≤ 0 := by exact_mod_cast hD0
      have hneg : ((N : ℝ) + 1) * (D : ℝ) - (d : ℝ) ≤ -(d : ℝ) := by nlinarith
      rw [abs_of_nonpos (by linarith)]; linarith
    · have hD1 : (1 : ℤ) ≤ D := by omega
      have hDR : (1 : ℝ) ≤ D := by exact_mod_cast hD1
      have hpos : ((N : ℝ) + 1) - (d : ℝ) ≤ ((N : ℝ) + 1) * (D : ℝ) - (d : ℝ) := by nlinarith
      rw [abs_of_nonneg (by linarith)]; linarith
  -- Step 2: Basic root identities: β i ≠ 0, 1/2 < ‖z i‖ < 1, 0 < lam i < log 2
  have hβ_ne0 : ∀ i : Fin d, β i ≠ 0 := fun i h0 => by
    have := hgt1 i; rw [h0, norm_zero] at this; linarith
  have hz_lo : ∀ i : Fin d, 1 / 2 < ‖z i‖ := fun i => by
    dsimp only [z]; rw [norm_inv, ← one_div, one_div_lt_one_div (by norm_num : (0 : ℝ) < 2) (norm_pos_iff.mpr (hβ_ne0 i))]
    exact hlt2 i
  have hz_hi : ∀ i : Fin d, ‖z i‖ < 1 := fun i => by
    dsimp only [z]; rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ (hgt1 i)
  have hlam_pos : ∀ i : Fin d, 0 < lam i := fun i => Real.log_pos (hgt1 i)
  have hlam_lt_log2 : ∀ i : Fin d, lam i < Real.log 2 := fun i =>
    Real.log_lt_log (by linarith [hgt1 i]) (hlt2 i)
  -- Product of ‖β i‖ equals |B(0)| = q^u, hence ∑ lam i = u * ℓ
  have hprod_β : ∏ i : Fin d, ‖β i‖ = (q : ℝ) ^ u := by
    have hev0 := congrArg (eval (0 : ℂ)) hsplit
    rw [eval_map, eval₂_at_zero, eval_prod] at hev0
    have hnorm0 := congrArg norm hev0
    simp only [eval_sub, eval_X, eval_C, zero_sub, norm_prod, norm_neg,
      Int.coe_castRingHom, Complex.norm_intCast] at hnorm0
    rw [← coeff_zero_eq_eval_zero] at hB0
    linarith only [hnorm0, hB0]
  have hsum_lam : ∑ i : Fin d, lam i = (u : ℝ) * ℓ := by
    dsimp only [lam, ℓ]
    rw [← Real.log_prod (fun i _ => (norm_pos_iff.mpr (hβ_ne0 i)).ne'), hprod_β, Real.log_pow]
  -- Product of ‖1 - z i‖ equals |B(1)| / |B(0)|, hence |∑ log ‖1 - z i‖| ≤ L * ℓ
  have h1mz_ne0 : ∀ i : Fin d, 1 - z i ≠ 0 := fun i h0 => by
    have hz1 : z i = 1 := (sub_eq_zero.mp h0).symm
    have := hz_hi i; rw [hz1, norm_one] at this; linarith
  have hprod_1mz : ∏ i : Fin d, ‖1 - z i‖ = |((B.eval 1 : ℤ) : ℝ)| / (q : ℝ) ^ u := by
    have hev1 := congrArg (eval (1 : ℂ)) hsplit
    have hmap1 : (B.map (Int.castRingHom ℂ)).eval 1 = ((B.eval 1 : ℤ) : ℂ) := by
      simp [eval_eq_sum_range, hBm.natDegree_map]
    rw [hmap1, eval_prod] at hev1
    have hnorm1 := congrArg norm hev1
    simp only [eval_sub, eval_X, eval_C, norm_prod, Complex.norm_intCast] at hnorm1
    have hfac : ∀ i : Fin d, ‖1 - β i‖ = ‖β i‖ * ‖1 - z i‖ := by
      intro i
      have heq : (1 : ℂ) - β i = -(β i * (1 - z i)) := by
        dsimp only [z]; field_simp [hβ_ne0 i]; ring
      rw [heq, norm_neg, norm_mul]
    simp_rw [hfac, Finset.prod_mul_distrib, hprod_β] at hnorm1
    have hqu_pos : (0 : ℝ) < (q : ℝ) ^ u := pow_pos hq_pos u
    rw [eq_div_iff hqu_pos.ne', mul_comm]
    exact hnorm1.symm
  have hsum_log1mz : |∑ i : Fin d, Real.log ‖1 - z i‖| ≤ (L : ℝ) * ℓ := by
    have hsum_eq : ∑ i : Fin d, Real.log ‖1 - z i‖ =
        Real.log |((B.eval 1 : ℤ) : ℝ)| - (u : ℝ) * ℓ := by
      rw [← Real.log_prod (fun i _ => (norm_pos_iff.mpr (h1mz_ne0 i)).ne'), hprod_1mz,
        Real.log_div (by linarith only [hB1_lo]) (pow_pos hq_pos u).ne', Real.log_pow]
    rw [hsum_eq]
    have hlogB1_lo : 0 ≤ Real.log |((B.eval 1 : ℤ) : ℝ)| := Real.log_nonneg hB1_lo
    have hlogB1_hi : Real.log |((B.eval 1 : ℤ) : ℝ)| ≤ (L : ℝ) * ℓ := by
      have h1 := Real.log_le_log (by linarith only [hB1_lo]) hB1_hi
      rwa [Real.log_pow] at h1
    have hu_le_LR : (u : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : u ≤ L)
    have hu_le_L : (u : ℝ) * ℓ ≤ (L : ℝ) * ℓ := mul_le_mul_of_nonneg_right hu_le_LR hℓ_pos.le
    have huℓ_nn : 0 ≤ (u : ℝ) * ℓ := by positivity
    rw [abs_le]
    constructor <;> linarith only [hlogB1_lo, hlogB1_hi, hu_le_L, huℓ_nn]
  -- Step 3: Per-root trinomial identity (N + 1) * lam i = L * ℓ - log ‖1 - z i‖
  -- and bounds 1 - ‖z i‖ > 1 / (2 * N), (N + 1) * lam i ≤ L * M
  have hroot_log : ∀ i : Fin d, ((N : ℝ) + 1) * lam i = (L : ℝ) * ℓ - Real.log ‖1 - z i‖ := by
    intro i
    have h1 : β i ^ (N + 1) * (1 - z i) = (q : ℂ) ^ L := by
      have hzβ : β i * z i = 1 := mul_inv_cancel₀ (hβ_ne0 i)
      calc β i ^ (N + 1) * (1 - z i)
          = β i ^ (N + 1) - β i ^ N * (β i * z i) := by rw [pow_succ]; ring
        _ = β i ^ (N + 1) - β i ^ N := by rw [hzβ, mul_one]
        _ = (q : ℂ) ^ L := hroot_f i
    have hnorm := congrArg norm h1
    rw [norm_mul, norm_pow, norm_pow, Complex.norm_natCast] at hnorm
    have hlog := congrArg Real.log hnorm
    rw [Real.log_mul (pow_pos (norm_pos_iff.mpr (hβ_ne0 i)) _).ne'
        (norm_pos_iff.mpr (h1mz_ne0 i)).ne', Real.log_pow, Real.log_pow] at hlog
    dsimp only [lam, ℓ]
    push_cast at hlog
    linarith only [hlog]
  have h1m_normz : ∀ i : Fin d, 1 / (2 * (N : ℝ)) < 1 - ‖z i‖ := by
    intro i
    have h1mz_lt2 : ‖1 - z i‖ < 2 := by
      calc ‖1 - z i‖ ≤ ‖(1 : ℂ)‖ + ‖z i‖ := norm_sub_le 1 (z i)
        _ < 1 + 1 := by rw [norm_one]; linarith only [hz_hi i]
        _ = 2 := by norm_num
    have hlog_lt : Real.log ‖1 - z i‖ < Real.log 2 :=
      Real.log_lt_log (norm_pos_iff.mpr (h1mz_ne0 i)) h1mz_lt2
    have hlam_gt : 1 / ((N : ℝ) + 1) < lam i := by
      have hlog2_lt1 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
      have hLℓ_gt4 : 4 < (L : ℝ) * ℓ := by nlinarith only [hLR, hℓ_gt1]
      have hrhs : 3 < ((N : ℝ) + 1) * lam i := by
        rw [hroot_log i]; linarith only [hLℓ_gt4, hlog_lt, hlog2_lt1]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1), mul_comm]
      linarith only [hrhs]
    have hnormz_eq : ‖z i‖ = Real.exp (-lam i) := by
      dsimp only [z, lam]
      rw [norm_inv, Real.exp_neg, Real.exp_log (norm_pos_iff.mpr (hβ_ne0 i))]
    rw [hnormz_eq]
    have hexp_lt : Real.exp (-lam i) < Real.exp (-(1 / ((N : ℝ) + 1))) :=
      Real.exp_lt_exp.mpr (by linarith only [hlam_gt])
    have hexp_le : Real.exp (-(1 / ((N : ℝ) + 1))) ≤ 1 / (1 + 1 / ((N : ℝ) + 1)) := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity)
        (by linarith only [Real.add_one_le_exp (1 / ((N : ℝ) + 1))])
    have hfrac : 1 - 1 / (1 + 1 / ((N : ℝ) + 1)) > 1 / (2 * (N : ℝ)) := by
      have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hN2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
      have hrew : 1 - 1 / (1 + 1 / ((N : ℝ) + 1)) = 1 / ((N : ℝ) + 2) := by
        field_simp [hN1.ne', hN2.ne']; ring
      rw [hrew, gt_iff_lt, one_div_lt_one_div (by positivity) hN2]
      linarith only [hNR]
    linarith only [hexp_lt, hexp_le, hfrac]
  have hN1_lam_le : ∀ i : Fin d, ((N : ℝ) + 1) * lam i ≤ (L : ℝ) * M := by
    intro i
    have h1mz_gt : 1 / (2 * (N : ℝ)) < ‖1 - z i‖ := by
      have htri : 1 - ‖z i‖ ≤ ‖1 - z i‖ := by
        simpa [norm_one] using norm_sub_norm_le (1 : ℂ) (z i)
      linarith only [h1m_normz i, htri]
    have hlog_gt : -Real.log (2 * (N : ℝ)) < Real.log ‖1 - z i‖ := by
      have h := Real.log_lt_log (by positivity : 0 < 1 / (2 * (N : ℝ))) h1mz_gt
      rwa [one_div, Real.log_inv] at h
    have hlog_mul : Real.log (2 * (N : ℝ)) ≤ (L : ℝ) * Real.log (2 * (N : ℝ)) := by
      nlinarith only [hLR, hlog2N_pos]
    rw [hroot_log i, hM_eq]
    linarith only [hlog_gt, hlog_mul]
  -- Step 4: Discriminant power-sum bound gives K and |∑ z_i^n| ≤ √n * K + n
  let K : ℝ := Real.sqrt ((d : ℝ) * (Real.log (d : ℝ) + 1 / 2 + 2 * (u : ℝ) * ℓ))
  have hKsq_nonneg : 0 ≤ (d : ℝ) * (Real.log (d : ℝ) + 1 / 2 + 2 * (u : ℝ) * ℓ) := by
    have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
    positivity
  have hK_nonneg : 0 ≤ K := Real.sqrt_nonneg _
  have hK_sq : K ^ 2 = (d : ℝ) * (Real.log (d : ℝ) + 1 / 2 + 2 * (u : ℝ) * ℓ) :=
    Real.sq_sqrt hKsq_nonneg
  have hK_bound : K ≤ 3 * (u : ℝ) * Real.sqrt ((E : ℝ) * M) := by
    have hsq_le : K ^ 2 ≤ (3 * (u : ℝ) * Real.sqrt ((E : ℝ) * M)) ^ 2 := by
      rw [hK_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have hd_le_2uER : (d : ℝ) ≤ 2 * (u : ℝ) * (E : ℝ) := by exact_mod_cast hd_le_2uE
      have hd_le_2NR : (d : ℝ) ≤ 2 * (N : ℝ) := by
        have : d ≤ 2 * N := by omega
        exact_mod_cast this
      have hlogd_le : Real.log (d : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
        Real.log_le_log (by positivity) hd_le_2NR
      have hinner : Real.log (d : ℝ) + 1 / 2 + 2 * (u : ℝ) * ℓ ≤ 3 * (u : ℝ) * M := by
        rw [hM_eq]
        have h1 : Real.log (2 * (N : ℝ)) ≤ 3 * (u : ℝ) * Real.log (2 * (N : ℝ)) := by
          nlinarith only [huR, hlog2N_pos]
        have h2 : (1 / 2 : ℝ) + 2 * (u : ℝ) * ℓ ≤ 3 * (u : ℝ) * ℓ := by
          nlinarith only [huR, hℓ_gt1]
        linarith only [hlogd_le, h1, h2]
      calc (d : ℝ) * (Real.log (d : ℝ) + 1 / 2 + 2 * (u : ℝ) * ℓ)
          ≤ (2 * (u : ℝ) * (E : ℝ)) * (3 * (u : ℝ) * M) :=
            mul_le_mul hd_le_2uER hinner (by
              have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
              positivity) (by positivity)
        _ = 6 * (u : ℝ) ^ 2 * ((E : ℝ) * M) := by ring
        _ ≤ 3 ^ 2 * (u : ℝ) ^ 2 * ((E : ℝ) * M) := by
            have hpos : 0 ≤ (u : ℝ) ^ 2 * ((E : ℝ) * M) := by positivity
            linarith only [hpos]
    exact le_of_sq_le_sq hsq_le (by positivity)
  have hpow_sum_bound : ∀ n : ℕ, 1 ≤ n → ‖∑ i : Fin d, z i ^ n‖ ≤ Real.sqrt (n : ℝ) * K + (n : ℝ) := by
    intro n hn
    set ρ : ℝ := Real.sqrt (1 - 1 / (d : ℝ))
    have hd_pos : (0 : ℝ) < d := by positivity
    have h1md_pos : 0 < 1 - 1 / (d : ℝ) := by
      have : 1 / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr (by exact_mod_cast (by omega : 1 < d))
      linarith only [this]
    have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr h1md_pos
    have hdisc := discriminant_power_sum_bound hd2 hBm hBd β hinj hsplit hgt1 hprod_β.symm n hn
    have hlog_qu : Real.log ((q : ℝ) ^ u) = (u : ℝ) * ℓ := Real.log_pow (q : ℝ) u
    rw [hlog_qu] at hdisc
    have hρn_bound : ρ ^ n * ‖∑ i : Fin d, z i ^ n‖ ≤ Real.sqrt (n : ℝ) * K := by
      have hsq : (ρ ^ n * ‖∑ i : Fin d, z i ^ n‖) ^ 2 ≤ (Real.sqrt (n : ℝ) * K) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm n 2, mul_pow, Real.sq_sqrt (by positivity), hK_sq]
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hmul := mul_le_mul_of_nonneg_left hdisc hn_pos.le
        have hrew : (n : ℝ) * (ρ ^ (2 * n) / (n : ℝ) * ‖∑ i : Fin d, z i ^ n‖ ^ 2) =
            ρ ^ (2 * n) * ‖∑ i : Fin d, z i ^ n‖ ^ 2 := by
          field_simp [hn_pos.ne']
        rw [hrew] at hmul
        simpa [mul_assoc] using hmul
      exact le_of_sq_le_sq hsq (by positivity)
    have hdiff_bound : (1 - ρ ^ n) * ‖∑ i : Fin d, z i ^ n‖ ≤ (n : ℝ) := by
      have hρ_le1 : ρ ≤ 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith only [show (0 : ℝ) ≤ 1 / (d : ℝ) by positivity])
      have h1m_nn : 0 ≤ 1 - ρ ^ n := by
        have : ρ ^ n ≤ 1 := pow_le_one₀ hρ_pos.le hρ_le1
        linarith only [this]
      have hnorm_le_d : ‖∑ i : Fin d, z i ^ n‖ ≤ (d : ℝ) := by
        calc ‖∑ i : Fin d, z i ^ n‖
            ≤ ∑ i : Fin d, ‖z i ^ n‖ := norm_sum_le _ _
          _ ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
              rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hz_hi i).le
          _ = (d : ℝ) := by simp
      calc (1 - ρ ^ n) * ‖∑ i : Fin d, z i ^ n‖
          ≤ (1 - ρ ^ n) * (d : ℝ) := mul_le_mul_of_nonneg_left hnorm_le_d h1m_nn
        _ = (d : ℝ) * (1 - ρ ^ n) := mul_comm _ _
        _ ≤ (n : ℝ) := mul_one_sub_rho_pow_le hd2 n
    linarith only [hρn_bound, hdiff_bound]
  -- Specialize n = 1 to bound |∑ x i| ≤ 4 * u * √(E * M)
  have ht_bound : |∑ i : Fin d, x i| ≤ 4 * (u : ℝ) * Real.sqrt ((E : ℝ) * M) := by
    have h1 := hpow_sum_bound 1 le_rfl
    simp only [pow_one, Nat.cast_one, Real.sqrt_one, one_mul] at h1
    have hre : |∑ i : Fin d, x i| ≤ ‖∑ i : Fin d, z i‖ := by
      have heq : ∑ i : Fin d, x i = (∑ i : Fin d, z i).re := by simp [x]
      rw [heq]; exact Complex.abs_re_le_norm _
    have hsqrt_ge1 : 1 ≤ (u : ℝ) * Real.sqrt ((E : ℝ) * M) := by
      have hEM : 1 ≤ (E : ℝ) * M := by nlinarith only [hER, hM_gt3]
      have hrt : 1 ≤ Real.sqrt ((E : ℝ) * M) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hEM
      nlinarith only [huR, hrt]
    linarith only [h1, hre, hK_bound, hsqrt_ge1]
  -- Step 5: Bound |∑_i G(z_i) - d/2| ≤ 3*(K+1)/2 + 2*u*M^2
  have hG_bound : |∑ i : Fin d, funcG (z i) - (d : ℝ) / 2| ≤
      3 * (K + 1) / 2 + 2 * (u : ℝ) * M ^ 2 := by
    -- Extract per-root Taylor expansion with remainder rem i
    have hex : ∀ i : Fin d, ∃ rem : ℝ,
        HasSum (fun n : ℕ => coeffG n * (z i ^ n).re) (funcG (z i) - 1 / 2 + rem) ∧
        |rem| ≤ (1 - ‖z i‖ ^ 2) * (-Real.log (1 - ‖z i‖)) :=
      fun i => funcG_taylor_expansion (hz_lo i) (hz_hi i)
    choose rem hrem_sum hrem_abs using hex
    have hsum_G : HasSum (fun n : ℕ => coeffG n * (∑ i : Fin d, (z i ^ n).re))
        (∑ i : Fin d, funcG (z i) - (d : ℝ) / 2 + ∑ i : Fin d, rem i) := by
      have htot := hasSum_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) => hrem_sum i
      have hval : ∑ i : Fin d, (funcG (z i) - 1 / 2 + rem i) =
          ∑ i : Fin d, funcG (z i) - (d : ℝ) / 2 + ∑ i : Fin d, rem i := by
        simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        ring
      rw [hval] at htot
      refine htot.congr_fun fun n => Finset.mul_sum _ _ _
    have hterm_le : ∀ n : ℕ, |coeffG n * (∑ i : Fin d, (z i ^ n).re)| ≤
        (K + 1) * ((n : ℝ) * |coeffG n|) := by
      intro n
      by_cases hn : n = 0
      · subst hn; simp [coeffG]
      · rw [abs_mul]
        have hre : |∑ i : Fin d, (z i ^ n).re| ≤ ‖∑ i : Fin d, z i ^ n‖ := by
          have : ∑ i : Fin d, (z i ^ n).re = (∑ i : Fin d, z i ^ n).re := by simp
          rw [this]; exact Complex.abs_re_le_norm _
        have hpb := hpow_sum_bound n (Nat.pos_of_ne_zero hn)
        have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
          have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
          calc Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hn1])
            _ = (n : ℝ) := Real.sqrt_sq (by positivity)
        have hcomb : |∑ i : Fin d, (z i ^ n).re| ≤ (K + 1) * (n : ℝ) := by
          have hKm : Real.sqrt (n : ℝ) * K ≤ (n : ℝ) * K :=
            mul_le_mul_of_nonneg_right hsqrt_le hK_nonneg
          linarith only [hre, hpb, hKm]
        calc |coeffG n| * |∑ i : Fin d, (z i ^ n).re|
            ≤ |coeffG n| * ((K + 1) * (n : ℝ)) := mul_le_mul_of_nonneg_left hcomb (abs_nonneg _)
          _ = (K + 1) * ((n : ℝ) * |coeffG n|) := by ring
    have hdom_G : HasSum (fun n : ℕ => (K + 1) * ((n : ℝ) * |coeffG n|)) (3 * (K + 1) / 2) := by
      simpa [show (K + 1) * (3 / 2 : ℝ) = 3 * (K + 1) / 2 by ring] using
        hasSum_mul_abs_coeffG.mul_left (K + 1)
    have hseries_abs : |∑ i : Fin d, funcG (z i) - (d : ℝ) / 2 + ∑ i : Fin d, rem i| ≤
        3 * (K + 1) / 2 := by
      have habs_summable : Summable (fun n : ℕ => |coeffG n * (∑ i : Fin d, (z i ^ n).re)|) :=
        Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_le hdom_G.summable
      rw [← hsum_G.tsum_eq]
      calc |∑' n : ℕ, coeffG n * (∑ i : Fin d, (z i ^ n).re)|
          ≤ ∑' n : ℕ, |coeffG n * (∑ i : Fin d, (z i ^ n).re)| := by
            have hsn : Summable (fun n : ℕ => ‖coeffG n * (∑ i : Fin d, (z i ^ n).re)‖) := by
              simpa [Real.norm_eq_abs] using habs_summable
            simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsn
        _ ≤ ∑' n : ℕ, (K + 1) * ((n : ℝ) * |coeffG n|) :=
            habs_summable.tsum_le_tsum hterm_le hdom_G.summable
        _ = 3 * (K + 1) / 2 := hdom_G.tsum_eq
    have hrem_sum_bound : |∑ i : Fin d, rem i| ≤ 2 * (u : ℝ) * M ^ 2 := by
      calc |∑ i : Fin d, rem i|
          ≤ ∑ i : Fin d, |rem i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin d, (1 - ‖z i‖ ^ 2) * (-Real.log (1 - ‖z i‖)) :=
            Finset.sum_le_sum fun i _ => hrem_abs i
        _ ≤ ∑ i : Fin d, (2 * lam i) * M := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1mz2 : 1 - ‖z i‖ ^ 2 ≤ 2 * lam i := by
              have hsq : ‖z i‖ ^ 2 = Real.exp (-2 * lam i) := by
                dsimp only [z, lam]
                rw [norm_inv, inv_pow, show (-2 : ℝ) * Real.log ‖β i‖ = -(2 * Real.log ‖β i‖) by ring,
                  Real.exp_neg, show 2 * Real.log ‖β i‖ = Real.log (‖β i‖ ^ 2) by
                    rw [Real.log_pow]; norm_num, Real.exp_log (sq_pos_of_pos (norm_pos_iff.mpr (hβ_ne0 i)))]
              rw [hsq]
              linarith only [Real.add_one_le_exp (-2 * lam i)]
            have hlog_le_M : -Real.log (1 - ‖z i‖) ≤ M := by
              have h1 := Real.log_lt_log (by positivity : 0 < 1 / (2 * (N : ℝ))) (h1m_normz i)
              rw [one_div, Real.log_inv] at h1
              linarith only [h1, hlog2N_lt_M]
            have hnn2 : 0 ≤ -Real.log (1 - ‖z i‖) := by
              have : Real.log (1 - ‖z i‖) ≤ 0 := Real.log_nonpos
                (by linarith only [hz_hi i]) (by linarith only [norm_nonneg (z i)])
              linarith only [this]
            exact mul_le_mul h1mz2 hlog_le_M hnn2 (by linarith only [hlam_pos i])
        _ = 2 * (∑ i : Fin d, lam i) * M := by rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = 2 * ((u : ℝ) * ℓ) * M := by rw [hsum_lam]
        _ ≤ 2 * (u : ℝ) * M ^ 2 := by
            have : 2 * (u : ℝ) * ℓ ≤ 2 * (u : ℝ) * M :=
              mul_le_mul_of_nonneg_left hℓ_lt_M.le (by positivity)
            nlinarith only [this, hM_pos]
    have htri := abs_sub (∑ i : Fin d, funcG (z i) - (d : ℝ) / 2 + ∑ i : Fin d, rem i) (∑ i : Fin d, rem i)
    simp only [add_sub_cancel_right] at htri
    linarith only [htri, hseries_abs, hrem_sum_bound]
  -- Step 6: Main identity (N + 1) * D = 2*L*ℓ*t - 2*∑ log ‖1-z_i‖ + 2*∑ G(z_i) + J
  let J : ℝ := ((N : ℝ) + 1) * ∑ i : Fin d, x i * (Real.exp (2 * lam i) - 1 - 2 * lam i)
  have hmain_id : ((N : ℝ) + 1) * (D : ℝ) - (d : ℝ) =
      2 * (L : ℝ) * ℓ * (∑ i : Fin d, x i)
      - 2 * (∑ i : Fin d, Real.log ‖1 - z i‖)
      + 2 * (∑ i : Fin d, funcG (z i) - (d : ℝ) / 2)
      + J := by
    have hD_expand : (D : ℝ) =
        2 * ∑ i : Fin d, x i * lam i + ∑ i : Fin d, x i * (Real.exp (2 * lam i) - 1 - 2 * lam i) := by
      rw [hD_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [re_sub_inv_eq_re_inv_mul_exp (hβ_ne0 i)]
      dsimp only [x, z, lam]
      ring
    have hfirst : ((N : ℝ) + 1) * (2 * ∑ i : Fin d, x i * lam i) =
        2 * (L : ℝ) * ℓ * (∑ i : Fin d, x i)
        - 2 * (∑ i : Fin d, Real.log ‖1 - z i‖)
        + 2 * (∑ i : Fin d, funcG (z i)) := by
      have hscale : ((N : ℝ) + 1) * (2 * ∑ i : Fin d, x i * lam i) =
          2 * ∑ i : Fin d, x i * (((N : ℝ) + 1) * lam i) := by
        rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hscale]
      have hterm : ∀ i : Fin d, x i * (((N : ℝ) + 1) * lam i) =
          (L : ℝ) * ℓ * x i - Real.log ‖1 - z i‖ + funcG (z i) := by
        intro i
        rw [hroot_log i]
        dsimp only [funcG, x]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [hD_expand, mul_add, hfirst]
    dsimp only [J]
    ring
  have hJ_bound : |J| ≤ 8 * (L : ℝ) * (u : ℝ) * M ^ 2 := by
    dsimp only [J]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
    calc ((N : ℝ) + 1) * |∑ i : Fin d, x i * (Real.exp (2 * lam i) - 1 - 2 * lam i)|
        ≤ ((N : ℝ) + 1) * ∑ i : Fin d, |x i * (Real.exp (2 * lam i) - 1 - 2 * lam i)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ ((N : ℝ) + 1) * ∑ i : Fin d, (8 * lam i ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          have hxi : |x i| ≤ 1 := by
            calc |x i| ≤ ‖z i‖ := Complex.abs_re_le_norm (z i)
              _ ≤ 1 := (hz_hi i).le
          have hexp_b := exp_two_sub_linear_bounds (hlam_pos i).le (hlam_lt_log2 i).le
          rw [abs_of_nonneg hexp_b.1]
          calc |x i| * (Real.exp (2 * lam i) - 1 - 2 * lam i)
              ≤ 1 * (8 * lam i ^ 2) := mul_le_mul hxi hexp_b.2 hexp_b.1 (by norm_num)
            _ = 8 * lam i ^ 2 := one_mul _
      _ = 8 * ∑ i : Fin d, (((N : ℝ) + 1) * lam i) * lam i := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ 8 * ∑ i : Fin d, ((L : ℝ) * M) * lam i := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (hN1_lam_le i) (hlam_pos i).le
      _ = 8 * ((L : ℝ) * M) * (∑ i : Fin d, lam i) := by rw [← Finset.mul_sum]; ring
      _ = 8 * ((L : ℝ) * M) * ((u : ℝ) * ℓ) := by rw [hsum_lam]
      _ ≤ 8 * (L : ℝ) * (u : ℝ) * M ^ 2 := by
          have h1 : 8 * ((L : ℝ) * M) * ((u : ℝ) * ℓ) ≤ 8 * ((L : ℝ) * M) * ((u : ℝ) * M) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hℓ_lt_M.le (by positivity)) (by positivity)
          linarith only [h1]
  -- Step 7: Combine all estimates into the hypothesis of `theorem2_explicit_E_bound`
  have hmain_ineq : (u : ℝ) * (E : ℝ) ≤
      8 * (L : ℝ) * (u : ℝ) * Real.sqrt ((E : ℝ) * M ^ 3)
      + 2 * (L : ℝ) * M
      + 3 * (K + 1)
      + 4 * (u : ℝ) * M ^ 2
      + 8 * (L : ℝ) * (u : ℝ) * M ^ 2 := by
    have htri : |((N : ℝ) + 1) * (D : ℝ) - (d : ℝ)| ≤
        |2 * (L : ℝ) * ℓ * (∑ i : Fin d, x i)|
        + |2 * (∑ i : Fin d, Real.log ‖1 - z i‖)|
        + |2 * (∑ i : Fin d, funcG (z i) - (d : ℝ) / 2)|
        + |J| := by
      rw [hmain_id]
      have h1 := abs_add_le
        (2 * (L : ℝ) * ℓ * (∑ i : Fin d, x i) - 2 * (∑ i : Fin d, Real.log ‖1 - z i‖)
          + 2 * (∑ i : Fin d, funcG (z i) - (d : ℝ) / 2)) J
      have h2 := abs_add_le
        (2 * (L : ℝ) * ℓ * (∑ i : Fin d, x i) - 2 * (∑ i : Fin d, Real.log ‖1 - z i‖))
        (2 * (∑ i : Fin d, funcG (z i) - (d : ℝ) / 2))
      have h3 := abs_sub (2 * (L : ℝ) * ℓ * (∑ i : Fin d, x i)) (2 * (∑ i : Fin d, Real.log ‖1 - z i‖))
      linarith only [h1, h2, h3]
    have hterm1 : |2 * (L : ℝ) * ℓ * (∑ i : Fin d, x i)| ≤
        8 * (L : ℝ) * (u : ℝ) * Real.sqrt ((E : ℝ) * M ^ 3) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * (L : ℝ) * ℓ)]
      have hsqrt_M3 : M * Real.sqrt ((E : ℝ) * M) = Real.sqrt ((E : ℝ) * M ^ 3) := by
        rw [show (E : ℝ) * M ^ 3 = M ^ 2 * ((E : ℝ) * M) by ring,
          Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM_pos.le]
      calc 2 * (L : ℝ) * ℓ * |∑ i : Fin d, x i|
          ≤ 2 * (L : ℝ) * M * (4 * (u : ℝ) * Real.sqrt ((E : ℝ) * M)) := by
            have h1 : 2 * (L : ℝ) * ℓ ≤ 2 * (L : ℝ) * M :=
              mul_le_mul_of_nonneg_left hℓ_lt_M.le (by positivity)
            exact mul_le_mul h1 ht_bound (abs_nonneg _) (by positivity)
        _ = 8 * (L : ℝ) * (u : ℝ) * (M * Real.sqrt ((E : ℝ) * M)) := by ring
        _ = 8 * (L : ℝ) * (u : ℝ) * Real.sqrt ((E : ℝ) * M ^ 3) := by rw [hsqrt_M3]
    have hterm2 : |2 * (∑ i : Fin d, Real.log ‖1 - z i‖)| ≤ 2 * (L : ℝ) * M := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : 2 * ((L : ℝ) * ℓ) ≤ 2 * ((L : ℝ) * M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hℓ_lt_M.le (by positivity)) (by norm_num)
      linarith only [hsum_log1mz, h1]
    have hterm3 : |2 * (∑ i : Fin d, funcG (z i) - (d : ℝ) / 2)| ≤
        3 * (K + 1) + 4 * (u : ℝ) * M ^ 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith only [hG_bound]
    linarith only [hlower, htri, hterm1, hterm2, hterm3, hJ_bound]
  exact theorem2_explicit_E_bound hL hu hE hq hqL hK_bound hmain_ineq

#print axioms funcG_taylor_expansion
#print axioms section10_11_explicit_E_bound

end Posed5837
