import E9Elimination.E9Tools
import E9Elimination.EvenWeightDichotomy

/-!
# Universal Fourier-Bessel `L²` Deficit Principle & Complete Real Elimination of Subcase `Ib` (All `d ≥ 4`)

Proves:
1. **`bessel_l2_deficit_contradiction`**: Universal centered-Bessel `L²` deficit bound on `𝒫_d(8, 8)`.
   For ANY real Fourier profile `Hhat : Vec (2*d) → ℝ` and any `w ∈ 𝒫_d(8, 8)` sign-compatible with `g`,
   setting `N = 2^(2*d)`, `M = 2^d`, `μ₁ = (1/N) ∑ ω, Hhat ω * W g ω`, `μ₂ = (1/N) ∑ ω, (Hhat ω)^2`,
   and `B = 8 * μ₁ - ((8*M + 8)/N) * ∑_{ω ≠ 0} |Hhat ω|`:
   if `0 ≤ B - 56 * μ₁ / N` and `(448 - 3136 / N) * (μ₂ - μ₁^2 / N) < (B - 56 * μ₁ / N)^2`,
   then `448 < ∑ z, (8^2 - (w z)^2)`!
2. **`bessel_l2_deficit_simple`**: Even cleaner corollary replacing `448 - 3136/N` by `448`.
3. **`subcase_Ib_peak_count_lb`**: Exact Parseval lower bound on the peak set `S_+ = {ω : |W g ω| = 2^d + 4}`:
   `32 * M * |S_+| ≥ (16 * M - 48) * N + 8 * S_y ≥ 16 * (M - 2) * N`, so `|S_+| / N ≥ (M - 2) / (2 * M)`.
4. **`e2n_minus_3_subcase_Ib_complete`**: Complete unconditional REAL-valued elimination of ALL
   Subcase `Ib` sign patterns across EVERY dimension `d ≥ 4` (`2n ≥ 14`) and EVERY quadratic rank `r`
   in one single uniform proof (no rank decomposition or `Q`-dual required!).
-/

open Finset BigOperators E9Elimination

namespace E2nMinus3

/-! ### Universal Centered-Bessel `L²` Deficit Theorem -/

/-- **Universal Centered-Bessel `L²` Deficit Theorem**:
    For any `d ≥ 4`, any Boolean sign pattern `g : Vec (2*d) → ZMod 2`, any real vector
    `w ∈ 𝒫_d(8, 8)` with `HasSign g w`, and ANY Fourier profile `Hhat : Vec (2*d) → ℝ`,
    let `N = 2^(2*d)`, `M = 2^d`,
      `μ₁ := (∑ ω, Hhat ω * W g ω) / N`,
      `μ₂ := (∑ ω, (Hhat ω)^2) / N`,
      `B  := 8 * μ₁ - ((8 * M + 8) / N) * ∑_{ω ≠ 0} |Hhat ω|`.
    If `0 ≤ B - 56 * μ₁ / N` and `(448 - 3136 / N) * (μ₂ - μ₁^2 / N) < (B - 56 * μ₁ / N)^2`,
    then `448 < ∑ z, ((8 : ℝ)^2 - (w z)^2)`. -/
theorem bessel_l2_deficit_contradiction {d : ℕ} (hd : 4 ≤ d)
    (g : Vec (2 * d) → ZMod 2)
    (w : Vec (2 * d) → ℝ) (hwP : InPolytope d 8 8 w) (hwS : HasSign g w)
    (Hhat : Vec (2 * d) → ℝ)
    (hμ₁_nn : 0 ≤ (∑ ω : Vec (2 * d), Hhat ω * (W g ω : ℝ)) / (2 : ℝ) ^ (2 * d))
    (hlin : 0 ≤ 8 * ((∑ ω : Vec (2 * d), Hhat ω * (W g ω : ℝ)) / (2 : ℝ) ^ (2 * d)) -
      ((8 * (2 : ℝ) ^ d + 8) / (2 : ℝ) ^ (2 * d)) *
        (∑ ω ∈ Finset.univ.erase (0 : Vec (2 * d)), |Hhat ω|) -
      56 * ((∑ ω : Vec (2 * d), Hhat ω * (W g ω : ℝ)) / (2 : ℝ) ^ (2 * d)) / (2 : ℝ) ^ (2 * d))
    (hquad :
      (448 - 3136 / (2 : ℝ) ^ (2 * d)) *
        ((∑ ω : Vec (2 * d), (Hhat ω) ^ 2) / (2 : ℝ) ^ (2 * d) -
          ((∑ ω : Vec (2 * d), Hhat ω * (W g ω : ℝ)) / (2 : ℝ) ^ (2 * d)) ^ 2 / (2 : ℝ) ^ (2 * d)) <
      (8 * ((∑ ω : Vec (2 * d), Hhat ω * (W g ω : ℝ)) / (2 : ℝ) ^ (2 * d)) -
        ((8 * (2 : ℝ) ^ d + 8) / (2 : ℝ) ^ (2 * d)) *
          (∑ ω ∈ Finset.univ.erase (0 : Vec (2 * d)), |Hhat ω|) -
        56 * ((∑ ω : Vec (2 * d), Hhat ω * (W g ω : ℝ)) / (2 : ℝ) ^ (2 * d)) / (2 : ℝ) ^ (2 * d)) ^ 2) :
    448 < ∑ z : Vec (2 * d), ((8 : ℝ) ^ 2 - (w z) ^ 2) := by
  by_contra hle
  push Not at hle
  set M : ℝ := (2 : ℝ) ^ d
  set N : ℝ := (2 : ℝ) ^ (2 * d)
  have hN_pos : 0 < N := by positivity
  have hN_ge256 : (256 : ℝ) ≤ N := by
    have h1 : (2 : ℝ) ^ 8 ≤ (2 : ℝ) ^ (2 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at h1; exact h1
  -- Define physical-space function `H z := walshR Hhat z / N` so `walshR H = Hhat`!
  let H : Vec (2 * d) → ℝ := fun z => walshR Hhat z / N
  have hwalsh_H : ∀ ω : Vec (2 * d), walshR H ω = Hhat ω := fun ω => by
    have h1 : H = fun z => (1 / N) * walshR Hhat z := funext fun z => by simp [H, div_eq_mul_inv, mul_comm]
    rw [h1, walshR_smul, walshR_walshR]
    field_simp; rfl
  -- Define residual `r z := 8 - |w z| ∈ [0, 8]`, `R₁ = ∑ r`, `R₂ = ∑ r²`, `D = 16 R₁ - R₂`!
  let r : Vec (2 * d) → ℝ := fun z => 8 - |w z|
  have hr_bd : ∀ z : Vec (2 * d), 0 ≤ r z ∧ r z ≤ 8 := fun z =>
    ⟨by linarith [hwP.1 z], by linarith [abs_nonneg (w z)]⟩
  set R₁ : ℝ := ∑ z : Vec (2 * d), r z
  set R₂ : ℝ := ∑ z : Vec (2 * d), (r z) ^ 2
  have hR₁_nn : 0 ≤ R₁ := Finset.sum_nonneg fun z _ => (hr_bd z).1
  have hR₂_le : R₂ ≤ 8 * R₁ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    nlinarith [(hr_bd z).1, (hr_bd z).2]
  have hD_eq : ∑ z : Vec (2 * d), ((8 : ℝ) ^ 2 - (w z) ^ 2) = 16 * R₁ - R₂ := by
    have hpt : ∀ z : Vec (2 * d), (8 : ℝ) ^ 2 - (w z) ^ 2 = 16 * r z - (r z) ^ 2 := fun z => by
      have hsq : (w z) ^ 2 = |w z| ^ 2 := (sq_abs _).symm
      rw [hsq]; simp only [r]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
  have hR₁_le56 : R₁ ≤ 56 := by linarith only [hle, hD_eq, hR₂_le]
  -- Compute exact `μ₁ = ∑ sgnR(g z) * H z` and `μ₂ = ∑ (H z)^2` via Plancherel/Parseval!
  set μ₁ : ℝ := (∑ ω : Vec (2 * d), Hhat ω * (W g ω : ℝ)) / N
  set μ₂ : ℝ := (∑ ω : Vec (2 * d), (Hhat ω) ^ 2) / N
  set LH : ℝ := ∑ ω ∈ Finset.univ.erase (0 : Vec (2 * d)), |Hhat ω|
  set B : ℝ := 8 * μ₁ - ((8 * M + 8) / N) * LH
  have hsum_sH : ∑ z : Vec (2 * d), sgnR (g z) * H z = μ₁ := by
    have hpl := sum_walshR_mul H (fun z => sgnR (g z))
    simp_rw [hwalsh_H, walshR_sgn] at hpl
    have hcomm : ∑ z : Vec (2 * d), sgnR (g z) * H z = ∑ z : Vec (2 * d), H z * sgnR (g z) :=
      Finset.sum_congr rfl fun z _ => mul_comm _ _
    rw [hcomm]; exact (eq_div_iff (ne_of_gt hN_pos)).mpr (by linarith only [hpl])
  have hsum_Hsq : ∑ z : Vec (2 * d), (H z) ^ 2 = μ₂ := by
    have hpa := parsevalR H
    simp_rw [hwalsh_H] at hpa
    exact (eq_div_iff (ne_of_gt hN_pos)).mpr (by linarith only [hpa])
  -- Step 1: Lower bound `∑ z, (sgnR (g z) * H z) * r z ≥ B`!
  have hHw_ub : ∑ z : Vec (2 * d), H z * w z ≤ ((8 * M + 8) / N) * LH := by
    have hpl := sum_walshR_mul H w
    simp_rw [hwalsh_H] at hpl
    have h0 : ∑ ω : Vec (2 * d), Hhat ω * walshR w ω =
        ∑ ω ∈ Finset.univ.erase (0 : Vec (2 * d)), Hhat ω * walshR w ω := by
      rw [← Finset.add_sum_erase Finset.univ (fun ω => Hhat ω * walshR w ω) (Finset.mem_univ 0),
        walshR_zero w, hwP.2.1, mul_zero, zero_add]
    have hle_spec : ∑ ω ∈ Finset.univ.erase (0 : Vec (2 * d)), Hhat ω * walshR w ω ≤
        (8 * M + 8) * LH := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ω hω => ?_
      have hbd : |walshR w ω| ≤ 8 * M + 8 := by
        have := hwP.2.2 ω (Finset.ne_of_mem_erase hω)
        simpa [M, mul_comm] using this
      calc Hhat ω * walshR w ω ≤ |Hhat ω * walshR w ω| := le_abs_self _
        _ = |Hhat ω| * |walshR w ω| := abs_mul _ _
        _ ≤ |Hhat ω| * (8 * M + 8) := mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
        _ = (8 * M + 8) * |Hhat ω| := mul_comm _ _
    have hmul : N * ∑ z : Vec (2 * d), H z * w z ≤ (8 * M + 8) * LH := by linarith only [hpl, h0, hle_spec]
    rw [div_mul_eq_mul_div, le_div_iff₀ hN_pos]; linarith only [hmul]
  have hsHr_ge : B ≤ ∑ z : Vec (2 * d), (sgnR (g z) * H z) * r z := by
    have hrel : ∑ z : Vec (2 * d), H z * w z = 8 * μ₁ - ∑ z : Vec (2 * d), (sgnR (g z) * H z) * r z := by
      rw [← hsum_sH, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      have habs := abs_eq_sgnR_mul_of_hasSign hwS z
      have hsq := sgnR_mul_self (g z)
      simp only [r, habs]
      linear_combination -(H z * w z) * hsq
    linarith only [hrel, hHw_ub]
  -- Step 2: Centered Cauchy–Schwarz on `a z := sgnR (g z) * H z - μ₁ / N` and `b z := r z - R₁ / N`!
  let a : Vec (2 * d) → ℝ := fun z => sgnR (g z) * H z - μ₁ / N
  let b : Vec (2 * d) → ℝ := fun z => r z - R₁ / N
  have hcard : (Finset.univ : Finset (Vec (2 * d))).card = 2 ^ (2 * d) := by
    rw [Finset.card_univ, card_vec]
  have hsum_ab : ∑ z : Vec (2 * d), a z * b z =
      (∑ z : Vec (2 * d), (sgnR (g z) * H z) * r z) - μ₁ * R₁ / N := by
    have hexp : ∀ z : Vec (2 * d), a z * b z =
        (sgnR (g z) * H z) * r z - (R₁ / N) * (sgnR (g z) * H z) -
        (μ₁ / N) * r z + (μ₁ / N) * (R₁ / N) := fun z => by simp only [a, b]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, hsum_sH]
    change (∑ z, (sgnR (g z) * H z) * r z) - (R₁ / N) * μ₁ - (μ₁ / N) * R₁ + (μ₁ / N) * (N * (R₁ / N)) = _
    field_simp; ring
  have hsum_asq : ∑ z : Vec (2 * d), (a z) ^ 2 = μ₂ - μ₁ ^ 2 / N := by
    have hexp : ∀ z : Vec (2 * d), (a z) ^ 2 =
        (H z) ^ 2 - 2 * (μ₁ / N) * (sgnR (g z) * H z) + (μ₁ / N) ^ 2 := fun z => by
      simp only [a]
      have hsq := sgnR_sq (g z)
      linear_combination (H z) ^ 2 * hsq
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, hsum_Hsq, hsum_sH]
    change μ₂ - 2 * (μ₁ / N) * μ₁ + N * (μ₁ / N) ^ 2 = _
    field_simp; ring
  have hsum_bsq : ∑ z : Vec (2 * d), (b z) ^ 2 = R₂ - R₁ ^ 2 / N := by
    have hexp : ∀ z : Vec (2 * d), (b z) ^ 2 =
        (r z) ^ 2 - 2 * (R₁ / N) * r z + (R₁ / N) ^ 2 := fun z => by simp only [b]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    change R₂ - 2 * (R₁ / N) * R₁ + N * (R₁ / N) ^ 2 = _
    field_simp; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  rw [hsum_ab, hsum_asq, hsum_bsq] at hcs
  have hVH_nn : 0 ≤ μ₂ - μ₁ ^ 2 / N := by rw [← hsum_asq]; exact Finset.sum_nonneg fun z _ => sq_nonneg _
  -- Step 3: Monotone bounds `B - 56 μ₁ / N ≤ ∑ a*b` and `R₂ - R₁² / N ≤ 448 - 3136 / N`!
  have hab_lb : B - 56 * μ₁ / N ≤ (∑ z : Vec (2 * d), (sgnR (g z) * H z) * r z) - μ₁ * R₁ / N := by
    have hdiff : μ₁ * R₁ / N ≤ 56 * μ₁ / N := by
      have h1 : μ₁ * R₁ ≤ 56 * μ₁ := by nlinarith only [hμ₁_nn, hR₁_le56]
      exact div_le_div_of_nonneg_right h1 (le_of_lt hN_pos)
    linarith only [hsHr_ge, hdiff]
  have hbsq_ub : R₂ - R₁ ^ 2 / N ≤ 448 - 3136 / N := by
    have hdiff : (448 - 3136 / N) - (8 * R₁ - R₁ ^ 2 / N) = (56 - R₁) * (8 - (56 + R₁) / N) := by
      field_simp; ring
    have hfac2 : 0 ≤ 8 - (56 + R₁) / N := by
      have : (56 + R₁) / N ≤ 8 := (div_le_iff₀ hN_pos).mpr (by linarith only [hR₁_le56, hN_ge256])
      linarith
    have hprod : 0 ≤ (56 - R₁) * (8 - (56 + R₁) / N) := mul_nonneg (by linarith only [hR₁_le56]) hfac2
    linarith only [hR₂_le, hdiff, hprod]
  have hsq_le : (B - 56 * μ₁ / N) ^ 2 ≤ (μ₂ - μ₁ ^ 2 / N) * (448 - 3136 / N) := by
    have h1 : (B - 56 * μ₁ / N) ^ 2 ≤
        ((∑ z : Vec (2 * d), (sgnR (g z) * H z) * r z) - μ₁ * R₁ / N) ^ 2 := by
      nlinarith only [hlin, hab_lb]
    have h2 : (μ₂ - μ₁ ^ 2 / N) * (R₂ - R₁ ^ 2 / N) ≤ (μ₂ - μ₁ ^ 2 / N) * (448 - 3136 / N) :=
      mul_le_mul_of_nonneg_left hbsq_ub hVH_nn
    linarith only [h1, hcs, h2]
  linarith only [hsq_le, hquad]

/-- Simpler form of `bessel_l2_deficit_contradiction` using `448` in place of `448 - 3136/N`. -/
theorem bessel_l2_deficit_simple {d : ℕ} (hd : 4 ≤ d)
    (g : Vec (2 * d) → ZMod 2)
    (w : Vec (2 * d) → ℝ) (hwP : InPolytope d 8 8 w) (hwS : HasSign g w)
    (Hhat : Vec (2 * d) → ℝ)
    (hμ₁_nn : 0 ≤ (∑ ω : Vec (2 * d), Hhat ω * (W g ω : ℝ)) / (2 : ℝ) ^ (2 * d))
    (hlin : 0 ≤ 8 * ((∑ ω : Vec (2 * d), Hhat ω * (W g ω : ℝ)) / (2 : ℝ) ^ (2 * d)) -
      ((8 * (2 : ℝ) ^ d + 8) / (2 : ℝ) ^ (2 * d)) *
        (∑ ω ∈ Finset.univ.erase (0 : Vec (2 * d)), |Hhat ω|) -
      56 * ((∑ ω : Vec (2 * d), Hhat ω * (W g ω : ℝ)) / (2 : ℝ) ^ (2 * d)) / (2 : ℝ) ^ (2 * d))
    (hquad :
      448 *
        ((∑ ω : Vec (2 * d), (Hhat ω) ^ 2) / (2 : ℝ) ^ (2 * d) -
          ((∑ ω : Vec (2 * d), Hhat ω * (W g ω : ℝ)) / (2 : ℝ) ^ (2 * d)) ^ 2 / (2 : ℝ) ^ (2 * d)) <
      (8 * ((∑ ω : Vec (2 * d), Hhat ω * (W g ω : ℝ)) / (2 : ℝ) ^ (2 * d)) -
        ((8 * (2 : ℝ) ^ d + 8) / (2 : ℝ) ^ (2 * d)) *
          (∑ ω ∈ Finset.univ.erase (0 : Vec (2 * d)), |Hhat ω|) -
        56 * ((∑ ω : Vec (2 * d), Hhat ω * (W g ω : ℝ)) / (2 : ℝ) ^ (2 * d)) / (2 : ℝ) ^ (2 * d)) ^ 2) :
    448 < ∑ z : Vec (2 * d), ((8 : ℝ) ^ 2 - (w z) ^ 2) := by
  set N : ℝ := (2 : ℝ) ^ (2 * d)
  have hN_pos : 0 < N := by positivity
  -- Prove `0 ≤ μ₂ - μ₁^2 / N` directly via Parseval/Cauchy–Schwarz on `H`!
  have hVH_nn : 0 ≤ (∑ ω : Vec (2 * d), (Hhat ω) ^ 2) / N -
      ((∑ ω : Vec (2 * d), Hhat ω * (W g ω : ℝ)) / N) ^ 2 / N := by
    let H : Vec (2 * d) → ℝ := fun z => walshR Hhat z / N
    have hwalsh_H : ∀ ω : Vec (2 * d), walshR H ω = Hhat ω := fun ω => by
      have h1 : H = fun z => (1 / N) * walshR Hhat z := funext fun z => by simp [H, div_eq_mul_inv, mul_comm]
      rw [h1, walshR_smul, walshR_walshR]; field_simp; rfl
    have hpl := sum_walshR_mul H (fun z => sgnR (g z))
    simp_rw [hwalsh_H, walshR_sgn] at hpl
    have hpa := parsevalR H
    simp_rw [hwalsh_H] at hpa
    set μ₁ : ℝ := (∑ ω : Vec (2 * d), Hhat ω * (W g ω : ℝ)) / N
    set μ₂ : ℝ := (∑ ω : Vec (2 * d), (Hhat ω) ^ 2) / N
    have hsum_sH : ∑ z : Vec (2 * d), sgnR (g z) * H z = μ₁ := by
      have hcomm : ∑ z : Vec (2 * d), sgnR (g z) * H z = ∑ z : Vec (2 * d), H z * sgnR (g z) :=
        Finset.sum_congr rfl fun z _ => mul_comm _ _
      rw [hcomm]; exact (eq_div_iff (ne_of_gt hN_pos)).mpr (by linarith only [hpl])
    have hsum_Hsq : ∑ z : Vec (2 * d), (H z) ^ 2 = μ₂ :=
      (eq_div_iff (ne_of_gt hN_pos)).mpr (by linarith only [hpa])
    have hcard : (Finset.univ : Finset (Vec (2 * d))).card = 2 ^ (2 * d) := by
      rw [Finset.card_univ, card_vec]
    have hsum_sq : ∑ z : Vec (2 * d), (sgnR (g z) * H z - μ₁ / N) ^ 2 = μ₂ - μ₁ ^ 2 / N := by
      have hexp : ∀ z : Vec (2 * d), (sgnR (g z) * H z - μ₁ / N) ^ 2 =
          (H z) ^ 2 - 2 * (μ₁ / N) * (sgnR (g z) * H z) + (μ₁ / N) ^ 2 := fun z => by
        have hsq := sgnR_sq (g z); linear_combination (H z) ^ 2 * hsq
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, hsum_Hsq, hsum_sH]
      change μ₂ - 2 * (μ₁ / N) * μ₁ + N * (μ₁ / N) ^ 2 = _
      field_simp; ring
    rw [← hsum_sq]
    exact Finset.sum_nonneg fun z _ => sq_nonneg _
  have hle_lhs : (448 - 3136 / N) *
      ((∑ ω : Vec (2 * d), (Hhat ω) ^ 2) / N -
        ((∑ ω : Vec (2 * d), Hhat ω * (W g ω : ℝ)) / N) ^ 2 / N) ≤
      448 * ((∑ ω : Vec (2 * d), (Hhat ω) ^ 2) / N -
        ((∑ ω : Vec (2 * d), Hhat ω * (W g ω : ℝ)) / N) ^ 2 / N) := by
    have h3136 : (0 : ℝ) ≤ 3136 / N := by positivity
    nlinarith only [hVH_nn, h3136]
  exact bessel_l2_deficit_contradiction hd g w hwP hwS Hhat hμ₁_nn hlin (lt_of_le_of_lt hle_lhs hquad)

/-! ### Exact Parseval Peak Count for Subcase `Ib` (All `d ≥ 4`) -/

/-- For any `d ≥ 4` and any Subcase `Ib` function `g` (`∀ ω, 8 ∣ (W g ω - 4)`,
    `∀ ω, |W g ω| ≤ 2^d + 4`), letting `Q ω := ((W g ω - 4)/8 : ZMod 2)`,
    `y ω := sgn (Q ω) * W g ω`, `S_y := ∑ ω, y ω`, and `S_+ := {ω : y ω = 2^d + 4}`:
    1. `∀ ω, -(2^d - 4) ≤ y ω ∧ y ω ≤ 2^d + 4`,
    2. `∀ ω, y ω = 2^d + 4 ↔ |W g ω| = 2^d + 4`,
    3. `2 * 2^(2*d) ≤ S_y`, and
    4. `(16 * 2^d - 48) * 2^(2*d) + 8 * S_y ≤ 32 * 2^d * S_+.card`. -/
lemma subcase_Ib_peak_count_lb {d : ℕ} (hd : 4 ≤ d)
    (g : Vec (2 * d) → ZMod 2)
    (hmod8 : ∀ ω : Vec (2 * d), (8 : ℤ) ∣ (W g ω - 4))
    (hW : ∀ ω : Vec (2 * d), |W g ω| ≤ (2 : ℤ) ^ d + 4) :
    let Q : Vec (2 * d) → ZMod 2 := fun ω => (((W g ω - 4) / 8 : ℤ) : ZMod 2)
    let y : Vec (2 * d) → ℤ := fun ω => sgn (Q ω) * W g ω
    let Sp : Finset (Vec (2 * d)) := Finset.univ.filter (fun ω => y ω = (2 : ℤ) ^ d + 4)
    (∀ ω : Vec (2 * d), -((2 : ℤ) ^ d - 4) ≤ y ω ∧ y ω ≤ (2 : ℤ) ^ d + 4) ∧
    (∀ ω : Vec (2 * d), y ω = (2 : ℤ) ^ d + 4 ↔ |W g ω| = (2 : ℤ) ^ d + 4) ∧
    (2 * (2 : ℤ) ^ (2 * d) ≤ ∑ ω : Vec (2 * d), y ω) ∧
    ((16 * (2 : ℤ) ^ d - 48) * (2 : ℤ) ^ (2 * d) + 8 * (∑ ω : Vec (2 * d), y ω) ≤
      32 * (2 : ℤ) ^ d * (Sp.card : ℤ)) := by
  classical
  set M : ℤ := (2 : ℤ) ^ d
  set N : ℤ := (2 : ℤ) ^ (2 * d)
  set Q : Vec (2 * d) → ZMod 2 := fun ω => (((W g ω - 4) / 8 : ℤ) : ZMod 2)
  set y : Vec (2 * d) → ℤ := fun ω => sgn (Q ω) * W g ω
  set Sp : Finset (Vec (2 * d)) := Finset.univ.filter (fun ω => y ω = M + 4)
  have hM_ge16 : (16 : ℤ) ≤ M := by
    have : (2 : ℤ) ^ 4 ≤ (2 : ℤ) ^ d := pow_le_pow_right₀ (by decide) hd
    norm_num at this; exact this
  have hN_eq : N = M ^ 2 := by simp only [N, M]; rw [pow_mul']
  have h16M : (16 : ℤ) ∣ M := by
    have : M = 16 * (2 : ℤ) ^ (d - 4) := by
      simp only [M]
      calc (2 : ℤ) ^ d = (2 : ℤ) ^ (4 + (d - 4)) := by rw [Nat.add_sub_of_le hd]
        _ = 16 * (2 : ℤ) ^ (d - 4) := by rw [pow_add]; norm_num
    exact ⟨(2 : ℤ) ^ (d - 4), this⟩
  have hmod16 : ∀ ω : Vec (2 * d), (16 : ℤ) ∣ (W g ω - 4 - 8 * ((Q ω).val : ℤ)) := fun ω => by
    have h8 := Int.mul_ediv_cancel' (hmod8 ω)
    set k := (W g ω - 4) / 8
    have h2 : (2 : ℤ) ∣ (k - ((Q ω).val : ℤ)) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
      rw [Int.cast_sub, Int.cast_natCast]
      have hval : ((Q ω).val : ZMod 2) = Q ω := by
        rcases zmod2_cases (Q ω) with h | h <;> rw [h] <;> decide
      rw [hval]; simp [Q, k]
    rcases h2 with ⟨t, ht⟩; exact ⟨t, by linarith⟩
  have hy_mod16 : ∀ ω : Vec (2 * d), (16 : ℤ) ∣ (y ω - 4) := fun ω => by
    rcases hmod16 ω with ⟨t, ht⟩
    rcases zmod2_cases (Q ω) with hq | hq
    · rw [hq, ZMod.val_zero] at ht
      have hy : y ω = W g ω := by simp [y, hq, sgn_zero]
      exact ⟨t, by omega⟩
    · rw [hq, ZMod.val_one] at ht
      have hy : y ω = -W g ω := by simp [y, hq, sgn_one]
      exact ⟨-t - 1, by omega⟩
  have hy_bd : ∀ ω : Vec (2 * d), -(M - 4) ≤ y ω ∧ y ω ≤ M + 4 := fun ω => by
    have habs : |y ω| ≤ M + 4 := by
      simp only [y, abs_mul, abs_sgn, one_mul]; exact hW ω
    have hle := abs_le.mp habs
    rcases hy_mod16 ω with ⟨t, ht⟩
    rcases h16M with ⟨q, hq⟩
    exact ⟨by omega, hle.2⟩
  have hy_iff : ∀ ω : Vec (2 * d), y ω = M + 4 ↔ |W g ω| = M + 4 := fun ω => by
    have hbd := hy_bd ω
    have habs : |y ω| = |W g ω| := by simp only [y, abs_mul, abs_sgn, one_mul]
    rw [← habs]
    constructor
    · intro h; rw [h, abs_of_nonneg (by omega)]
    · intro h
      rcases eq_or_eq_neg_of_abs_eq h with hp | hn
      · exact hp
      · omega
  -- Parseval `∑ y^2 = N^2`!
  have hP : ∑ ω : Vec (2 * d), (y ω) ^ 2 = N ^ 2 := by
    have hsq : ∀ ω : Vec (2 * d), (y ω) ^ 2 = (W g ω) ^ 2 := fun ω => by
      simp only [y, mul_pow, sgn_sq, one_mul]
    simp_rw [hsq]
    have hp := parseval_W g
    rw [hp]; simp only [N]; rw [← pow_mul]; congr 1; omega
  -- Lower bound `2 * N ≤ ∑ y` from `y^2 ≤ M^2 - 16 + 8 * y`!
  have hSy_lb : 2 * N ≤ ∑ ω : Vec (2 * d), y ω := by
    have hpt : ∀ ω : Vec (2 * d), (y ω) ^ 2 ≤ M ^ 2 - 16 + 8 * y ω := fun ω => by
      have h := hy_bd ω
      have hfac : M ^ 2 - 16 + 8 * y ω - (y ω) ^ 2 = (M + 4 - y ω) * (y ω + (M - 4)) := by ring
      have hnn : 0 ≤ (M + 4 - y ω) * (y ω + (M - 4)) := mul_nonneg (by omega) (by omega)
      linarith
    have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hpt ω
    rw [hP, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_vec,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum] at hsum
    change N ^ 2 ≤ N * (M ^ 2 - 16) + 8 * ∑ ω, y ω at hsum
    rw [hN_eq] at hsum ⊢
    nlinarith only [hsum]
  -- Peak count lower bound from `ω ∉ Sp ⟹ y ω ≤ M - 12 ⟹ y^2 ≤ (M - 4)(M - 12) - 8 y`!
  have hpeak : (16 * M - 48) * N + 8 * (∑ ω : Vec (2 * d), y ω) ≤ 32 * M * (Sp.card : ℤ) := by
    have hpt : ∀ ω : Vec (2 * d),
        (y ω) ^ 2 ≤ (M - 4) * (M - 12) - 8 * y ω + if ω ∈ Sp then 32 * M else 0 := fun ω => by
      by_cases hmem : ω ∈ Sp
      · rw [if_pos hmem]
        have hy_eq : y ω = M + 4 := (Finset.mem_filter.mp hmem).2
        rw [hy_eq]; ring_nf; rfl
      · rw [if_neg hmem]
        have hne : y ω ≠ M + 4 := fun h => hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hbd := hy_bd ω
        rcases hy_mod16 ω with ⟨t, ht⟩
        rcases h16M with ⟨q, hq⟩
        have hy_le : y ω ≤ M - 12 := by omega
        have hfac : (M - 4) * (M - 12) - 8 * y ω - (y ω) ^ 2 =
            (M - 12 - y ω) * (y ω + (M - 4)) := by ring
        have hnn : 0 ≤ (M - 12 - y ω) * (y ω + (M - 4)) := mul_nonneg (by omega) (by omega)
        linarith
    have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hpt ω
    rw [hP, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      card_vec, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_const, nsmul_eq_mul] at hsum
    change N ^ 2 ≤ N * ((M - 4) * (M - 12)) - 8 * (∑ ω, y ω) + (Sp.card : ℤ) * (32 * M) at hsum
    have hN2 : N ^ 2 = N * M ^ 2 := by rw [hN_eq]; ring
    linarith only [hsum, hN2]
  exact ⟨hy_bd, hy_iff, hSy_lb, hpeak⟩

/-! ### Theorem 1: Complete Real-Valued Subcase `Ib` Elimination Across ALL `d ≥ 4` -/

/-- **Theorem 1 (Complete Real-Valued Elimination of Subcase `Ib`, All `d ≥ 4`)**:
    For EVERY `d ≥ 4` (`2n ≥ 14`), EVERY Subcase `Ib` sign pattern `g : Vec (2*d) → ZMod 2`
    (`∀ ω, 8 ∣ (W g ω - 4)`, `|W g 0| = 4`, `∀ ω, |W g ω| ≤ 2^d + 4`), and EVERY REAL vector
    `w ∈ 𝒫_d(8, 8)` sign-compatible with `g`:
      `448 < ∑ z, ((8 : ℝ)^2 - (w z)^2)`. -/
theorem e2n_minus_3_subcase_Ib_complete {d : ℕ} (hd : 4 ≤ d)
    (g : Vec (2 * d) → ZMod 2)
    (hmod8 : ∀ ω : Vec (2 * d), (8 : ℤ) ∣ (W g ω - 4))
    (hW0 : |W g 0| = 4)
    (hW : ∀ ω : Vec (2 * d), |W g ω| ≤ (2 : ℤ) ^ d + 4)
    (w : Vec (2 * d) → ℝ) (hwP : InPolytope d 8 8 w) (hwS : HasSign g w) :
    448 < ∑ z : Vec (2 * d), ((8 : ℝ) ^ 2 - (w z) ^ 2) := by
  classical
  set M : ℝ := (2 : ℝ) ^ d
  set N : ℝ := (2 : ℝ) ^ (2 * d)
  have hM_ge16 : (16 : ℝ) ≤ M := by
    have : (2 : ℝ) ^ 4 ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
    norm_num at this; exact this
  have hN_eq : N = M ^ 2 := by simp only [N, M]; rw [pow_mul']
  have hM_pos : 0 < M := by positivity
  have hN_pos : 0 < N := by positivity
  -- Apply `subcase_Ib_peak_count_lb`!
  rcases subcase_Ib_peak_count_lb hd g hmod8 hW with ⟨_, hy_iff, hSy_lb, hpeak⟩
  set Q : Vec (2 * d) → ZMod 2 := fun ω => (((W g ω - 4) / 8 : ℤ) : ZMod 2)
  set y : Vec (2 * d) → ℤ := fun ω => sgn (Q ω) * W g ω
  set Sp : Finset (Vec (2 * d)) := Finset.univ.filter (fun ω => y ω = (2 : ℤ) ^ d + 4)
  have h0_not_Sp : (0 : Vec (2 * d)) ∉ Sp := by
    intro h0
    have heq := (hy_iff 0).mp (Finset.mem_filter.mp h0).2
    have hM16 : (16 : ℤ) ≤ (2 : ℤ) ^ d := by
      have : (2 : ℤ) ^ 4 ≤ (2 : ℤ) ^ d := pow_le_pow_right₀ (by decide) hd
      norm_num at this; exact this
    omega
  -- Peak density `θ := Sp.card / N ≥ (M - 2) / (2 * M)`!
  set θ : ℝ := (Sp.card : ℝ) / N
  have hθ_lb : (M - 2) / (2 * M) ≤ θ := by
    have hInt : 16 * ((2 : ℤ) ^ d - 2) * (2 : ℤ) ^ (2 * d) ≤ 32 * (2 : ℤ) ^ d * (Sp.card : ℤ) := by
      linarith only [hpeak, hSy_lb]
    have hR : 16 * (M - 2) * N ≤ 32 * M * (Sp.card : ℝ) := by
      have := (by exact_mod_cast hInt :
        ((16 * ((2 : ℤ) ^ d - 2) * (2 : ℤ) ^ (2 * d) : ℤ) : ℝ) ≤
        ((32 * (2 : ℤ) ^ d * (Sp.card : ℤ) : ℤ) : ℝ))
      simpa [M, N] using this
    rw [div_le_div_iff₀ (by positivity) hN_pos]
    nlinarith only [hR]
  have hθ_pos : 0 < θ := by
    have : (0 : ℝ) < (M - 2) / (2 * M) := div_pos (by linarith) (by linarith)
    linarith
  -- Choose Fourier peak profile `Hhat ω := if ω ∈ Sp then sgnR (Q ω) else 0`!
  let Hhat : Vec (2 * d) → ℝ := fun ω => if ω ∈ Sp then sgnR (Q ω) else 0
  have hμ₁_eq : (∑ ω : Vec (2 * d), Hhat ω * (W g ω : ℝ)) / N = θ * (M + 4) := by
    have hpt : ∀ ω : Vec (2 * d), Hhat ω * (W g ω : ℝ) = if ω ∈ Sp then M + 4 else 0 := fun ω => by
      simp only [Hhat]
      by_cases hmem : ω ∈ Sp
      · rw [if_pos hmem, if_pos hmem]
        have hy_eq : sgn (Q ω) * W g ω = (2 : ℤ) ^ d + 4 := (Finset.mem_filter.mp hmem).2
        have hC : ((sgn (Q ω) * W g ω : ℤ) : ℝ) = (((2 : ℤ) ^ d + 4 : ℤ) : ℝ) := by exact_mod_cast hy_eq
        simpa [M, sgnR] using hC
      · simp [hmem]
    simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    simp only [θ]; ring
  have hμ₂_eq : (∑ ω : Vec (2 * d), (Hhat ω) ^ 2) / N = θ := by
    have hpt : ∀ ω : Vec (2 * d), (Hhat ω) ^ 2 = if ω ∈ Sp then (1 : ℝ) else 0 := fun ω => by
      simp only [Hhat]; split_ifs
      · exact sgnR_sq (Q ω)
      · norm_num
    simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
  have hLH_eq : ∑ ω ∈ Finset.univ.erase (0 : Vec (2 * d)), |Hhat ω| = (Sp.card : ℝ) := by
    have hpt : ∀ ω ∈ Finset.univ.erase (0 : Vec (2 * d)), |Hhat ω| = if ω ∈ Sp then (1 : ℝ) else 0 := fun ω _ => by
      simp only [Hhat]; split_ifs
      · exact abs_sgnR (Q ω)
      · simp
    rw [Finset.sum_congr rfl hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hfilt : (Finset.univ.erase (0 : Vec (2 * d))).filter (fun ω => ω ∈ Sp) = Sp := by
      ext ω; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => h.2, fun h => ⟨fun h0 => h0_not_Sp (h0 ▸ h), h⟩⟩
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- Apply `bessel_l2_deficit_simple`!
  apply bessel_l2_deficit_simple hd g w hwP hwS Hhat
  · rw [show (2 : ℝ) ^ (2 * d) = N from rfl, hμ₁_eq]; positivity
  · rw [show (2 : ℝ) ^ (2 * d) = N from rfl, show (2 : ℝ) ^ d = M from rfl, hμ₁_eq, hLH_eq]
    have hlin_eq : 8 * (θ * (M + 4)) - (8 * M + 8) / N * (Sp.card : ℝ) -
        56 * (θ * (M + 4)) / N = θ * (24 * M ^ 2 - 56 * M - 224) / M ^ 2 := by
      simp only [θ]; rw [hN_eq]; field_simp; ring
    rw [hlin_eq]
    have hnum_pos : 0 ≤ 24 * M ^ 2 - 56 * M - 224 := by nlinarith only [hM_ge16]
    exact div_nonneg (mul_nonneg (le_of_lt hθ_pos) hnum_pos) (sq_nonneg M)
  · rw [show (2 : ℝ) ^ (2 * d) = N from rfl, show (2 : ℝ) ^ d = M from rfl, hμ₁_eq, hμ₂_eq, hLH_eq]
    have hlin_eq : 8 * (θ * (M + 4)) - (8 * M + 8) / N * (Sp.card : ℝ) -
        56 * (θ * (M + 4)) / N = θ * (24 * M ^ 2 - 56 * M - 224) / M ^ 2 := by
      simp only [θ]; rw [hN_eq]; field_simp; ring
    rw [hlin_eq]
    -- Reduce to `448 < θ * (448 * (M + 4)^2 / M^2 + (24 M^2 - 56 M - 224)^2 / M^4)`!
    have hbrack_pos : 0 < 448 * M ^ 2 * (M + 4) ^ 2 + (24 * M ^ 2 - 56 * M - 224) ^ 2 := by positivity
    -- Exact all-positive polynomial at `M = 16 + t` (`t ≥ 0`)!
    set t : ℝ := M - 16
    have ht : 0 ≤ t := by linarith only [hM_ge16]
    have hM_t : M = 16 + t := by linarith
    have hpoly : 896 * M ^ 5 < (M - 2) * (448 * M ^ 2 * (M + 4) ^ 2 + (24 * M ^ 2 - 56 * M - 224) ^ 2) := by
      have hid : (M - 2) * (448 * M ^ 2 * (M + 4) ^ 2 + (24 * M ^ 2 - 56 * M - 224) ^ 2) - 896 * M ^ 5 =
          56096768 + 22179840 * t + 3391872 * t ^ 2 + 251712 * t ^ 3 + 9088 * t ^ 4 + 128 * t ^ 5 := by
        rw [hM_t]; ring
      have hpos : 0 < 56096768 + 22179840 * t + 3391872 * t ^ 2 + 251712 * t ^ 3 +
          9088 * t ^ 4 + 128 * t ^ 5 := by positivity
      linarith only [hid, hpos]
    have hM4_pos : (0 : ℝ) < M ^ 4 := by positivity
    have h2M_pos : (0 : ℝ) < 2 * M := by positivity
    have hθ_mul : (M - 2) * (448 * M ^ 2 * (M + 4) ^ 2 + (24 * M ^ 2 - 56 * M - 224) ^ 2) ≤
        (2 * M * θ) * (448 * M ^ 2 * (M + 4) ^ 2 + (24 * M ^ 2 - 56 * M - 224) ^ 2) := by
      have h1 : M - 2 ≤ 2 * M * θ := by
        have := (div_le_iff₀ h2M_pos).mp hθ_lb; linarith
      exact mul_le_mul_of_nonneg_right h1 (le_of_lt hbrack_pos)
    have hstrict : 448 * M ^ 4 < θ * (448 * M ^ 2 * (M + 4) ^ 2 + (24 * M ^ 2 - 56 * M - 224) ^ 2) := by
      have h2 : 896 * M ^ 5 < (2 * M * θ) * (448 * M ^ 2 * (M + 4) ^ 2 + (24 * M ^ 2 - 56 * M - 224) ^ 2) :=
        lt_of_lt_of_le hpoly hθ_mul
      nlinarith only [h2, hM_pos]
    have hmul_θ : 448 * M ^ 4 * θ <
        θ ^ 2 * (448 * M ^ 2 * (M + 4) ^ 2 + (24 * M ^ 2 - 56 * M - 224) ^ 2) := by
      have := mul_lt_mul_of_pos_right hstrict hθ_pos
      linarith only [this]
    have hrew : (θ * (24 * M ^ 2 - 56 * M - 224) / M ^ 2) ^ 2 -
        448 * (θ - (θ * (M + 4)) ^ 2 / N) =
        (θ ^ 2 * (448 * M ^ 2 * (M + 4) ^ 2 + (24 * M ^ 2 - 56 * M - 224) ^ 2) - 448 * M ^ 4 * θ) / M ^ 4 := by
      rw [hN_eq]; field_simp; ring
    have hdiv_pos : 0 < (θ ^ 2 * (448 * M ^ 2 * (M + 4) ^ 2 + (24 * M ^ 2 - 56 * M - 224) ^ 2) -
        448 * M ^ 4 * θ) / M ^ 4 := div_pos (by linarith only [hmul_θ]) hM4_pos
    linarith only [hrew, hdiv_pos]

end E2nMinus3
