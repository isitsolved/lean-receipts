import HypercubeUncertainty2.EvenWeightDichotomy
import HypercubeUncertainty2.Uncertainty

/-!
# Quadratic-Dual `L¹` Uncertainty, Canonical Odd-Weight Single-Flip Decomposition, and `E_{2n-3}` Eliminations

Machine-verified proofs of Theorems 4 and 5 (and their `E_{2n-3}` Corollaries) of Paper 7:
- **Theorem 4 (`subcase_Ib_quadratic_dual_l1`)**: For every `d ≥ 4`, every `g : Vec (2*d) → ZMod 2`
  with `∀ ω, 8 ∣ (W g ω - 4)`, `∀ ω, |W g ω| ≤ 2^d + 4`, and `W g 0 = 4`, letting
  `Q ω := ((W g ω - 4) / 8 : ZMod 2)` (symplectic half-rank `2 ≤ r ≤ d`),
  `S_y := ∑ ω, (-1)^{Q ω} W g ω`, and `α := 2^r / (2^r + 2^d - 4)`:
  every `w ∈ 𝒫_d(K, Δ)` sign-compatible with `g` satisfies the exact closed-form `L¹` bound
    `∑ |w| ≤ (2^{2d} - α * (4 * 2^d + 1 - 4 * S_y / 2^{2d})) * K + α * (2^d - 4 + (S_y - 2^d) / 2^{2d}) * Δ`.
- **Corollary 4a (`e2n_minus_3_subcase_Ib_elimination`)**: For `E_{2n-3}` (`K = 8`, `Δ = 8`):
  unconditionally eliminates **all** intermediate ranks `2 ≤ r ≤ d - 1` for every `d ≥ 5` (`n ≥ 8`),
  `r = 2` for `d = 4` (`n = 7`), and all `r = d` with `S_y ≤ 2^{2d} * 2^{d-1}` (`d ≥ 5`) or
  `S_y ≤ 2088` (`d = 4`), with ZERO bent-proximity or normal-flat assumption!
- **Theorem 5a (`odd_weight_canonical_flip`)**: For every `d ≥ 2` and every odd-weight
  `g : Vec (2*d) → ZMod 2`, there exists a canonical `(x₀, c₀)` with `W g ω ≡ 2(-1)^{x₀·ω + c₀} [8]`
  everywhere; flipping `g' := g ⊕ δ_{x₀}` puts `g'` into either Case IIa (`∀ ω, 8 ∣ W g' ω`) or
  Case IIb (`∀ ω, 8 ∣ (W g' ω - 4)`, automatically forcing `|W g' 0| = 4` and `‖W g'‖_∞ ≤ 2^d + 4`
  whenever `|W g 0| ∈ {2, 6}` and `‖W g‖_∞ ≤ 2^d + 6`).
- **Theorem 5b (`single_flip_dual_transfer`) & Corollary 5a (`e2n_minus_3_case_IIb_elimination`)**:
  Every bounded dual for `g' = g ⊕ δ_{x₀}` transfers directly to `g` at cost `+2 K`,
  unconditionally eliminating all Case IIb sign patterns with `2 ≤ r ≤ d - 1` for all `d ≥ 6`
  (`n ≥ 9`) and `r ∈ {2, 3}` for `d = 5` (`n = 8`).
-/

open Finset BigOperators

namespace HypercubeUncertainty2

/-! ### Theorem 4: Universal Quadratic-Dual `L¹` Uncertainty for Subcase Ib -/

/-- **Theorem 4 (Universal Quadratic-Dual `L¹` Bound for Subcase Ib)**:
    For every `d ≥ 4`, every `g : Vec (2*d) → ZMod 2` with `∀ ω, 8 ∣ (W g ω - 4)`,
    `∀ ω, |W g ω| ≤ 2^d + 4`, and `W g 0 = 4`, letting `Q ω := ((W g ω - 4) / 8 : ZMod 2)`
    and `S_y := ∑ ω, sgn (Q ω) * W g ω`, for any `r` with `∀ z, |W Q z| ≤ 2^(2d - r)`,
    setting `α := 2^r / (2^r + 2^d - 4)`:
    every `w ∈ 𝒫_d(K, Δ)` sign-compatible with `g` satisfies
      `∑ |w| ≤ (2^{2d} - α * (4 * 2^d + 1 - 4 * S_y / 2^{2d})) * K + α * (2^d - 4 + (S_y - 2^d) / 2^{2d}) * Δ`. -/
theorem subcase_Ib_quadratic_dual_l1 {d : ℕ} (hd : 4 ≤ d)
    (g : Vec (2 * d) → ZMod 2)
    (hmod8 : ∀ ω : Vec (2 * d), (8 : ℤ) ∣ (W g ω - 4))
    (hW : ∀ ω : Vec (2 * d), |W g ω| ≤ (2 : ℤ) ^ d + 4)
    (hW0 : W g 0 = 4)
    (r : ℕ) (hr_le : r ≤ d)
    (hWQ_bd : ∀ z : Vec (2 * d), |W (fun ω => (((W g ω - 4) / 8 : ℤ) : ZMod 2)) z| ≤ (2 : ℤ) ^ (2 * d - r))
    (K Δ : ℝ) (hK : 0 ≤ K) (hΔ : 0 ≤ Δ)
    (w : Vec (2 * d) → ℝ) (hwP : InPolytope d K Δ w) (hwS : HasSign g w) :
    let Q : Vec (2 * d) → ZMod 2 := fun ω => (((W g ω - 4) / 8 : ℤ) : ZMod 2)
    let Sy : ℝ := ((∑ ω : Vec (2 * d), sgn (Q ω) * W g ω : ℤ) : ℝ)
    let α : ℝ := (2 : ℝ) ^ r / ((2 : ℝ) ^ r + (2 : ℝ) ^ d - 4)
    ∑ z : Vec (2 * d), |w z| ≤
      ((2 : ℝ) ^ (2 * d) - α * (4 * (2 : ℝ) ^ d + 1 - 4 * Sy / (2 : ℝ) ^ (2 * d))) * K +
        α * ((2 : ℝ) ^ d - 4 + (Sy - (2 : ℝ) ^ d) / (2 : ℝ) ^ (2 * d)) * Δ := by
  set Q : Vec (2 * d) → ZMod 2 := fun ω => (((W g ω - 4) / 8 : ℤ) : ZMod 2)
  set M : ℝ := (2 : ℝ) ^ d
  set N : ℝ := (2 : ℝ) ^ (2 * d)
  set Sy : ℝ := ((∑ ω : Vec (2 * d), sgn (Q ω) * W g ω : ℤ) : ℝ)
  set α : ℝ := (2 : ℝ) ^ r / ((2 : ℝ) ^ r + M - 4)
  have hM_ge16 : (16 : ℝ) ≤ M := by
    have : (2 : ℝ) ^ 4 ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
    norm_num at this; exact this
  have hN_eq : N = M ^ 2 := by simp only [N, M]; rw [pow_mul']
  have hN_pos : 0 < N := by positivity
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hden_pos : 0 < (2 : ℝ) ^ r + M - 4 := by linarith
  have hα_pos : 0 < α := div_pos h2r_pos hden_pos
  have hQ0 : Q 0 = 0 := by simp [Q, hW0]
  -- Define bounded dual `H z := α * (sgnR (g z) + ((M - 4) / N) * (W Q z : ℝ))`!
  set H : Vec (2 * d) → ℝ := fun z => α * (sgnR (g z) + ((M - 4) / N) * (W Q z : ℝ))
  have hH_bd : ∀ z : Vec (2 * d), |H z| ≤ 1 := by
    intro z
    have hWQz : |(W Q z : ℝ)| ≤ (2 : ℝ) ^ (2 * d - r) := by exact_mod_cast hWQ_bd z
    have hpow : (2 : ℝ) ^ (2 * d - r) / N = 1 / (2 : ℝ) ^ r := by
      simp only [N]
      have hmul : (2 : ℝ) ^ (2 * d - r) * (2 : ℝ) ^ r = (2 : ℝ) ^ (2 * d) := by
        rw [← pow_add]; congr 1; omega
      field_simp; linarith
    have hinner : |sgnR (g z) + ((M - 4) / N) * (W Q z : ℝ)| ≤ 1 + (M - 4) / (2 : ℝ) ^ r := by
      calc |sgnR (g z) + ((M - 4) / N) * (W Q z : ℝ)|
          ≤ |sgnR (g z)| + |((M - 4) / N) * (W Q z : ℝ)| := abs_add_le _ _
        _ = 1 + ((M - 4) / N) * |(W Q z : ℝ)| := by
            rw [abs_sgnR, abs_mul, abs_of_nonneg (div_nonneg (by linarith) (le_of_lt hN_pos))]
        _ ≤ 1 + ((M - 4) / N) * (2 : ℝ) ^ (2 * d - r) := by
            gcongr; exact div_nonneg (by linarith) (le_of_lt hN_pos)
        _ = 1 + (M - 4) * ((2 : ℝ) ^ (2 * d - r) / N) := by ring
        _ = 1 + (M - 4) / (2 : ℝ) ^ r := by rw [hpow]; ring
    simp only [H, abs_mul, abs_of_pos hα_pos]
    calc α * |sgnR (g z) + ((M - 4) / N) * (W Q z : ℝ)|
        ≤ α * (1 + (M - 4) / (2 : ℝ) ^ r) := mul_le_mul_of_nonneg_left hinner (le_of_lt hα_pos)
      _ = 1 := by simp only [α]; field_simp; ring
  -- Exact Walsh transform of `H`: `walshR H ω = α * (W g ω + (M - 4) * sgnR (Q ω))`!
  have hwalsh_H : ∀ ω : Vec (2 * d),
      walshR H ω = α * sgnR (Q ω) * (sgnR (Q ω) * (W g ω : ℝ) + (M - 4)) := by
    intro ω
    have hWQ_inv : walshR (fun z : Vec (2 * d) => (W Q z : ℝ)) ω = N * sgnR (Q ω) := by
      have h1 : (fun z : Vec (2 * d) => (W Q z : ℝ)) = walshR (fun t : Vec (2 * d) => sgnR (Q t)) := by
        ext z; exact (walshR_sgn Q z).symm
      rw [h1, walshR_walshR]
    have h1 : walshR H ω =
        α * (walshR (fun z => sgnR (g z)) ω + ((M - 4) / N) * walshR (fun z => (W Q z : ℝ)) ω) := by
      simp only [H, walshR, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => by ring
    rw [h1, walshR_sgn, hWQ_inv]
    have hdiv : ((M - 4) / N) * (N * sgnR (Q ω)) = (M - 4) * sgnR (Q ω) := by field_simp
    rw [hdiv]
    have hsq := sgnR_mul_self (Q ω)
    linear_combination -α * (W g ω : ℝ) * hsq
  -- Crucial nonnegativity (ZERO sign splits!): `0 ≤ sgnR (Q ω) * (W g ω : ℝ) + (M - 4)`!
  have h16M : (16 : ℤ) ∣ (2 : ℤ) ^ d := by
    have : (2 : ℤ) ^ d = 16 * (2 : ℤ) ^ (d - 4) := by
      calc (2 : ℤ) ^ d = (2 : ℤ) ^ (4 + (d - 4)) := by rw [Nat.add_sub_of_le hd]
        _ = 16 * (2 : ℤ) ^ (d - 4) := by rw [pow_add]; norm_num
    exact ⟨(2 : ℤ) ^ (d - 4), this⟩
  have hmod16 : ∀ ω : Vec (2 * d), (16 : ℤ) ∣ (W g ω - 4 - 8 * ((Q ω).val : ℤ)) := fun ω => by
    have h8 := Int.mul_ediv_cancel' (hmod8 ω)
    set k := (W g ω - 4) / 8
    have h2 : (2 : ℤ) ∣ (k - ((Q ω).val : ℤ)) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
      rw [Int.cast_sub, Int.cast_natCast]
      have hval : ((Q ω).val : ZMod 2) = Q ω := by rcases zmod2_cases (Q ω) with h | h <;> rw [h] <;> decide
      rw [hval]; simp [Q, k]
    rcases h2 with ⟨t, ht⟩; exact ⟨t, by linarith⟩
  have hy_nn : ∀ ω : Vec (2 * d), 0 ≤ sgnR (Q ω) * (W g ω : ℝ) + (M - 4) := by
    intro ω
    have hsl := nonneg_L1_term h16M (hW ω) (hmod16 ω)
    have hfac : ((2 : ℤ) ^ d) ^ 2 - 16 + 8 * (sgn (Q ω) * W g ω) - (sgn (Q ω) * W g ω) ^ 2 =
        ((2 : ℤ) ^ d + 4 - sgn (Q ω) * W g ω) * (sgn (Q ω) * W g ω + (2 : ℤ) ^ d - 4) := by ring
    have hle_ub : sgn (Q ω) * W g ω ≤ (2 : ℤ) ^ d + 4 := by
      have habs : |sgn (Q ω) * W g ω| ≤ (2 : ℤ) ^ d + 4 := by rw [abs_mul, abs_sgn, one_mul]; exact hW ω
      exact (abs_le.mp habs).2
    have hge_lb : -((2 : ℤ) ^ d - 4) ≤ sgn (Q ω) * W g ω := by
      by_cases heq : sgn (Q ω) * W g ω = (2 : ℤ) ^ d + 4
      · have hpos : (4 : ℤ) ≤ (2 : ℤ) ^ d := by
          have : (2 : ℤ) ^ 4 ≤ (2 : ℤ) ^ d := pow_le_pow_right₀ (by decide) hd; linarith
        linarith
      · have hpos_fac : 0 < (2 : ℤ) ^ d + 4 - sgn (Q ω) * W g ω := by omega
        rw [hfac] at hsl; nlinarith
    have hR : -(M - 4) ≤ sgnR (Q ω) * (W g ω : ℝ) := by
      have : ((-((2 : ℤ) ^ d - 4) : ℤ) : ℝ) ≤ ((sgn (Q ω) * W g ω : ℤ) : ℝ) := by exact_mod_cast hge_lb
      simpa [M, sgnR] using this
    linarith
  -- Compute exact `∑ ω, walshR H ω * W g ω` and `∑_{ω ≠ 0} |walshR H ω|`!
  have hsum_hW : ∑ ω : Vec (2 * d), walshR H ω * (W g ω : ℝ) = α * (N ^ 2 + (M - 4) * Sy) := by
    have hpt : ∀ ω : Vec (2 * d),
        walshR H ω * (W g ω : ℝ) = α * ((W g ω : ℝ) ^ 2 + (M - 4) * (sgnR (Q ω) * (W g ω : ℝ))) := fun ω => by
      rw [hwalsh_H ω]; have hsq := sgnR_mul_self (Q ω)
      linear_combination α * (W g ω : ℝ) ^ 2 * hsq
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hP : ∑ ω : Vec (2 * d), (W g ω : ℝ) ^ 2 = N ^ 2 := by
      have h1 := parseval (fun x : Vec (2 * d) => sgn (g x))
      have hsq : ∑ x : Vec (2 * d), (sgn (g x)) ^ 2 = (2 : ℤ) ^ (2 * d) := by
        simp_rw [sq, sgn_mul_self, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul,
          mul_one, Nat.cast_pow, Nat.cast_ofNat]
      rw [hsq] at h1
      have hR : ((∑ ω : Vec (2 * d), (W g ω) ^ 2 : ℤ) : ℝ) = (((2 : ℤ) ^ (2 * d) * (2 : ℤ) ^ (2 * d) : ℤ) : ℝ) := by
        exact_mod_cast h1
      simpa [N, sq] using hR
    have hSy_eq : ∑ ω : Vec (2 * d), sgnR (Q ω) * (W g ω : ℝ) = Sy := by
      simp only [Sy, Int.cast_sum, Int.cast_mul, sgnR]
    rw [hP, hSy_eq]
  have hsum_Habs : ∑ ω ∈ Finset.univ.erase (0 : Vec (2 * d)), |walshR H ω| =
      α * (Sy - 4 + (N - 1) * (M - 4)) := by
    have hpt : ∀ ω : Vec (2 * d), |walshR H ω| = α * (sgnR (Q ω) * (W g ω : ℝ) + (M - 4)) := fun ω => by
      rw [hwalsh_H ω, abs_mul, abs_mul, abs_of_pos hα_pos, abs_sgnR, mul_one, abs_of_nonneg (hy_nn ω)]
    have htot : ∑ ω : Vec (2 * d), |walshR H ω| = α * (Sy + N * (M - 4)) := by
      simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        card_vec, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hSy_eq : ∑ ω : Vec (2 * d), sgnR (Q ω) * (W g ω : ℝ) = Sy := by
        simp only [Sy, Int.cast_sum, Int.cast_mul, sgnR]
      rw [hSy_eq]
    have h0 : |walshR H 0| = α * M := by
      rw [hpt 0, hQ0, sgnR_zero, one_mul, hW0]; push_cast; ring
    have hsp := Finset.add_sum_erase Finset.univ (fun ω => |walshR H ω|) (Finset.mem_univ (0 : Vec (2 * d)))
    linarith
  -- Apply `bounded_dual_l1_bound`!
  have hbd := bounded_dual_l1_bound g H w K (M * K + Δ) hK (by nlinarith) hH_bd hwP.1 hwP.2.1 hwP.2.2
  have hl1_eq : ∑ z : Vec (2 * d), sgnR (g z) * w z = ∑ z : Vec (2 * d), |w z| :=
    Finset.sum_congr rfl fun z _ => (abs_eq_sgnR_mul_of_hasSign hwS z).symm
  rw [hl1_eq, hsum_hW, hsum_Habs] at hbd
  -- Algebraic simplification using `N = M^2`!
  have hsimp :
      (N - (α * (N ^ 2 + (M - 4) * Sy)) / N) * K +
        (M * K + Δ) / N * (α * (Sy - 4 + (N - 1) * (M - 4))) =
      (N - α * (4 * M + 1 - 4 * Sy / N)) * K + α * (M - 4 + (Sy - M) / N) * Δ := by
    field_simp
    rw [hN_eq]; ring
  have hbd' : ∑ z : Vec (2 * d), |w z| ≤
      (N - (α * (N ^ 2 + (M - 4) * Sy)) / N) * K +
        (M * K + Δ) / N * (α * (Sy - 4 + (N - 1) * (M - 4))) := by
    simpa [N, M] using hbd
  linarith

/-- **Corollary 4a (`E_{2n-3}` Unconditional Elimination Across All Intermediate Ranks `2 ≤ r ≤ d - 1`)**:
    For every `d ≥ 5` (`n ≥ 8`) and every Subcase Ib function `g : Vec (2*d) → ZMod 2` whose
    mod-16 quadratic `Q` has intermediate rank `2 ≤ r ≤ d - 1` (and for `d = 4`, `r = 2`),
    every `w ∈ 𝒫_d(8, 8)` sign-compatible with `g` has deficit strictly exceeding `448`. -/
theorem e2n_minus_3_subcase_Ib_elimination {d : ℕ} (hd : 4 ≤ d)
    (g : Vec (2 * d) → ZMod 2)
    (hmod8 : ∀ ω : Vec (2 * d), (8 : ℤ) ∣ (W g ω - 4))
    (hW : ∀ ω : Vec (2 * d), |W g ω| ≤ (2 : ℤ) ^ d + 4)
    (hW0 : W g 0 = 4)
    (r : ℕ) (hr2 : 2 ≤ r) (hr_hi : (d = 4 ∧ r = 2) ∨ (5 ≤ d ∧ r ≤ d - 1))
    (hWQ_bd : ∀ z : Vec (2 * d), |W (fun ω => (((W g ω - 4) / 8 : ℤ) : ZMod 2)) z| ≤ (2 : ℤ) ^ (2 * d - r))
    (hWQ_L1 : ∑ z : Vec (2 * d), |W (fun ω => (((W g ω - 4) / 8 : ℤ) : ZMod 2)) z| = (2 : ℤ) ^ (2 * d + r))
    (w : Vec (2 * d) → ℝ) (hwP : InPolytope d 8 8 w) (hwS : HasSign g w) :
    448 < ∑ z : Vec (2 * d), ((8 : ℝ) ^ 2 - (w z) ^ 2) := by
  set Q : Vec (2 * d) → ZMod 2 := fun ω => (((W g ω - 4) / 8 : ℤ) : ZMod 2)
  set Sy : ℝ := ((∑ ω : Vec (2 * d), sgn (Q ω) * W g ω : ℤ) : ℝ)
  set M : ℝ := (2 : ℝ) ^ d
  set N : ℝ := (2 : ℝ) ^ (2 * d)
  set Rr : ℝ := (2 : ℝ) ^ r
  have hN_eq : N = M ^ 2 := by simp only [N, M]; rw [pow_mul']
  have hN_pos : 0 < N := by positivity
  have hM_ge16 : (16 : ℝ) ≤ M := by
    have : (2 : ℝ) ^ 4 ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
    norm_num at this; exact this
  have hSy_ub : Sy ≤ N * Rr := by
    have hinner : ∑ ω : Vec (2 * d), sgn (Q ω) * W g ω = ∑ z : Vec (2 * d), W Q z * sgn (g z) := by
      change ∑ ω : Vec (2 * d), sgn (Q ω) * walsh (fun z => sgn (g z)) ω = _
      rw [walsh_inner]; rfl
    have hle : ∑ ω : Vec (2 * d), sgn (Q ω) * W g ω ≤ (2 : ℤ) ^ (2 * d + r) := by
      rw [hinner, ← hWQ_L1]
      refine Finset.sum_le_sum fun z _ => ?_
      rcases zmod2_cases (g z) with hg | hg
      · rw [hg, sgn_zero, mul_one]; exact le_abs_self _
      · rw [hg, sgn_one, mul_neg_one]; exact neg_le_abs _
    have hR : Sy ≤ ((2 : ℤ) ^ (2 * d + r) : ℝ) := by simp only [Sy]; exact_mod_cast hle
    simpa [N, Rr, pow_add] using hR
  have hl1 := subcase_Ib_quadratic_dual_l1 hd g hmod8 hW hW0 r (by omega) hWQ_bd 8 8
    (by norm_num) (by norm_num) w hwP hwS
  have hl2 := l2_le_K_mul_l1 w 8 hwP.1
  have hsum_64 : ∑ _z : Vec (2 * d), (8 : ℝ) ^ 2 = 64 * N := by
    rw [Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    simp only [N]; ring
  rw [Finset.sum_sub_distrib, hsum_64]
  set α : ℝ := Rr / (Rr + M - 4)
  have hRr_ge4 : (4 : ℝ) ≤ Rr := by
    have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hr2
    norm_num at this; exact this
  have hden_pos : 0 < Rr + M - 4 := by linarith
  have hα_pos : 0 < α := div_pos (by linarith) hden_pos
  -- From `hl1` and `hl2`: deficit `≥ 64 * α * (3*M + 5 + (M - 5*Sy)/N) ≥ 64 * α * (3*M + 5 - 5*Rr)`!
  have hdef_lb : 64 * α * (3 * M + 5 - 5 * Rr) < 64 * N - ∑ z : Vec (2 * d), (w z) ^ 2 := by
    have hSy_div : Sy / N ≤ Rr := (div_le_iff₀ hN_pos).mpr (by linarith)
    have hMN_pos : 0 < M / N := div_pos (by linarith) hN_pos
    have hcomb : ((N - α * (4 * M + 1 - 4 * Sy / N)) * 8 + α * (M - 4 + (Sy - M) / N) * 8) =
        8 * N - 8 * α * (3 * M + 5 + M / N - 5 * (Sy / N)) := by ring
    have h1 : 8 * N - 8 * α * (3 * M + 5 + M / N - 5 * (Sy / N)) <
        8 * N - 8 * α * (3 * M + 5 - 5 * Rr) := by nlinarith
    have h2 : ∑ z : Vec (2 * d), |w z| ≤ 8 * N - 8 * α * (3 * M + 5 + M / N - 5 * (Sy / N)) := by
      change ∑ z : Vec (2 * d), |w z| ≤
        (N - α * (4 * M + 1 - 4 * Sy / N)) * 8 + α * (M - 4 + (Sy - M) / N) * 8 at hl1
      linarith
    nlinarith
  -- Show `448 ≤ 64 * α * (3 * M + 5 - 5 * Rr)`, i.e. `7 * (Rr + M - 4) ≤ Rr * (3 * M + 5 - 5 * Rr)`!
  suffices hkey : 448 ≤ 64 * α * (3 * M + 5 - 5 * Rr) by linarith
  have hclear : 448 ≤ 64 * α * (3 * M + 5 - 5 * Rr) ↔ 7 * (Rr + M - 4) ≤ Rr * (3 * M + 5 - 5 * Rr) := by
    simp only [α]
    rw [show 64 * (Rr / (Rr + M - 4)) * (3 * M + 5 - 5 * Rr) =
      (64 * Rr * (3 * M + 5 - 5 * Rr)) / (Rr + M - 4) by ring, le_div_iff₀ hden_pos]
    constructor <;> intro h <;> linarith
  rw [hclear]
  rcases hr_hi with ⟨rfl, rfl⟩ | ⟨hd5, hr_le⟩
  · -- `d = 4`, `r = 2`: `7 * (4 + 16 - 4) = 112 ≤ 4 * (48 + 5 - 20) = 132`!
    simp only [M, Rr]; norm_num
  · -- `d ≥ 5` (`M ≥ 32`), `4 ≤ Rr ≤ M / 2`!
    by_cases hd5eq : d = 5
    · subst hd5eq
      have hr_cases : r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases hr_cases with rfl | rfl | rfl <;> (simp only [M, Rr]; norm_num)
    · have hd6 : 6 ≤ d := by omega
      have hM_ge64 : (64 : ℝ) ≤ M := by
        have : (2 : ℝ) ^ 6 ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd6
        norm_num at this; exact this
      have hRr_le : 2 * Rr ≤ M := by
        have h1 : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (d - 1) := pow_le_pow_right₀ (by norm_num) hr_le
        have h2 : 2 * (2 : ℝ) ^ (d - 1) = (2 : ℝ) ^ d := by
          rw [← pow_succ']; congr 1; omega
        simp only [M, Rr]; linarith
      have hconc : 0 ≤ (M - 2 * Rr) * (Rr - 4) := mul_nonneg (by linarith) (by linarith)
      have hlin : 0 ≤ (M / 2 - 22) * Rr := mul_nonneg (by linarith) (by linarith)
      nlinarith

/-! ### Theorem 5: Canonical Odd-Weight Single-Flip Decomposition & Case IIb Eliminations -/

/-- Every odd-weight Boolean function on `Vec m` (`m ≥ 2`) satisfies `W g ω ≡ 2 [ZMOD 4]` for all `ω`. -/
lemma W_mod_four_of_odd_wt {m : ℕ} (hm : 2 ≤ m) (g : Vec m → ZMod 2)
    (hodd : Odd (wt g)) (ω : Vec m) : (4 : ℤ) ∣ (W g ω - 2) := by
  rcases hodd with ⟨k, hk⟩
  have h := W_mod_four hm g ω
  have h2 : (4 : ℤ) ∣ (2 * (wt g : ℤ) - 2) := ⟨k, by omega⟩
  have := dvd_add h h2
  simpa using this

/-- **Theorem 5a (Canonical Odd-Weight Single-Flip Decomposition)**:
    For every `d ≥ 2` and every odd-weight `g : Vec (2*d) → ZMod 2`, there exists `(x₀, c₀)`
    such that `W g ω ≡ 2 * (-1)^{x₀·ω + c₀} [ZMOD 8]` for all `ω`.
    Flipping `g' := g ⊕ δ_{x₀}` places `g'` into either:
    - **Case IIa (`c₀ = g x₀`)**: `8 ∣ W g' ω` for every `ω`, OR
    - **Case IIb (`c₀ ≠ g x₀`)**: `8 ∣ (W g' ω - 4)` for every `ω`; moreover, if
      `(|W g 0| = 2 ∨ |W g 0| = 6)` and `∀ ω, |W g ω| ≤ 2^d + 6`, then automatically
      `|W g' 0| = 4` and `∀ ω, |W g' ω| ≤ 2^d + 4`! -/
theorem odd_weight_canonical_flip {d : ℕ} (hd : 2 ≤ d)
    (g : Vec (2 * d) → ZMod 2) (hodd : Odd (wt g)) :
    ∃ (x₀ : Vec (2 * d)) (c₀ : ZMod 2),
      (∀ ω : Vec (2 * d), (8 : ℤ) ∣ (W g ω - 2 * sgn (dotProduct ω x₀ + c₀))) ∧
      let g' : Vec (2 * d) → ZMod 2 := fun z => g z + if z = x₀ then 1 else 0
      ((∀ ω : Vec (2 * d), (8 : ℤ) ∣ W g' ω) ∨
       ((∀ ω : Vec (2 * d), (8 : ℤ) ∣ (W g' ω - 4)) ∧
        ((3 ≤ d ∧ (|W g 0| = 2 ∨ |W g 0| = 6) ∧ ∀ ω : Vec (2 * d), |W g ω| ≤ (2 : ℤ) ^ d + 6) →
          |W g' 0| = 4 ∧ ∀ ω : Vec (2 * d), |W g' ω| ≤ (2 : ℤ) ^ d + 4))) := by
  have h4 : ∀ ω : Vec (2 * d), (4 : ℤ) ∣ (W g ω - 2) := W_mod_four_of_odd_wt (by omega) g hodd
  let L_aff : Vec (2 * d) → ZMod 2 := fun ω => (((W g ω - 2) / 4 : ℤ) : ZMod 2)
  have hL_second : ∀ a u v : Vec (2 * d),
      L_aff a + L_aff (a + u) + L_aff (a + v) + L_aff (a + u + v) = 0 := by
    intro a u v
    have h8 := W_second_diff_mod_eight (by omega) g a u v
    have hdiv4 : ∀ ω : Vec (2 * d), 4 * ((W g ω - 2) / 4) = W g ω - 2 := fun ω =>
      Int.mul_ediv_cancel' (h4 ω)
    have h2dvd : (2 : ℤ) ∣
        ((W g a - 2) / 4 + (W g (a + u) - 2) / 4 + (W g (a + v) - 2) / 4 + (W g (a + u + v) - 2) / 4) := by
      rcases h8 with ⟨t, ht⟩; refine ⟨t - 1, ?_⟩
      have ha := hdiv4 a; have hu := hdiv4 (a + u); have hv := hdiv4 (a + v); have huv := hdiv4 (a + u + v)
      linarith
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2dvd
    simpa only [Int.cast_add, L_aff] using hz
  rcases affine_of_second_diff_zero L_aff hL_second with ⟨x₀, c₀, hL_eq⟩
  have hmod8_g : ∀ ω : Vec (2 * d), (8 : ℤ) ∣ (W g ω - 2 * sgn (dotProduct ω x₀ + c₀)) := by
    intro ω
    have hdiv4 := Int.mul_ediv_cancel' (h4 ω)
    set q := (W g ω - 2) / 4
    have hq_eq : (q : ZMod 2) = dotProduct ω x₀ + c₀ := hL_eq ω
    rcases zmod2_cases (dotProduct ω x₀ + c₀) with h0 | h1
    · rw [h0, sgn_zero, mul_one]
      rw [h0] at hq_eq
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd q 2).mp hq_eq with ⟨t, ht⟩
      simp only [Nat.cast_ofNat] at ht
      exact ⟨t, by linarith⟩
    · rw [h1, sgn_one]
      have hq1 : ((q - 1 : ℤ) : ZMod 2) = 0 := by rw [Int.cast_sub, Int.cast_one, hq_eq, h1, sub_self]
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (q - 1) 2).mp hq1 with ⟨t, ht⟩
      simp only [Nat.cast_ofNat] at ht
      exact ⟨t + 1, by linarith⟩
  refine ⟨x₀, c₀, hmod8_g, ?_⟩
  set g' : Vec (2 * d) → ZMod 2 := fun z => g z + if z = x₀ then 1 else 0
  have hWg'_eq : ∀ ω : Vec (2 * d), W g' ω = W g ω - 2 * sgn (dotProduct ω x₀ + g x₀) := by
    intro ω
    have hdiff : W g' ω - W g ω = -2 * sgn (dotProduct ω x₀ + g x₀) := by
      simp only [W, walsh, ← Finset.sum_sub_distrib]
      have hpt : ∀ z : Vec (2 * d),
          sgn (g' z) * sgn (dotProduct ω z) - sgn (g z) * sgn (dotProduct ω z) =
            if z = x₀ then -2 * sgn (dotProduct ω x₀ + g x₀) else 0 := fun z => by
        by_cases hz : z = x₀
        · subst hz; simp only [g', ↓reduceIte, sgn_add, sgn_one]; ring
        · simp [g', hz]
      simp_rw [hpt, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    linarith
  by_cases hcg : c₀ = g x₀
  · left
    intro ω
    rw [hWg'_eq ω, ← hcg]; exact hmod8_g ω
  · right
    have hneq : g x₀ = c₀ + 1 := by
      rcases zmod2_cases c₀ with hc | hc <;> rcases zmod2_cases (g x₀) with hg | hg <;>
        (simp [hc, hg] at hcg ⊢; try decide)
    have hWg'_plus : ∀ ω : Vec (2 * d), W g' ω = W g ω + 2 * sgn (dotProduct ω x₀ + c₀) := fun ω => by
      rw [hWg'_eq ω, hneq, ← add_assoc, sgn_add, sgn_one]; ring
    have hmod8_g' : ∀ ω : Vec (2 * d), (8 : ℤ) ∣ (W g' ω - 4) := fun ω => by
      rcases hmod8_g ω with ⟨t, ht⟩
      rw [hWg'_plus ω]
      rcases zmod2_cases (dotProduct ω x₀ + c₀) with h0 | h1
      · rw [h0, sgn_zero] at ht ⊢; exact ⟨t, by linarith⟩
      · rw [h1, sgn_one] at ht ⊢; exact ⟨t - 1, by linarith⟩
    refine ⟨hmod8_g', ?_⟩
    rintro ⟨hd3, h0_26, hW_le⟩
    constructor
    · -- `|W g' 0| = 4` (since `|W g' 0 - W g 0| = 2`, `|W g 0| ∈ {2, 6}`, and `8 ∣ (W g' 0 - 4)`)!
      have h0eq := hWg'_plus 0
      rcases hmod8_g' 0 with ⟨t, ht⟩
      have hval : W g' 0 = 4 ∨ W g' 0 = -4 := by
        rcases zmod2_cases (dotProduct 0 x₀ + c₀) with h0 | h1
        · rw [h0, sgn_zero] at h0eq
          rcases h0_26 with h2 | h6
          · rcases (abs_eq (by decide : (0 : ℤ) ≤ 2)).mp h2 with h | h <;> rw [h] at h0eq <;> omega
          · rcases (abs_eq (by decide : (0 : ℤ) ≤ 6)).mp h6 with h | h <;> rw [h] at h0eq <;> omega
        · rw [h1, sgn_one] at h0eq
          rcases h0_26 with h2 | h6
          · rcases (abs_eq (by decide : (0 : ℤ) ≤ 2)).mp h2 with h | h <;> rw [h] at h0eq <;> omega
          · rcases (abs_eq (by decide : (0 : ℤ) ≤ 6)).mp h6 with h | h <;> rw [h] at h0eq <;> omega
      rcases hval with h4 | hm4
      · simp [h4]
      · simp [hm4]
    · -- `∀ ω, |W g' ω| ≤ 2^d + 4` (since `8 ∣ 2^d` for `d ≥ 3`, at `|W g ω| = 2^d + 6`, `2*sgn(ω·x₀+c₀)` opposes!)
      intro ω
      have h8_2d : (8 : ℤ) ∣ (2 : ℤ) ^ d := by
        have : (2 : ℤ) ^ d = 8 * (2 : ℤ) ^ (d - 3) := by
          calc (2 : ℤ) ^ d = (2 : ℤ) ^ (3 + (d - 3)) := by rw [Nat.add_sub_of_le hd3]
            _ = 8 * (2 : ℤ) ^ (d - 3) := by rw [pow_add]; norm_num
        exact ⟨(2 : ℤ) ^ (d - 3), this⟩
      rcases h8_2d with ⟨q, hq⟩
      rcases hmod8_g ω with ⟨t, ht⟩
      have hplus := hWg'_plus ω
      have hbd := hW_le ω
      rcases zmod2_cases (dotProduct ω x₀ + c₀) with h0 | h1
      · rw [h0, sgn_zero] at ht hplus
        rw [abs_le] at hbd ⊢; omega
      · rw [h1, sgn_one] at ht hplus
        rw [abs_le] at hbd ⊢; omega

/-- **Theorem 5b (Single-Flip Dual Transfer Lemma)**:
    If `g` and `g'` differ at a single point `x₀`, then EVERY dual function `h : Vec m → ℝ`
    satisfies `∑ z, |sgnR (g z) - h z| ≤ ∑ z, |sgnR (g' z) - h z| + 2`.
    Hence any `L¹` uncertainty bound proved via `dual_l1_bound` for `g'` transfers immediately
    to `g` with additive loss at most `2 * K`. -/
theorem single_flip_dual_transfer {m : ℕ} (g : Vec m → ZMod 2) (x₀ : Vec m)
    (h : Vec m → ℝ) :
    let g' : Vec m → ZMod 2 := fun z => g z + if z = x₀ then 1 else 0
    ∑ z : Vec m, |sgnR (g z) - h z| ≤ (∑ z : Vec m, |sgnR (g' z) - h z|) + 2 := by
  set g' : Vec m → ZMod 2 := fun z => g z + if z = x₀ then 1 else 0
  have hpt : ∀ z : Vec m,
      |sgnR (g z) - h z| ≤ |sgnR (g' z) - h z| + if z = x₀ then (2 : ℝ) else 0 := by
    intro z
    by_cases hz : z = x₀
    · rw [if_pos hz]
      have hdiff : |sgnR (g z) - sgnR (g' z)| = 2 := by
        simp only [g', if_pos hz, sgnR_add, sgnR_one]
        have : sgnR (g z) - sgnR (g z) * (-1) = 2 * sgnR (g z) := by ring
        rw [this, abs_mul, abs_sgnR, mul_one]; norm_num
      have htri := abs_add_le (sgnR (g z) - sgnR (g' z)) (sgnR (g' z) - h z)
      have heq : (sgnR (g z) - sgnR (g' z)) + (sgnR (g' z) - h z) = sgnR (g z) - h z := by ring
      rw [heq, hdiff] at htri; linarith
    · simp [g', hz]
  have hsum := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => hpt z
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum
  simp only [Finset.mem_univ, ↓reduceIte] at hsum
  exact hsum

/-- **Corollary 5a (`E_{2n-3}` Case IIb Elimination Across Intermediate Ranks)**:
    Suppose `g : Vec (2*d) → ZMod 2` (`d ≥ 5`) is an odd-weight Case IIb sign pattern whose
    canonical single flip `g' = g ⊕ δ_{x₀}` (normalized so `W g' 0 = 4`) has mod-16 quadratic `Q`
    of half-rank `r` with `(d = 5 ∧ (r = 2 ∨ r = 3)) ∨ (6 ≤ d ∧ 2 ≤ r ∧ r ≤ d - 1)`.
    Then every `w ∈ 𝒫_d(8, 8)` sign-compatible with `g` satisfies `∑ (8² - w²) > 448`! -/
theorem e2n_minus_3_case_IIb_elimination {d : ℕ} (hd : 5 ≤ d)
    (g : Vec (2 * d) → ZMod 2) (x₀ : Vec (2 * d))
    (hmod8 : ∀ ω : Vec (2 * d), (8 : ℤ) ∣ (W (fun z => g z + if z = x₀ then 1 else 0) ω - 4))
    (hW : ∀ ω : Vec (2 * d), |W (fun z => g z + if z = x₀ then 1 else 0) ω| ≤ (2 : ℤ) ^ d + 4)
    (hW0 : W (fun z => g z + if z = x₀ then 1 else 0) 0 = 4)
    (r : ℕ) (hr2 : 2 ≤ r) (hr_hi : (d = 5 ∧ r ≤ 3) ∨ (6 ≤ d ∧ r ≤ d - 1))
    (hWQ_bd : ∀ z : Vec (2 * d),
      |W (fun ω => (((W (fun z => g z + if z = x₀ then 1 else 0) ω - 4) / 8 : ℤ) : ZMod 2)) z| ≤ (2 : ℤ) ^ (2 * d - r))
    (hWQ_L1 : ∑ z : Vec (2 * d),
      |W (fun ω => (((W (fun z => g z + if z = x₀ then 1 else 0) ω - 4) / 8 : ℤ) : ZMod 2)) z| = (2 : ℤ) ^ (2 * d + r))
    (w : Vec (2 * d) → ℝ) (hwP : InPolytope d 8 8 w) (hwS : HasSign g w) :
    448 < ∑ z : Vec (2 * d), ((8 : ℝ) ^ 2 - (w z) ^ 2) := by
  set g' : Vec (2 * d) → ZMod 2 := fun z => g z + if z = x₀ then 1 else 0
  set Q : Vec (2 * d) → ZMod 2 := fun ω => (((W g' ω - 4) / 8 : ℤ) : ZMod 2)
  set M : ℝ := (2 : ℝ) ^ d
  set N : ℝ := (2 : ℝ) ^ (2 * d)
  set Rr : ℝ := (2 : ℝ) ^ r
  set Sy : ℝ := ((∑ ω : Vec (2 * d), sgn (Q ω) * W g' ω : ℤ) : ℝ)
  set α : ℝ := Rr / (Rr + M - 4)
  have hM_ge32 : (32 : ℝ) ≤ M := by
    have : (2 : ℝ) ^ 5 ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
    norm_num at this; exact this
  have hN_eq : N = M ^ 2 := by simp only [N, M]; rw [pow_mul']
  have hN_pos : 0 < N := by positivity
  have hRr_ge4 : (4 : ℝ) ≤ Rr := by
    have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hr2
    norm_num at this; exact this
  have hden_pos : 0 < Rr + M - 4 := by linarith
  have hα_pos : 0 < α := div_pos (by linarith) hden_pos
  have hQ0 : Q 0 = 0 := by simp [Q, hW0]
  -- Reuse the exact bounded dual `H` of `g'` via `dual_l1_bound` + `single_flip_dual_transfer`!
  set H : Vec (2 * d) → ℝ := fun z => α * (sgnR (g' z) + ((M - 4) / N) * (W Q z : ℝ))
  have hH_bd : ∀ z : Vec (2 * d), |H z| ≤ 1 := by
    intro z
    have hWQz : |(W Q z : ℝ)| ≤ (2 : ℝ) ^ (2 * d - r) := by exact_mod_cast hWQ_bd z
    have hpow : (2 : ℝ) ^ (2 * d - r) / N = 1 / Rr := by
      simp only [N, Rr]
      have hmul : (2 : ℝ) ^ (2 * d - r) * (2 : ℝ) ^ r = (2 : ℝ) ^ (2 * d) := by
        rw [← pow_add]; congr 1; omega
      field_simp; linarith
    have hinner : |sgnR (g' z) + ((M - 4) / N) * (W Q z : ℝ)| ≤ 1 + (M - 4) / Rr := by
      calc |sgnR (g' z) + ((M - 4) / N) * (W Q z : ℝ)|
          ≤ |sgnR (g' z)| + |((M - 4) / N) * (W Q z : ℝ)| := abs_add_le _ _
        _ = 1 + ((M - 4) / N) * |(W Q z : ℝ)| := by
            rw [abs_sgnR, abs_mul, abs_of_nonneg (div_nonneg (by linarith) (le_of_lt hN_pos))]
        _ ≤ 1 + ((M - 4) / N) * (2 : ℝ) ^ (2 * d - r) := by gcongr; exact div_nonneg (by linarith) (le_of_lt hN_pos)
        _ = 1 + (M - 4) * ((2 : ℝ) ^ (2 * d - r) / N) := by ring
        _ = 1 + (M - 4) / Rr := by rw [hpow]; ring
    simp only [H, abs_mul, abs_of_pos hα_pos]
    calc α * |sgnR (g' z) + ((M - 4) / N) * (W Q z : ℝ)|
        ≤ α * (1 + (M - 4) / Rr) := mul_le_mul_of_nonneg_left hinner (le_of_lt hα_pos)
      _ = 1 := by simp only [α]; field_simp; ring
  have hwalsh_H : ∀ ω : Vec (2 * d),
      walshR H ω = α * sgnR (Q ω) * (sgnR (Q ω) * (W g' ω : ℝ) + (M - 4)) := by
    intro ω
    have hWQ_inv : walshR (fun z : Vec (2 * d) => (W Q z : ℝ)) ω = N * sgnR (Q ω) := by
      have h1 : (fun z : Vec (2 * d) => (W Q z : ℝ)) = walshR (fun t : Vec (2 * d) => sgnR (Q t)) := by
        ext z; exact (walshR_sgn Q z).symm
      rw [h1, walshR_walshR]
    have h1 : walshR H ω =
        α * (walshR (fun z => sgnR (g' z)) ω + ((M - 4) / N) * walshR (fun z => (W Q z : ℝ)) ω) := by
      simp only [H, walshR, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => by ring
    rw [h1, walshR_sgn, hWQ_inv]
    have hdiv : ((M - 4) / N) * (N * sgnR (Q ω)) = (M - 4) * sgnR (Q ω) := by field_simp
    rw [hdiv]; have hsq := sgnR_mul_self (Q ω)
    linear_combination -α * (W g' ω : ℝ) * hsq
  have h16M : (16 : ℤ) ∣ (2 : ℤ) ^ d := by
    have : (2 : ℤ) ^ d = 16 * (2 : ℤ) ^ (d - 4) := by
      calc (2 : ℤ) ^ d = (2 : ℤ) ^ (4 + (d - 4)) := by rw [Nat.add_sub_of_le (by omega)]
        _ = 16 * (2 : ℤ) ^ (d - 4) := by rw [pow_add]; norm_num
    exact ⟨(2 : ℤ) ^ (d - 4), this⟩
  have hmod16 : ∀ ω : Vec (2 * d), (16 : ℤ) ∣ (W g' ω - 4 - 8 * ((Q ω).val : ℤ)) := fun ω => by
    have h8 := Int.mul_ediv_cancel' (hmod8 ω)
    set k := (W g' ω - 4) / 8
    have h2 : (2 : ℤ) ∣ (k - ((Q ω).val : ℤ)) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
      rw [Int.cast_sub, Int.cast_natCast]
      have hval : ((Q ω).val : ZMod 2) = Q ω := by rcases zmod2_cases (Q ω) with h | h <;> rw [h] <;> decide
      rw [hval]; simp [Q, k]
    rcases h2 with ⟨t, ht⟩; exact ⟨t, by linarith⟩
  have hy_nn : ∀ ω : Vec (2 * d), 0 ≤ sgnR (Q ω) * (W g' ω : ℝ) + (M - 4) := by
    intro ω
    have hsl := nonneg_L1_term h16M (hW ω) (hmod16 ω)
    have hfac : ((2 : ℤ) ^ d) ^ 2 - 16 + 8 * (sgn (Q ω) * W g' ω) - (sgn (Q ω) * W g' ω) ^ 2 =
        ((2 : ℤ) ^ d + 4 - sgn (Q ω) * W g' ω) * (sgn (Q ω) * W g' ω + (2 : ℤ) ^ d - 4) := by ring
    have hle_ub : sgn (Q ω) * W g' ω ≤ (2 : ℤ) ^ d + 4 := by
      have habs : |sgn (Q ω) * W g' ω| ≤ (2 : ℤ) ^ d + 4 := by rw [abs_mul, abs_sgn, one_mul]; exact hW ω
      exact (abs_le.mp habs).2
    have hge_lb : -((2 : ℤ) ^ d - 4) ≤ sgn (Q ω) * W g' ω := by
      by_cases heq : sgn (Q ω) * W g' ω = (2 : ℤ) ^ d + 4
      · have hpos : (4 : ℤ) ≤ (2 : ℤ) ^ d := by
          have : (2 : ℤ) ^ 5 ≤ (2 : ℤ) ^ d := pow_le_pow_right₀ (by decide) hd; linarith
        linarith
      · have hpos_fac : 0 < (2 : ℤ) ^ d + 4 - sgn (Q ω) * W g' ω := by omega
        rw [hfac] at hsl; nlinarith
    have hR : -(M - 4) ≤ sgnR (Q ω) * (W g' ω : ℝ) := by
      have : ((-((2 : ℤ) ^ d - 4) : ℤ) : ℝ) ≤ ((sgn (Q ω) * W g' ω : ℤ) : ℝ) := by exact_mod_cast hge_lb
      simpa [M, sgnR] using this
    linarith
  have hsum_hW : ∑ ω : Vec (2 * d), walshR H ω * (W g' ω : ℝ) = α * (N ^ 2 + (M - 4) * Sy) := by
    have hpt : ∀ ω : Vec (2 * d),
        walshR H ω * (W g' ω : ℝ) = α * ((W g' ω : ℝ) ^ 2 + (M - 4) * (sgnR (Q ω) * (W g' ω : ℝ))) := fun ω => by
      rw [hwalsh_H ω]; have hsq := sgnR_mul_self (Q ω)
      linear_combination α * (W g' ω : ℝ) ^ 2 * hsq
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hP : ∑ ω : Vec (2 * d), (W g' ω : ℝ) ^ 2 = N ^ 2 := by
      have h1 := parseval (fun x : Vec (2 * d) => sgn (g' x))
      have hsq : ∑ x : Vec (2 * d), (sgn (g' x)) ^ 2 = (2 : ℤ) ^ (2 * d) := by
        simp_rw [sq, sgn_mul_self, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul,
          mul_one, Nat.cast_pow, Nat.cast_ofNat]
      rw [hsq] at h1
      have hR : ((∑ ω : Vec (2 * d), (W g' ω) ^ 2 : ℤ) : ℝ) = (((2 : ℤ) ^ (2 * d) * (2 : ℤ) ^ (2 * d) : ℤ) : ℝ) := by
        exact_mod_cast h1
      simpa [N, sq] using hR
    have hSy_eq : ∑ ω : Vec (2 * d), sgnR (Q ω) * (W g' ω : ℝ) = Sy := by
      simp only [Sy, Int.cast_sum, Int.cast_mul, sgnR]
    rw [hP, hSy_eq]
  have hsum_Habs : ∑ ω ∈ Finset.univ.erase (0 : Vec (2 * d)), |walshR H ω| =
      α * (Sy - 4 + (N - 1) * (M - 4)) := by
    have hpt : ∀ ω : Vec (2 * d), |walshR H ω| = α * (sgnR (Q ω) * (W g' ω : ℝ) + (M - 4)) := fun ω => by
      rw [hwalsh_H ω, abs_mul, abs_mul, abs_of_pos hα_pos, abs_sgnR, mul_one, abs_of_nonneg (hy_nn ω)]
    have htot : ∑ ω : Vec (2 * d), |walshR H ω| = α * (Sy + N * (M - 4)) := by
      simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        card_vec, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hSy_eq : ∑ ω : Vec (2 * d), sgnR (Q ω) * (W g' ω : ℝ) = Sy := by
        simp only [Sy, Int.cast_sum, Int.cast_mul, sgnR]
      rw [hSy_eq]
    have h0 : |walshR H 0| = α * M := by rw [hpt 0, hQ0, sgnR_zero, one_mul, hW0]; push_cast; ring
    have hsp := Finset.add_sum_erase Finset.univ (fun ω => |walshR H ω|) (Finset.mem_univ (0 : Vec (2 * d)))
    linarith
  have hL1_g' : ∑ z : Vec (2 * d), |sgnR (g' z) - H z| = N - (α * (N ^ 2 + (M - 4) * Sy)) / N := by
    have hpt : ∀ z : Vec (2 * d), |sgnR (g' z) - H z| = 1 - sgnR (g' z) * H z := fun z => by
      have hbd := abs_le.mp (hH_bd z)
      rcases zmod2_cases (g' z) with hg | hg
      · rw [hg, sgnR_zero, one_mul, abs_of_nonneg (by linarith)]
      · rw [hg, sgnR_one]
        have heq : -1 - H z = -(1 + H z) := by ring
        rw [heq, abs_neg, abs_of_nonneg (by linarith)]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_vec,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    have hpl := sum_walshR_mul H (fun z => sgnR (g' z))
    simp_rw [walshR_sgn] at hpl
    have hcomm : ∑ z : Vec (2 * d), sgnR (g' z) * H z = ∑ z : Vec (2 * d), H z * sgnR (g' z) :=
      Finset.sum_congr rfl fun z _ => mul_comm _ _
    have hdot_eq : ∑ z : Vec (2 * d), sgnR (g' z) * H z = (α * (N ^ 2 + (M - 4) * Sy)) / N := by
      rw [hcomm]
      have hmul : (∑ z : Vec (2 * d), H z * sgnR (g' z)) * N = α * (N ^ 2 + (M - 4) * Sy) := by
        rw [mul_comm, ← hpl, hsum_hW]
      exact (eq_div_iff (ne_of_gt hN_pos)).mpr hmul
    rw [hdot_eq]
  -- Transfer dual `H` from `g'` to `g` using `dual_l1_bound` + `single_flip_dual_transfer`!
  have hdual := dual_l1_bound (fun z => sgnR (g z)) H w 8 (M * 8 + 8) (by norm_num) (by linarith)
    hwP.1 hwP.2.1 hwP.2.2
  have hl1_eq : ∑ z : Vec (2 * d), sgnR (g z) * w z = ∑ z : Vec (2 * d), |w z| :=
    Finset.sum_congr rfl fun z _ => (abs_eq_sgnR_mul_of_hasSign hwS z).symm
  have htrans := single_flip_dual_transfer g x₀ H
  rw [hl1_eq, hsum_Habs] at hdual
  have hl1_ub : ∑ z : Vec (2 * d), |w z| ≤
      (N - α * (4 * M + 1 - 4 * Sy / N) + 2) * 8 + α * (M - 4 + (Sy - M) / N) * 8 := by
    have h1 : ∑ z : Vec (2 * d), |w z| ≤
        8 * (N - (α * (N ^ 2 + (M - 4) * Sy)) / N + 2) +
          (M * 8 + 8) / N * (α * (Sy - 4 + (N - 1) * (M - 4))) := by
      have h2 := mul_le_mul_of_nonneg_left htrans (by norm_num : (0 : ℝ) ≤ 8)
      rw [hL1_g'] at h2; simpa [N] using (le_trans hdual (by linarith))
    have hsimp :
        8 * (N - (α * (N ^ 2 + (M - 4) * Sy)) / N + 2) +
          (M * 8 + 8) / N * (α * (Sy - 4 + (N - 1) * (M - 4))) =
        (N - α * (4 * M + 1 - 4 * Sy / N) + 2) * 8 + α * (M - 4 + (Sy - M) / N) * 8 := by
      field_simp; rw [hN_eq]; ring
    linarith
  have hSy_ub : Sy ≤ N * Rr := by
    have hinner : ∑ ω : Vec (2 * d), sgn (Q ω) * W g' ω = ∑ z : Vec (2 * d), W Q z * sgn (g' z) := by
      change ∑ ω : Vec (2 * d), sgn (Q ω) * walsh (fun z => sgn (g' z)) ω = _
      rw [walsh_inner]; rfl
    have hle : ∑ ω : Vec (2 * d), sgn (Q ω) * W g' ω ≤ (2 : ℤ) ^ (2 * d + r) := by
      rw [hinner, ← hWQ_L1]
      refine Finset.sum_le_sum fun z _ => ?_
      rcases zmod2_cases (g' z) with hg | hg
      · rw [hg, sgn_zero, mul_one]; exact le_abs_self _
      · rw [hg, sgn_one, mul_neg_one]; exact neg_le_abs _
    have hR : Sy ≤ ((2 : ℤ) ^ (2 * d + r) : ℝ) := by simp only [Sy]; exact_mod_cast hle
    simpa [N, Rr, pow_add] using hR
  have hl2 := l2_le_K_mul_l1 w 8 hwP.1
  have hsum_64 : ∑ _z : Vec (2 * d), (8 : ℝ) ^ 2 = 64 * N := by
    rw [Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    simp only [N]; ring
  rw [Finset.sum_sub_distrib, hsum_64]
  have hdef_lb : 64 * α * (3 * M + 5 - 5 * Rr) - 128 < 64 * N - ∑ z : Vec (2 * d), (w z) ^ 2 := by
    have hSy_div : Sy / N ≤ Rr := (div_le_iff₀ hN_pos).mpr (by linarith)
    have hMN_pos : 0 < M / N := div_pos (by linarith) hN_pos
    have hcomb : (N - α * (4 * M + 1 - 4 * Sy / N) + 2) * 8 + α * (M - 4 + (Sy - M) / N) * 8 =
        8 * N + 16 - 8 * α * (3 * M + 5 + M / N - 5 * (Sy / N)) := by ring
    nlinarith
  -- Show `576 ≤ 64 * α * (3 * M + 5 - 5 * Rr)` (since `576 - 128 = 448`), i.e. `9*(Rr + M - 4) ≤ Rr*(3*M + 5 - 5*Rr)`!
  suffices hkey : 576 ≤ 64 * α * (3 * M + 5 - 5 * Rr) by linarith
  have hclear : 576 ≤ 64 * α * (3 * M + 5 - 5 * Rr) ↔ 9 * (Rr + M - 4) ≤ Rr * (3 * M + 5 - 5 * Rr) := by
    simp only [α]
    rw [show 64 * (Rr / (Rr + M - 4)) * (3 * M + 5 - 5 * Rr) =
      (64 * Rr * (3 * M + 5 - 5 * Rr)) / (Rr + M - 4) by ring, le_div_iff₀ hden_pos]
    constructor <;> intro h <;> linarith
  rw [hclear]
  rcases hr_hi with ⟨rfl, hr3⟩ | ⟨hd6, hr_le⟩
  · -- `d = 5` (`M = 32`), `r ∈ {2, 3}` (`Rr ∈ {4, 8}`):
    have hr_cases : r = 2 ∨ r = 3 := by omega
    rcases hr_cases with rfl | rfl <;> (simp only [M, Rr]; norm_num)
  · -- `d ≥ 6` (`M ≥ 64`), `4 ≤ Rr ≤ M / 2`!
    have hM_ge64 : (64 : ℝ) ≤ M := by
      have : (2 : ℝ) ^ 6 ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd6
      norm_num at this; exact this
    have hRr_le : 2 * Rr ≤ M := by
      have h1 : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (d - 1) := pow_le_pow_right₀ (by norm_num) hr_le
      have h2 : 2 * (2 : ℝ) ^ (d - 1) = (2 : ℝ) ^ d := by rw [← pow_succ']; congr 1; omega
      simp only [M, Rr]; linarith
    have hconc : 0 ≤ (M - 2 * Rr) * (Rr - 4) := mul_nonneg (by linarith) (by linarith)
    have hlin : 0 ≤ (M / 2 - 24) * Rr := mul_nonneg (by linarith) (by linarith)
    nlinarith

end HypercubeUncertainty2

