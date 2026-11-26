import HypercubeUncertainty2.Balanced2nMain

/-!
# Universal Even-Weight Walsh Spectrum Dichotomy (All `2n ≥ 8`)

Machine-verified proof of Theorem 3 of Paper 7 (strictly generalizing Paper 3's
`balanced_nonlinearity_bound` from weight `2^{2n-1}` to all even-weight functions
with any Walsh coefficient `|W g ω₀| ≤ 4`):
- **Theorem 3 (`even_weight_walsh_dichotomy`)**: For every `n ≥ 4` and every even-weight
  Boolean function `g : Vec (2 * n) → ZMod 2` (`Even (wt g)`) with `‖W g‖_∞ ≤ 2^n + 4`:
  if there exists ANY `ω₀ : Vec (2 * n)` with `|W g ω₀| ≤ 4`, then
    `∀ ω : Vec (2 * n), (8 : ℤ) ∣ (W g ω - 4)`
  (i.e. `W g ω ≡ 4 [ZMOD 8]` everywhere).
  In particular:
  1. `W g ω ≠ 0` for all `ω` (immediately recovering `balanced_nonlinearity_bound`), and
  2. Subcase Ia of `E_{2n-3}` (mixed mod-8 parity with `|W g 0| = 4`, `‖W g‖_∞ = 2^d + 4`)
     is **completely empty** for all `d ≥ 4` (`n ≥ 7`).
- **Theorem (`subcase_Ib_quadratic_rank_ge_two`)**: Every `g : Vec (2*d) → ZMod 2` (`d ≥ 4`) with
  `∀ ω, 8 ∣ (W g ω - 4)`, `∀ ω, |W g ω| ≤ 2^d + 4`, and `W g 0 = 4` has globally quadratic
  `Q ω := ((W g ω - 4) / 8 : ZMod 2)` of symplectic rank `2*r` satisfying `2 ≤ r ≤ d`
  (`r = 0` and `r = 1` are impossible for all `d ≥ 4`).
-/

open Finset BigOperators

namespace HypercubeUncertainty2

set_option maxHeartbeats 800000 in
/-- Core impossibility engine for Subcase Ia: no normalized `g : Vec (2*n-1) → ZMod 2 → ZMod 2`
    (`n ≥ 4`) with `|W g (a, c)| ≤ 2^n + 4`, `W g (a, c) ≡ 4c + 8 Q(a) [16]` (`Q 0 = 0` quadratic),
    and `∃ a₀, |B a₀| = 4` can exist.
    The proof follows Paper 3's exact Master Inequality, replacing `h₀ ≥ 1` (`A 0 = 0`) by
    `L₁ ≥ N² = 4 M²` (from `|B a₀| = 4`), which yields the exact coefficient `(M + 2) * L₁`. -/
private theorem subcase_Ia_normalized_impossible {n : ℕ} (hn : 4 ≤ n)
    (g : Vec (2 * n - 1) → ZMod 2 → ZMod 2)
    (Q : Vec (2 * n - 1) → ZMod 2) (hQ_quad : IsQuadratic Q) (hQ0 : Q 0 = 0)
    (hg_spec : ∀ (a : Vec (2 * n - 1)) (c : ZMod 2),
      let Wg := ∑ x : Vec (2 * n - 1), (sgn (g x 0) + sgn c * sgn (g x 1)) * sgn (dotProduct a x)
      |Wg| ≤ (2 : ℤ) ^ n + 4 ∧ (16 : ℤ) ∣ (Wg - 4 * (c.val : ℤ) - 8 * ((Q a).val : ℤ)))
    (ha₀ : ∃ a₀ : Vec (2 * n - 1),
      |∑ x : Vec (2 * n - 1), (sgn (g x 0) + sgn (1 : ZMod 2) * sgn (g x 1)) * sgn (dotProduct a₀ x)| = 4) :
    False := by
  let m1 := 2 * n - 1
  let N : ℤ := (2 : ℤ) ^ n
  have hN_ge16 : 16 ≤ N := by
    have : (2 : ℤ) ^ 4 ≤ (2 : ℤ) ^ n := pow_le_pow_right₀ (by decide) hn
    linarith
  have h16N : (16 : ℤ) ∣ N := by
    have : (2 : ℤ) ^ n = 16 * (2 : ℤ) ^ (n - 4) := by
      calc (2 : ℤ) ^ n = (2 : ℤ) ^ (4 + (n - 4)) := by rw [Nat.add_sub_of_le hn]
        _ = 16 * (2 : ℤ) ^ (n - 4) := by rw [pow_add]; norm_num
    exact ⟨(2 : ℤ) ^ (n - 4), this⟩
  let u : Vec m1 → ℤ := fun x => (sgn (g x 0) + sgn (g x 1)) / 2
  let v : Vec m1 → ℤ := fun x => (sgn (g x 0) - sgn (g x 1)) / 2
  have hu_vals : ∀ x : Vec m1, u x = -1 ∨ u x = 0 ∨ u x = 1 := fun x => by
    simp only [u]; rcases zmod2_cases (g x 0) with h0 | h0 <;> rcases zmod2_cases (g x 1) with h1 | h1 <;> simp [h0, h1, sgn]
  have hv_vals : ∀ x : Vec m1, v x = -1 ∨ v x = 0 ∨ v x = 1 := fun x => by
    simp only [v]; rcases zmod2_cases (g x 0) with h0 | h0 <;> rcases zmod2_cases (g x 1) with h1 | h1 <;> simp [h0, h1, sgn]
  have huv_sq : ∀ x : Vec m1, (u x) ^ 2 + (v x) ^ 2 = 1 := fun x => by
    simp only [u, v]; rcases zmod2_cases (g x 0) with h0 | h0 <;> rcases zmod2_cases (g x 1) with h1 | h1 <;> rw [h0, h1] <;> decide
  let A : Vec m1 → ℤ := fun a => 2 * walsh u a
  let B : Vec m1 → ℤ := fun a => 2 * walsh v a
  have hA_eq : ∀ a : Vec m1,
      A a = ∑ x : Vec m1, (sgn (g x 0) + sgn (0 : ZMod 2) * sgn (g x 1)) * sgn (dotProduct a x) := by
    intro a; simp only [A, walsh, Finset.mul_sum, sgn_zero, one_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [u]; rcases zmod2_cases (g x 0) with h0 | h0 <;> rcases zmod2_cases (g x 1) with h1 | h1 <;> simp [h0, h1, sgn]
  have hB_eq : ∀ a : Vec m1,
      B a = ∑ x : Vec m1, (sgn (g x 0) + sgn (1 : ZMod 2) * sgn (g x 1)) * sgn (dotProduct a x) := by
    intro a; simp only [B, walsh, Finset.mul_sum, sgn_one]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [v]; rcases zmod2_cases (g x 0) with h0 | h0 <;> rcases zmod2_cases (g x 1) with h1 | h1 <;> simp [h0, h1, sgn]
  have hA_spec : ∀ a : Vec m1, |A a| ≤ N + 4 ∧ (16 : ℤ) ∣ (A a - 8 * ((Q a).val : ℤ)) := fun a => by
    have hs := hg_spec a 0; rw [← hA_eq a] at hs; simpa [N] using hs
  have hB_spec : ∀ a : Vec m1, |B a| ≤ N + 4 ∧ (16 : ℤ) ∣ (B a - 4 - 8 * ((Q a).val : ℤ)) := fun a => by
    have hs := hg_spec a 1; rw [← hB_eq a] at hs; simp only [ZMod.val_one, Nat.cast_one, mul_one] at hs; exact hs
  have hA_bd0 : ∀ a : Vec m1, Q a = 0 → |A a| ≤ N := fun a hq =>
    (bound_A_mod16 h16N (hA_spec a).1 (hA_spec a).2).1 hq
  have hA_bd1 : ∀ a : Vec m1, Q a = 1 → |A a| ≤ N - 8 := fun a hq =>
    (bound_A_mod16 h16N (hA_spec a).1 (hA_spec a).2).2 hq
  let h0 : ℤ := ((Finset.univ.filter (fun a : Vec m1 => A a = 0)).card : ℤ)
  have hh0_nn : 0 ≤ h0 := Nat.cast_nonneg _
  let L0 : ℤ :=
    (∑ a ∈ Finset.univ.filter (fun a : Vec m1 => Q a = 0 ∧ A a ≠ 0), (N ^ 2 - (A a) ^ 2)) +
    (∑ a ∈ Finset.univ.filter (fun a : Vec m1 => Q a = 1), ((N - 8) ^ 2 - (A a) ^ 2))
  have hL0_nonneg : 0 ≤ L0 := by
    refine add_nonneg (Finset.sum_nonneg fun a ha => ?_) (Finset.sum_nonneg fun a ha => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have h1 := hA_bd0 a ha.1; rw [← sq_abs (A a)]; nlinarith only [h1, hN_ge16, abs_nonneg (A a)]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have h1 := hA_bd1 a ha; rw [← sq_abs (A a)]; nlinarith only [h1, hN_ge16, abs_nonneg (A a)]
  let L1 : ℤ := ∑ a : Vec m1, (N ^ 2 - 16 + 8 * (sgn (Q a) * B a) - (sgn (Q a) * B a) ^ 2)
  have hL1_term_nn : ∀ a : Vec m1, 0 ≤ N ^ 2 - 16 + 8 * (sgn (Q a) * B a) - (sgn (Q a) * B a) ^ 2 := fun a =>
    nonneg_L1_term h16N (hB_spec a).1 (hB_spec a).2
  -- Key new lower bound: `N ^ 2 ≤ L1` (from `|B a₀| = 4`, which forces `sgn (Q a₀) * B a₀ = 4`!)
  have hL1_ge : N ^ 2 ≤ L1 := by
    rcases ha₀ with ⟨a₀, ha₀_eq⟩
    rw [← hB_eq a₀] at ha₀_eq
    have hya0 : sgn (Q a₀) * B a₀ = 4 := by
      rcases (hB_spec a₀).2 with ⟨t, ht⟩
      have hpos : B a₀ = 4 ∨ B a₀ = -4 := (abs_eq (by decide)).mp ha₀_eq
      rcases hpos with h4 | hm4 <;> rcases zmod2_cases (Q a₀) with hq | hq
      · rw [hq, sgn_zero, h4]; norm_num
      · rw [hq, ZMod.val_one, h4] at ht; omega
      · rw [hq, ZMod.val_zero, hm4] at ht; omega
      · rw [hq, sgn_one, hm4]; norm_num
    have hsingle : N ^ 2 - 16 + 8 * (sgn (Q a₀) * B a₀) - (sgn (Q a₀) * B a₀) ^ 2 = N ^ 2 := by
      rw [hya0]; ring
    have hle := Finset.single_le_sum (fun a _ => hL1_term_nn a) (Finset.mem_univ a₀)
    linarith
  have hE0_parseval : ∑ a : Vec m1, (A a) ^ 2 = 2 * N ^ 2 * ((Finset.univ.filter (fun x : Vec m1 => u x ≠ 0)).card : ℤ) := by
    have h1 : ∑ a : Vec m1, (A a) ^ 2 = 4 * ∑ a : Vec m1, (walsh u a) ^ 2 := by
      simp only [A, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [h1, parseval, sum_sq_ternary u hu_vals]
    have h2 : (4 : ℤ) * (2 : ℤ) ^ m1 = 2 * N ^ 2 := by
      simp only [N, m1]
      rw [← pow_mul, show 2 * (2 : ℤ) ^ (n * 2) = (2 : ℤ) ^ (2 * n + 1) by
        rw [pow_succ, mul_comm n 2, mul_comm]]
      have h4 : (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
      rw [h4, ← pow_add]; congr 1; omega
    rw [← mul_assoc, h2]
  have hE0_eq : ∑ a : Vec m1, (A a) ^ 2 =
      (2 : ℤ) ^ m1 * N ^ 2 - N ^ 2 * h0 - (16 * N - 64) * (wt Q : ℤ) - L0 := by
    have hQ1_ne0 : ∀ a : Vec m1, Q a = 1 → A a ≠ 0 := by
      intro a hq h0a; have h16 := (hA_spec a).2; rw [h0a, hq, ZMod.val_one] at h16; norm_num at h16
    have hfilt0 : Finset.univ.filter (fun a : Vec m1 => A a = 0) =
        Finset.univ.filter (fun a : Vec m1 => Q a = 0 ∧ A a = 0) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ha; refine ⟨?_, ha⟩
        rcases zmod2_cases (Q a) with hqa | hqa
        · exact hqa
        · exact absurd ha (hQ1_ne0 a hqa)
      · exact fun h => h.2
    have hdiff : ∑ a : Vec m1, (N ^ 2 - (A a) ^ 2) =
        N ^ 2 * h0 + (16 * N - 64) * (wt Q : ℤ) + L0 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Vec m1 => Q a = 0)]
      have hQ1_set : Finset.univ.filter (fun a : Vec m1 => ¬ Q a = 0) =
          Finset.univ.filter (fun a : Vec m1 => Q a = 1) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases zmod2_cases (Q a) with hqa | hqa <;> rw [hqa] <;> decide
      rw [hQ1_set]
      have hpart0 : ∑ a ∈ Finset.univ.filter (fun a : Vec m1 => Q a = 0), (N ^ 2 - (A a) ^ 2) =
          (∑ a ∈ Finset.univ.filter (fun a : Vec m1 => Q a = 0 ∧ A a = 0), (N ^ 2 - (A a) ^ 2)) +
          (∑ a ∈ Finset.univ.filter (fun a : Vec m1 => Q a = 0 ∧ A a ≠ 0), (N ^ 2 - (A a) ^ 2)) := by
        rw [← Finset.sum_filter_add_sum_filter_not
          (Finset.univ.filter (fun a : Vec m1 => Q a = 0)) (fun a => A a = 0)]
        simp only [Finset.filter_filter]
      rw [hpart0]
      have hzero_term : ∑ a ∈ Finset.univ.filter (fun a : Vec m1 => Q a = 0 ∧ A a = 0), (N ^ 2 - (A a) ^ 2) =
          N ^ 2 * h0 := by
        have hcongr : ∑ a ∈ Finset.univ.filter (fun a : Vec m1 => Q a = 0 ∧ A a = 0), (N ^ 2 - (A a) ^ 2) =
            ∑ _a ∈ Finset.univ.filter (fun a : Vec m1 => Q a = 0 ∧ A a = 0), N ^ 2 :=
          Finset.sum_congr rfl fun a ha => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha; rw [ha.2]; ring
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, ← hfilt0]; simp [h0, mul_comm]
      have hone_term : ∑ a ∈ Finset.univ.filter (fun a : Vec m1 => Q a = 1), (N ^ 2 - (A a) ^ 2) =
          (16 * N - 64) * (wt Q : ℤ) +
          ∑ a ∈ Finset.univ.filter (fun a : Vec m1 => Q a = 1), ((N - 8) ^ 2 - (A a) ^ 2) := by
        have hrew : ∀ a : Vec m1, N ^ 2 - (A a) ^ 2 = (16 * N - 64) + ((N - 8) ^ 2 - (A a) ^ 2) := fun a => by ring
        simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, wt]; ring
      rw [hzero_term, hone_term]; simp only [L0]; ring
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat] at hdiff
    linarith
  have hE0_add_E1 : (∑ a : Vec m1, (A a) ^ 2) + (∑ a : Vec m1, (B a) ^ 2) = N ^ 4 := by
    have h1 : (∑ a : Vec m1, (A a) ^ 2) + (∑ a : Vec m1, (B a) ^ 2) =
        4 * ((∑ a : Vec m1, (walsh u a) ^ 2) + (∑ a : Vec m1, (walsh v a) ^ 2)) := by
      have hu4 : ∑ a : Vec m1, (A a) ^ 2 = 4 * ∑ a : Vec m1, (walsh u a) ^ 2 := by
        simp only [A, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      have hv4 : ∑ a : Vec m1, (B a) ^ 2 = 4 * ∑ a : Vec m1, (walsh v a) ^ 2 := by
        simp only [B, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      rw [hu4, hv4]; ring
    rw [h1, parseval, parseval, ← mul_add, ← Finset.sum_add_distrib]
    simp_rw [huv_sq, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
    have h4 : (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
    simp only [N, m1]; rw [h4, ← pow_add, ← pow_add, ← pow_mul]; congr 1; omega
  let S : ℤ := ∑ a : Vec m1, B a * sgn (Q a)
  have hS_dual : S = 2 * ∑ x : Vec m1, v x * W Q x := by
    simp only [S, B, W]
    have h1 : (∑ a : Vec m1, 2 * walsh v a * sgn (Q a)) = 2 * ∑ a : Vec m1, sgn (Q a) * walsh v a := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [h1, walsh_inner]; congr 1; refine Finset.sum_congr rfl fun x _ => mul_comm _ _
  have h8S_eq : 8 * S = 8 * N ^ 2 + 8 * (2 * N - 8) * (wt Q : ℤ) + N ^ 2 * h0 + L0 + L1 := by
    have hL1_exp : L1 = (2 : ℤ) ^ m1 * (N ^ 2 - 16) + 8 * S - ∑ a : Vec m1, (B a) ^ 2 := by
      simp only [L1]
      have hterm : ∀ a : Vec m1,
          N ^ 2 - 16 + 8 * (sgn (Q a) * B a) - (sgn (Q a) * B a) ^ 2 =
          (N ^ 2 - 16) + 8 * (B a * sgn (Q a)) - (B a) ^ 2 := fun a => by
        have hsq : (sgn (Q a) * B a) ^ 2 = (B a) ^ 2 := by rw [mul_pow, sgn_sq, one_mul]
        rw [hsq]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, card_vec, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_pow, Nat.cast_ofNat]
      rfl
    have h2m1 : 2 * (2 : ℤ) ^ m1 = N ^ 2 := by
      simp only [N, m1]; rw [← pow_succ', ← pow_mul]; congr 1; omega
    have hN4 : N ^ 4 = 2 * (2 : ℤ) ^ m1 * N ^ 2 := by nlinarith
    have h16m1 : 16 * (2 : ℤ) ^ m1 = 8 * N ^ 2 := by linarith
    linarith
  -- Classify `Q` and eliminate all `r < n - 1`:
  rcases quadratic_classify_odd (by omega : 2 ≤ n) Q hQ_quad hQ0 with
    ⟨r, hr_le, hQ_L1, hQ_wt_dich, hQ_split⟩
  have hS_ub : S ≤ (2 : ℤ) ^ (2 * n + r) := by
    rw [hS_dual]
    have hle : ∑ x : Vec m1, v x * W Q x ≤ ∑ x : Vec m1, |W Q x| := by
      refine Finset.sum_le_sum fun x _ => ?_
      rcases hv_vals x with h | h | h
      · rw [h]; linarith [neg_le_abs (W Q x)]
      · rw [h, zero_mul]; exact abs_nonneg _
      · rw [h, one_mul]; exact le_abs_self _
    have h2pow : 2 * (2 : ℤ) ^ (m1 + r) = (2 : ℤ) ^ (2 * n + r) := by
      rw [← pow_succ']; congr 1; omega
    linarith [hQ_L1]
  have hr_eq : r = n - 1 := by
    by_contra hr_ne
    have hr_lt : r ≤ n - 2 := by omega
    have hNpos : 0 < N ^ 2 := by positivity
    by_cases hr0 : r = 0
    · subst hr0
      have hS0 : S ≤ N ^ 2 := by simpa [N, pow_mul, mul_comm 2 n] using hS_ub
      have hwt_nn : 0 ≤ (wt Q : ℤ) := Nat.cast_nonneg _
      nlinarith only [h8S_eq, hS0, hNpos, hN_ge16, hwt_nn, hh0_nn, hL0_nonneg, hL1_ge]
    · have hwt_lb : (2 : ℤ) ^ m1 - (2 : ℤ) ^ (m1 - r) ≤ 2 * (wt Q : ℤ) := by
        have hW0 := W_zero_eq Q
        rcases hQ_wt_dich with h0q | habsq
        · have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ (m1 - r) := by positivity
          linarith
        · have hle : W Q 0 ≤ (2 : ℤ) ^ (m1 - r) := by linarith [le_abs_self (W Q 0)]
          linarith
      by_cases hr1 : r = 1
      · subst hr1
        have h2m1 : 2 * (2 : ℤ) ^ m1 = N ^ 2 := by
          simp only [N, m1]; rw [← pow_succ', ← pow_mul]; congr 1; omega
        have h2m1_1 : 4 * (2 : ℤ) ^ (m1 - 1) = N ^ 2 := by
          simp only [N, m1]; have h4 : (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
          rw [h4, ← pow_add, ← pow_mul]; congr 1; omega
        have hwt1 : N ^ 2 ≤ 8 * (wt Q : ℤ) := by linarith
        have hSub1 : S ≤ 2 * N ^ 2 := by
          have : (2 : ℤ) ^ (2 * n + 1) = 2 * N ^ 2 := by
            simp only [N]; rw [pow_succ, ← pow_mul, mul_comm 2 n]; ring
          linarith
        nlinarith only [h8S_eq, hwt1, hSub1, hNpos, hN_ge16, hh0_nn, hL0_nonneg, hL1_ge]
      · have hr2 : 2 ≤ r := by omega
        have h2m1 : 2 * (2 : ℤ) ^ m1 = N ^ 2 := by
          simp only [N, m1]; rw [← pow_succ', ← pow_mul]; congr 1; omega
        have h2m1_r : 8 * (2 : ℤ) ^ (m1 - r) ≤ N ^ 2 := by
          have hpow : (2 : ℤ) ^ (m1 - r) ≤ (2 : ℤ) ^ (m1 - 2) :=
            pow_le_pow_right₀ (by decide) (by omega)
          have h8 : 8 * (2 : ℤ) ^ (m1 - 2) = N ^ 2 := by
            simp only [N, m1]; have : (8 : ℤ) = (2 : ℤ) ^ 3 := by norm_num
            rw [this, ← pow_add, ← pow_mul]; congr 1; omega
          linarith
        have hwt2 : 3 * N ^ 2 ≤ 16 * (wt Q : ℤ) := by linarith
        have hSub2 : 4 * S ≤ N ^ 3 := by
          have hpow : (2 : ℤ) ^ (2 * n + r) ≤ (2 : ℤ) ^ (2 * n + (n - 2)) :=
            pow_le_pow_right₀ (by decide) (by omega)
          have h4eq : 4 * (2 : ℤ) ^ (2 * n + (n - 2)) = N ^ 3 := by
            simp only [N]; have : (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
            rw [this, ← pow_add, ← pow_mul]; congr 1; omega
          linarith
        nlinarith only [h8S_eq, hwt2, hSub2, hNpos, hN_ge16, hh0_nn, hL0_nonneg, hL1_ge]
  -- Top-rank radical splitting (`r = n - 1`):
  rcases hQ_split hr_eq with ⟨eQ, p, lam, hp0, hp_bent, hQp⟩
  let m := n - 1
  have hm_ge3 : 3 ≤ m := by omega
  let M : ℤ := (2 : ℤ) ^ m
  have hN_eq : N = 2 * M := by simp only [N, M, m]; rw [← pow_succ']; congr 1; omega
  have hM_ge8 : 8 ≤ M := by
    have : (2 : ℤ) ^ 3 ≤ (2 : ℤ) ^ m := pow_le_pow_right₀ (by decide) hm_ge3; linarith
  let adjQ : Vec m1 →ₗ[ZMod 2] (Vec (2 * m) × ZMod 2) :=
    { toFun := fun x => (fun i => dotProduct (eQ (Pi.single i 1, 0)) x, dotProduct (eQ (0, 1)) x)
      map_add' := fun x₁ x₂ => by ext i <;> simp [dotProduct_add]
      map_smul' := fun c x => by ext i <;> simp [dotProduct_smul] }
  have hadjQ_dot : ∀ (a : Vec (2 * m)) (j : ZMod 2) (x : Vec m1),
      dotProduct (eQ (a, j)) x = dotProduct a (adjQ x).1 + j * (adjQ x).2 := by
    intro a j x
    have hsplit : (a, j) = (a, 0) + (0, j) := by ext <;> simp
    have h1 : dotProduct (eQ (a, 0)) x = dotProduct a (adjQ x).1 := by
      have ha : (a, (0 : ZMod 2)) = ∑ i : Fin (2 * m), a i • (Pi.single i (1 : ZMod 2), (0 : ZMod 2)) := by
        ext k <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      rw [ha, map_sum, sum_dotProduct]; simp_rw [map_smul, smul_dotProduct, smul_eq_mul]
      simp only [dotProduct, adjQ, LinearMap.coe_mk, AddHom.coe_mk]
    have h2 : dotProduct (eQ (0, j)) x = j * (adjQ x).2 := by
      have hj : ((0 : Vec (2 * m)), j) = j • ((0 : Vec (2 * m)), (1 : ZMod 2)) := by ext <;> simp
      rw [hj, map_smul, smul_dotProduct, smul_eq_mul]; rfl
    rw [hsplit, map_add, add_dotProduct, h1, h2]
  have hadjQ_bij : Function.Bijective adjQ := by
    rw [Fintype.bijective_iff_injective_and_card]; refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]; intro x hx; ext i
      have hdot : dotProduct (Pi.single i 1) x = 0 := by
        rcases eQ.surjective (Pi.single i 1) with ⟨⟨a, j⟩, haj⟩
        rw [← haj, hadjQ_dot, hx]; simp
      simpa [single_dotProduct] using hdot
    · simp only [Fintype.card_prod, card_vec, ZMod.card]; rw [← pow_succ]; congr 1; omega
  let eAdjQ : Vec m1 ≃ (Vec (2 * m) × ZMod 2) := Equiv.ofBijective adjQ hadjQ_bij
  let vL : Vec (2 * m) → ℤ := fun y => v (eAdjQ.symm (y, lam))
  let vR : Vec (2 * m) → ℤ := fun y => v (eAdjQ.symm (y, lam + 1))
  let uL : Vec (2 * m) → ℤ := fun y => u (eAdjQ.symm (y, lam))
  let uR : Vec (2 * m) → ℤ := fun y => u (eAdjQ.symm (y, lam + 1))
  have hvL_vals : ∀ y, vL y = -1 ∨ vL y = 0 ∨ vL y = 1 := fun y => hv_vals _
  have hvR_vals : ∀ y, vR y = -1 ∨ vR y = 0 ∨ vR y = 1 := fun y => hv_vals _
  have huL_vals : ∀ y, uL y = -1 ∨ uL y = 0 ∨ uL y = 1 := fun y => hu_vals _
  let ε : Vec (2 * m) → ZMod 2 := fun y => if W p y = M then 0 else 1
  have hWp_ε : ∀ y : Vec (2 * m), W p y = M * sgn (ε y) := fun y => by
    have hb := hp_bent y
    rcases (abs_eq (by linarith only [hM_ge8] : 0 ≤ M)).mp hb with hpos | hneg
    · simp only [ε, if_pos hpos, sgn_zero, mul_one]; exact hpos
    · have hne : W p y ≠ M := by linarith only [hneg, hM_ge8]
      simp only [ε, if_neg hne, sgn_one, mul_neg, mul_one]; exact hneg
  have hε_bent : IsBent ε := by
    intro a
    have hWε : M * W ε a = M ^ 2 * sgn (p a) := by
      have h1 : M * W ε a = walsh (W p) a := by
        change M * walsh (fun y => sgn (ε y)) a = walsh (W p) a
        simp only [walsh, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by rw [hWp_ε y]; ring
      rw [h1]; change walsh (walsh (fun x => sgn (p x))) a = M ^ 2 * sgn (p a)
      rw [walsh_walsh]; simp only [M]; rw [← pow_mul, mul_comm m 2]
    have hWeq : W ε a = M * sgn (p a) := by nlinarith only [hWε, hM_ge8]
    rw [hWeq, abs_mul, abs_sgn, mul_one, abs_of_nonneg (by linarith only [hM_ge8])]
  have hwalsh_v_split : ∀ (a : Vec (2 * m)) (j : ZMod 2),
      walsh v (eQ (a, j)) = sgn (j * lam) * (walsh vL a + sgn j * walsh vR a) := by
    intro a j; simp only [walsh]; rw [← Equiv.sum_comp eAdjQ.symm]; simp only [Fintype.sum_prod_type]
    have hpair : ∀ y : Vec (2 * m),
        (∑ k : ZMod 2, v (eAdjQ.symm (y, k)) * sgn (dotProduct (eQ (a, j)) (eAdjQ.symm (y, k)))) =
        sgn (j * lam) * (vL y * sgn (dotProduct a y) + sgn j * (vR y * sgn (dotProduct a y))) := fun y => by
      have hsumk : ∀ φ : ZMod 2 → ℤ, (∑ k : ZMod 2, φ k) = φ lam + φ (lam + 1) := fun φ => by
        rcases zmod2_cases lam with hlam | hlam
        · rw [hlam, sum_zmod2]; simp
        · rw [hlam, sum_zmod2, add_comm]; simp [show (1 : ZMod 2) + 1 = 0 by decide]
      have happ : ∀ p, adjQ (eAdjQ.symm p) = p := fun p => eAdjQ.apply_symm_apply p
      rw [hsumk, hadjQ_dot, hadjQ_dot, happ, happ]
      simp only [vL, vR, mul_add, mul_one, sgn_add]; ring
    simp_rw [hpair, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hwalsh_u_split : ∀ (a : Vec (2 * m)) (j : ZMod 2),
      walsh u (eQ (a, j)) = sgn (j * lam) * (walsh uL a + sgn j * walsh uR a) := by
    intro a j; simp only [walsh]; rw [← Equiv.sum_comp eAdjQ.symm]; simp only [Fintype.sum_prod_type]
    have hpair : ∀ y : Vec (2 * m),
        (∑ k : ZMod 2, u (eAdjQ.symm (y, k)) * sgn (dotProduct (eQ (a, j)) (eAdjQ.symm (y, k)))) =
        sgn (j * lam) * (uL y * sgn (dotProduct a y) + sgn j * (uR y * sgn (dotProduct a y))) := fun y => by
      have hsumk : ∀ φ : ZMod 2 → ℤ, (∑ k : ZMod 2, φ k) = φ lam + φ (lam + 1) := fun φ => by
        rcases zmod2_cases lam with hlam | hlam
        · rw [hlam, sum_zmod2]; simp
        · rw [hlam, sum_zmod2, add_comm]; simp [show (1 : ZMod 2) + 1 = 0 by decide]
      have happ : ∀ p, adjQ (eAdjQ.symm p) = p := fun p => eAdjQ.apply_symm_apply p
      rw [hsumk, hadjQ_dot, hadjQ_dot, happ, happ]
      simp only [uL, uR, mul_add, mul_one, sgn_add]; ring
    simp_rw [hpair, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  let z : ℤ := ((Finset.univ.filter (fun y : Vec (2 * m) => vL y = 0)).card : ℤ)
  let w : ℤ := ((Finset.univ.filter (fun y : Vec (2 * m) => vL y = -sgn (ε y))).card : ℤ)
  let sR : ℤ := ((Finset.univ.filter (fun y : Vec (2 * m) => vR y ≠ 0)).card : ℤ)
  have hz_nn : 0 ≤ z := Nat.cast_nonneg _
  have hvL_inner : ∑ y : Vec (2 * m), vL y * sgn (ε y) = M ^ 2 - z - 2 * w := by
    have hterm : ∀ y : Vec (2 * m),
        vL y * sgn (ε y) =
          1 - (if vL y = 0 then (1 : ℤ) else 0) - 2 * (if vL y = -sgn (ε y) then (1 : ℤ) else 0) := fun y => by
      rcases hvL_vals y with h | h | h <;> rcases zmod2_cases (ε y) with hε | hε <;> simp [h, hε, sgn]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_vec,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_pow, Nat.cast_ofNat]
    have hM2 : (2 : ℤ) ^ (2 * m) = M ^ 2 := by simp only [M]; rw [← pow_mul, mul_comm]
    rw [hM2]
  have hS_split : S = 4 * M * (M ^ 2 - z - 2 * w) := by
    simp only [S]; rw [← Equiv.sum_comp eQ.toEquiv]
    simp only [LinearEquiv.coe_toEquiv, Fintype.sum_prod_type, B]
    have hterm : ∀ a : Vec (2 * m),
        (∑ j : ZMod 2, 2 * walsh v (eQ (a, j)) * sgn (Q (eQ (a, j)))) = 4 * sgn (p a) * walsh vL a := fun a => by
      rw [sum_zmod2, hQp, hQp, hwalsh_v_split, hwalsh_v_split]
      rcases zmod2_cases lam with hlam | hlam <;> simp [hlam, sgn_zero, sgn_one, sgn_add] <;> ring
    simp_rw [hterm]
    have hinner : ∑ a : Vec (2 * m), sgn (p a) * walsh vL a = M * (M ^ 2 - z - 2 * w) := by
      rw [walsh_inner]
      have h2 : ∑ y : Vec (2 * m), walsh (fun a => sgn (p a)) y * vL y = M * ∑ y : Vec (2 * m), vL y * sgn (ε y) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by change W p y * vL y = _; rw [hWp_ε y]; ring
      rw [h2, hvL_inner]
    have h4mul : ∑ a : Vec (2 * m), 4 * sgn (p a) * walsh vL a = 4 * ∑ a : Vec (2 * m), sgn (p a) * walsh vL a := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [h4mul, hinner]; ring
  have hWQ0_split : W Q 0 = (if lam = 0 then 2 * W p 0 else 0) := by
    simp only [W, walsh, zero_dotProduct, sgn_zero, mul_one]
    rw [← Equiv.sum_comp eQ.toEquiv]; simp only [LinearEquiv.coe_toEquiv, Fintype.sum_prod_type]
    have hterm : ∀ a : Vec (2 * m), (∑ j : ZMod 2, sgn (Q (eQ (a, j)))) = sgn (p a) * (1 + sgn lam) := fun a => by
      rw [sum_zmod2, hQp, hQp, mul_zero, add_zero, mul_one, sgn_add]; ring
    simp_rw [hterm, ← Finset.sum_mul]
    rcases zmod2_cases lam with hlam | hlam
    · simp only [hlam, sgn_zero, ↓reduceIte]; ring
    · simp [hlam, sgn_one]
  let σ : ℤ := if lam = 0 then -sgn (ε 0) else 0
  have hσ_vals : σ = -1 ∨ σ = 0 ∨ σ = 1 := by
    simp only [σ]; split_ifs
    · rcases zmod2_cases (ε 0) with h | h <;> simp [h, sgn]
    · right; left; rfl
  have hwtQ_σ : (wt Q : ℤ) = M ^ 2 + σ * M := by
    have h0q := W_zero_eq Q; rw [hWQ0_split, hWp_ε 0] at h0q
    have h2m1 : (2 : ℤ) ^ m1 = 2 * M ^ 2 := by simp only [M, m1, m]; rw [← pow_mul, ← pow_succ']; congr 1; omega
    simp only [σ]; split_ifs at h0q ⊢ <;> nlinarith only [h0q, h2m1]
  -- Exact Equation (4) KEEPING `L1`!
  have hEq4 : 32 * M * (z + 2 * w) = 32 * M ^ 2 * (1 - σ) + 64 * M * σ - (4 * M ^ 2 * h0 + L0) - L1 := by
    have h1 : 8 * S = 32 * M ^ 3 - 32 * M * (z + 2 * w) := by rw [hS_split]; ring
    have h2 : 8 * N ^ 2 + 8 * (2 * N - 8) * (wt Q : ℤ) + N ^ 2 * h0 + L0 + L1 =
        32 * M ^ 2 + 8 * (4 * M - 8) * (M ^ 2 + σ * M) + 4 * M ^ 2 * h0 + L0 + L1 := by
      rw [hN_eq, hwtQ_σ]; ring
    linarith
  have hEq5 : 8 * M ^ 2 * sR =
      8 * M ^ 2 * (4 * M - 8 + 4 * σ + z) - 64 * M * σ + (4 * M ^ 2 * h0 + L0) := by
    have hcard_u : ((Finset.univ.filter (fun x : Vec m1 => u x ≠ 0)).card : ℤ) =
        2 * M ^ 2 - ((M ^ 2 - z) + sR) := by
      have htot : ∑ x : Vec m1, ((u x) ^ 2 + (v x) ^ 2) = 2 * M ^ 2 := by
        simp_rw [huv_sq, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul, mul_one,
          Nat.cast_pow, Nat.cast_ofNat]
        simp only [M, m1, m]; rw [← pow_mul, ← pow_succ']; congr 1; omega
      rw [Finset.sum_add_distrib, sum_sq_ternary u hu_vals] at htot
      have hv_split : ∑ x : Vec m1, (v x) ^ 2 = (M ^ 2 - z) + sR := by
        rw [← Equiv.sum_comp eAdjQ.symm, Fintype.sum_prod_type]
        have hpair : ∀ y : Vec (2 * m), (∑ k : ZMod 2, (v (eAdjQ.symm (y, k))) ^ 2) = (vL y) ^ 2 + (vR y) ^ 2 := fun y => by
          rcases zmod2_cases lam with hlam | hlam
          · rw [sum_zmod2]; simp [hlam, vL, vR]
          · rw [sum_zmod2, add_comm]; simp [hlam, vL, vR, show (1 : ZMod 2) + 1 = 0 by decide]
        simp_rw [hpair, Finset.sum_add_distrib, sum_sq_ternary vL hvL_vals, sum_sq_ternary vR hvR_vals]
        have hcomp : ((Finset.univ.filter (fun y : Vec (2 * m) => vL y ≠ 0)).card : ℤ) = M ^ 2 - z := by
          have hsum := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Vec (2 * m)))
            (fun y => vL y = 0) (fun _ => (1 : ℤ))
          simp only [Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul, mul_one,
            Nat.cast_pow, Nat.cast_ofNat] at hsum
          have hM2 : (2 : ℤ) ^ (2 * m) = M ^ 2 := by simp only [M]; rw [← pow_mul, mul_comm]
          linarith only [hsum, hM2]
        rw [hcomp]
      linarith
    have h2m1 : (2 : ℤ) ^ m1 = 2 * M ^ 2 := by simp only [M, m1, m]; rw [← pow_mul, ← pow_succ']; congr 1; omega
    have hE0_comb : 8 * M ^ 2 * ((Finset.univ.filter (fun x : Vec m1 => u x ≠ 0)).card : ℤ) =
        8 * M ^ 4 - 4 * M ^ 2 * h0 - (32 * M - 64) * (M ^ 2 + σ * M) - L0 := by
      have h1 := hE0_parseval; have h2 := hE0_eq
      rw [hN_eq] at h1; rw [hN_eq, h2m1, hwtQ_σ] at h2; linarith only [h1, h2]
    rw [hcard_u] at hE0_comb; linarith
  have hEq6 : M ^ 2 * sR ≤ 4 * M ^ 2 + (2 * M ^ 2 + 4 * M) * (z + 2 * w) - M ^ 2 * z := by
    have hsum_abs_le : ∀ a : Vec (2 * m), |walsh vL a| + |walsh vR a| ≤ M + 2 := by
      intro a
      have h0 := (hB_spec (eQ (a, 0))).1; have h1 := (hB_spec (eQ (a, 1))).1
      simp only [B] at h0 h1
      rw [hwalsh_v_split, zero_mul, sgn_zero, one_mul, one_mul, abs_mul] at h0
      rw [hwalsh_v_split, one_mul, sgn_one, abs_mul, abs_mul, abs_sgn, one_mul] at h1
      rw [show |(2 : ℤ)| = 2 by decide, hN_eq] at h0 h1
      have hle0 : |walsh vL a + walsh vR a| ≤ M + 2 := by linarith
      have hle1 : |walsh vL a - walsh vR a| ≤ M + 2 := by
        simpa [sub_eq_add_neg] using (by linarith : |walsh vL a + -1 * walsh vR a| ≤ M + 2)
      rw [abs_le] at hle0 hle1
      cases abs_cases (walsh vL a) <;> cases abs_cases (walsh vR a) <;> linarith
    have hpt : ∀ a : Vec (2 * m), (walsh vR a) ^ 2 ≤ (M + 2) ^ 2 - 2 * (M + 2) * |walsh vL a| + (walsh vL a) ^ 2 := by
      intro a
      have h1 := hsum_abs_le a
      have h3 : (walsh vR a) ^ 2 ≤ (M + 2 - |walsh vL a|) ^ 2 := by
        rw [← sq_abs (walsh vR a)]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
      have h4 : (M + 2 - |walsh vL a|) ^ 2 = (M + 2) ^ 2 - 2 * (M + 2) * |walsh vL a| + (walsh vL a) ^ 2 := by
        rw [sub_sq, sq_abs]
      linarith
    have hsum_pt := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hpt a
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      card_vec, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_pow, Nat.cast_ofNat] at hsum_pt
    have hM2 : (2 : ℤ) ^ (2 * m) = M ^ 2 := by simp only [M]; rw [← pow_mul, mul_comm]
    rw [hM2] at hsum_pt
    have hPvR : ∑ a : Vec (2 * m), (walsh vR a) ^ 2 = M ^ 2 * sR := by
      rw [parseval, sum_sq_ternary vR hvR_vals, hM2]
    have hPvL : ∑ a : Vec (2 * m), (walsh vL a) ^ 2 = M ^ 2 * (M ^ 2 - z) := by
      rw [parseval, sum_sq_ternary vL hvL_vals, hM2]; congr 1
      have hsum := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Vec (2 * m)))
        (fun y => vL y = 0) (fun _ => (1 : ℤ))
      simp only [Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul, mul_one,
        Nat.cast_pow, Nat.cast_ofNat] at hsum
      linarith only [hsum, hM2]
    have hL1_vL : M * (M ^ 2 - z - 2 * w) ≤ ∑ a : Vec (2 * m), |walsh vL a| := by
      calc M * (M ^ 2 - z - 2 * w)
          = ∑ a : Vec (2 * m), sgn (p a) * walsh vL a := by
            rw [walsh_inner]
            have h2 : ∑ y : Vec (2 * m), walsh (fun a => sgn (p a)) y * vL y = M * ∑ y : Vec (2 * m), vL y * sgn (ε y) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by change W p y * vL y = _; rw [hWp_ε y]; ring
            rw [h2, hvL_inner]
        _ ≤ ∑ a : Vec (2 * m), |walsh vL a| := Finset.sum_le_sum fun a _ => by
            rcases zmod2_cases (p a) with hpa | hpa
            · simp [hpa, sgn_zero, le_abs_self]
            · simp [hpa, sgn_one, neg_le_abs]
    rw [hPvR, hPvL] at hsum_pt; nlinarith only [hsum_pt, hL1_vL, hM_ge8]
  -- Combine `hEq4`, `hEq5`, `hEq6` keeping `L1`:
  have hcomb :
      8 * M ^ 2 * (4 * M - 8 + 4 * σ + z) - 64 * M * σ + (4 * M ^ 2 * h0 + L0) ≤
      32 * M ^ 2 + (16 * M ^ 2 + 32 * M) * (z + 2 * w) - 8 * M ^ 2 * z := by linarith only [hEq5, hEq6]
  have hElim :
      2 * (8 * M ^ 2 * (4 * M - 8 + 4 * σ + z) - 64 * M * σ + (4 * M ^ 2 * h0 + L0)) ≤
      2 * (32 * M ^ 2 - 8 * M ^ 2 * z) +
        (M + 2) * (32 * M ^ 2 * (1 - σ) + 64 * M * σ - (4 * M ^ 2 * h0 + L0) - L1) := by
    have hmul2 : 2 * (8 * M ^ 2 * (4 * M - 8 + 4 * σ + z) - 64 * M * σ + (4 * M ^ 2 * h0 + L0)) ≤
        2 * (32 * M ^ 2 - 8 * M ^ 2 * z) + (M + 2) * (32 * M * (z + 2 * w)) := by
      have hlin : 2 * ((16 * M ^ 2 + 32 * M) * (z + 2 * w)) = (M + 2) * (32 * M * (z + 2 * w)) := by ring
      linarith only [hcomb, hlin]
    rw [hEq4] at hmul2; exact hmul2
  have hM2_pos : 0 < M ^ 2 := by positivity
  have hM3_ge : 8 * M ^ 2 ≤ M ^ 3 := by nlinarith only [hM_ge8, hM2_pos]
  have hA_loss_nn : 0 ≤ 4 * M ^ 2 * h0 + L0 := by nlinarith only [hM2_pos, hh0_nn, hL0_nonneg]
  have hL1_ge4M2 : 4 * M ^ 2 ≤ L1 := by rw [hN_eq] at hL1_ge; linarith
  have hzm2_nn : 0 ≤ M ^ 2 * z := by nlinarith only [hM2_pos, hz_nn]
  -- Force `σ = -1`:
  have hσ_neg1 : σ = -1 := by
    have hmul_L1 : (M + 2) * (4 * M ^ 2) ≤ (M + 2) * L1 :=
      mul_le_mul_of_nonneg_left hL1_ge4M2 (by linarith only [hM_ge8])
    have hmul_A : 0 ≤ (M + 4) * (4 * M ^ 2 * h0 + L0) :=
      mul_nonneg (by linarith only [hM_ge8]) hA_loss_nn
    rcases hσ_vals with h | h | h
    · exact h
    · rw [h] at hElim; nlinarith only [hElim, hM3_ge, hzm2_nn, hmul_L1, hmul_A, hM_ge8, hM2_pos]
    · rw [h] at hElim
      have hM8 : 8 * M ≤ M ^ 2 := by nlinarith only [hM_ge8]
      nlinarith only [hElim, hM3_ge, hzm2_nn, hmul_L1, hmul_A, hM8, hM_ge8, hM2_pos]
  -- Master Inequality with `(M + 2) * L1 ≥ 4 * M^2 * (M + 2)`!
  have hMaster : 32 * M ^ 2 * z + (M + 4) * (4 * M ^ 2 * h0 + L0) + (M + 2) * L1 ≤
      320 * M ^ 2 - 256 * M := by rw [hσ_neg1] at hElim; linarith only [hElim]
  have hMaster_red : 32 * M ^ 2 * z + (M + 4) * (4 * M ^ 2 * h0 + L0) ≤
      320 * M ^ 2 - 256 * M - 4 * M ^ 2 * (M + 2) := by
    have hmul_L1 : (M + 2) * (4 * M ^ 2) ≤ (M + 2) * L1 :=
      mul_le_mul_of_nonneg_left hL1_ge4M2 (by linarith only [hM_ge8])
    linarith only [hMaster, hmul_L1]
  -- Eliminate all `n ≥ 8` (`M ≥ 128`) in one line!
  have hn_le7 : n ≤ 7 := by
    by_contra hgt
    have hM128 : 128 ≤ M := by
      have : (2 : ℤ) ^ 7 ≤ (2 : ℤ) ^ m := pow_le_pow_right₀ (by decide) (by omega); linarith
    have hmul_A : 0 ≤ (M + 4) * (4 * M ^ 2 * h0 + L0) :=
      mul_nonneg (by linarith only [hM128]) hA_loss_nn
    nlinarith only [hMaster_red, hmul_A, hzm2_nn, hM128, hM2_pos]
  -- Now `n ∈ {4, 5, 6, 7}` (`M ∈ {8, 16, 32, 64}`): deduce `lam = 0`, `ε 0 = 0`, `z = 0`, and Rigidity contradiction!
  have hlam0 : lam = 0 := by
    by_contra hne
    have : σ = 0 := by simp [σ, hne]
    linarith
  have hε0 : ε 0 = 0 := by
    have hσeq : σ = -sgn (ε 0) := by simp [σ, hlam0]
    rcases zmod2_cases (ε 0) with h | h
    · exact h
    · rw [h, sgn_one] at hσeq; linarith
  have hWp0 : W p 0 = M := by rw [hWp_ε 0, hε0, sgn_zero, mul_one]
  have h4_uL : ∀ a : Vec (2 * m), (4 : ℤ) ∣ walsh uL a := by
    intro a
    have hA0 := (hA_spec (eQ (a, 0))).2; have hA1 := (hA_spec (eQ (a, 1))).2
    rw [hQp, hlam0] at hA0 hA1; simp only [zero_mul, add_zero] at hA0 hA1
    have hsum16 : (16 : ℤ) ∣ (A (eQ (a, 0)) + A (eQ (a, 1))) := by
      rcases hA0 with ⟨t0, ht0⟩; rcases hA1 with ⟨t1, ht1⟩
      exact ⟨t0 + t1 + ((p a).val : ℤ), by linarith⟩
    have hsum_eq : A (eQ (a, 0)) + A (eQ (a, 1)) = 4 * walsh uL a := by
      simp only [A, hwalsh_u_split, hlam0, mul_zero, sgn_zero, sgn_one]; ring
    rw [hsum_eq] at hsum16; rcases hsum16 with ⟨t, ht⟩; exact ⟨t, by linarith⟩
  have hz_eq_uL : ((Finset.univ.filter (fun y : Vec (2 * m) => uL y ≠ 0)).card : ℤ) = z := by
    congr 1; congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, uL, vL]
    have hsq := huv_sq (eAdjQ.symm (y, lam))
    rcases hu_vals (eAdjQ.symm (y, lam)) with hu | hu | hu <;>
    rcases hv_vals (eAdjQ.symm (y, lam)) with hv | hv | hv <;>
    (rw [hu, hv] at hsq ⊢; simp; try omega)
  have hz_even_ne2 := four_dvd_walsh_ternary_card uL huL_vals h4_uL
  have hz_zero : z = 0 := by
    have hmul_A : 0 ≤ (M + 4) * (4 * M ^ 2 * h0 + L0) :=
      mul_nonneg (by linarith only [hM_ge8]) hA_loss_nn
    have hz_le7 : z ≤ 7 := by
      have hquad : 0 < 4 * M * ((M - 7) ^ 2 + 15) := by positivity
      have hdiff : 256 * M ^ 2 - (320 * M ^ 2 - 256 * M - 4 * M ^ 2 * (M + 2)) =
          4 * M * ((M - 7) ^ 2 + 15) := by ring
      have hlt8 : 32 * M ^ 2 * z < 256 * M ^ 2 := by linarith only [hMaster_red, hmul_A, hquad, hdiff]
      have hz8 : z < 8 := by nlinarith only [hlt8, hM2_pos]
      omega
    have hz_even : Even (Finset.univ.filter (fun y : Vec (2 * m) => uL y ≠ 0)).card := hz_even_ne2.1
    have hz_ne2 : (Finset.univ.filter (fun y : Vec (2 * m) => uL y ≠ 0)).card ≠ 2 := hz_even_ne2.2
    by_contra hz_ne0
    have hz_ge4 : 4 ≤ z := by rcases hz_even with ⟨k, hk⟩; omega
    have hz_le6 : z ≤ 6 := by rcases hz_even with ⟨k, hk⟩; omega
    have hM_le32 : M ≤ 32 := by
      by_contra hgt
      have hM64 : 64 ≤ M := by
        have hm_ge6 : 6 ≤ m := by
          by_contra hlt
          have hle : (2 : ℤ) ^ m ≤ (2 : ℤ) ^ 5 := pow_le_pow_right₀ (by decide) (by omega)
          exact hgt (by simpa [M] using hle)
        have hm6 : m = 6 := by omega
        simp [M, hm6]
      have h32z : 128 * M ^ 2 ≤ 32 * M ^ 2 * z := by nlinarith only [hz_ge4, hM2_pos]
      nlinarith only [hMaster_red, hmul_A, h32z, hM64, hM2_pos]
    -- Lemma 5 + energy-loss contradiction on `M ∈ {8, 16, 32}`, `z ∈ {4, 6}`:
    have hL5_id : 2 * ∑ a ∈ Finset.univ.filter (fun a : Vec (2 * m) => p a = 0), (walsh uL a) ^ 2 =
        M ^ 2 * z + ∑ x : Vec (2 * m), ∑ y : Vec (2 * m), uL x * uL y * W p (x + y) := by
      have h1 : 2 * ∑ a ∈ Finset.univ.filter (fun a : Vec (2 * m) => p a = 0), (walsh uL a) ^ 2 =
          ∑ a : Vec (2 * m), (1 + sgn (p a)) * (walsh uL a) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Vec (2 * m) => p a = 0)]
        have hpos_part : ∑ a ∈ Finset.univ.filter (fun a : Vec (2 * m) => p a = 0), (1 + sgn (p a)) * (walsh uL a) ^ 2 =
            ∑ a ∈ Finset.univ.filter (fun a : Vec (2 * m) => p a = 0), 2 * (walsh uL a) ^ 2 :=
          Finset.sum_congr rfl fun a ha => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha; rw [ha, sgn_zero]; ring
        have hzero_part : ∑ a ∈ Finset.univ.filter (fun a : Vec (2 * m) => ¬ p a = 0), (1 + sgn (p a)) * (walsh uL a) ^ 2 = 0 :=
          Finset.sum_eq_zero fun a ha => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
            rcases zmod2_cases (p a) with h | h
            · exact absurd h ha
            · rw [h, sgn_one]; ring
        rw [hpos_part, hzero_part, add_zero]
      rw [h1]
      have hsplit : ∑ a : Vec (2 * m), (1 + sgn (p a)) * (walsh uL a) ^ 2 =
          (∑ a : Vec (2 * m), (walsh uL a) ^ 2) + ∑ a : Vec (2 * m), sgn (p a) * (walsh uL a) ^ 2 := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ => by ring
      rw [hsplit]
      have hfirst : ∑ a : Vec (2 * m), (walsh uL a) ^ 2 = M ^ 2 * z := by
        rw [parseval, sum_sq_ternary uL huL_vals, hz_eq_uL]; simp only [M]; rw [← pow_mul, mul_comm m 2]
      have hsecond : ∑ a : Vec (2 * m), sgn (p a) * (walsh uL a) ^ 2 =
          ∑ x : Vec (2 * m), ∑ y : Vec (2 * m), uL x * uL y * W p (x + y) := by
        have hexp : ∀ a : Vec (2 * m), sgn (p a) * (walsh uL a) ^ 2 =
            ∑ x : Vec (2 * m), ∑ y : Vec (2 * m), uL x * uL y * (sgn (p a) * sgn (dotProduct (x + y) a)) := fun a => by
          simp only [sq, walsh, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [add_dotProduct, dotProduct_comm_vec x a, dotProduct_comm_vec y a, sgn_add]; ring
        simp_rw [hexp]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => by rw [← Finset.mul_sum]; rfl
      rw [hfirst, hsecond]
    have hL5_lb : M * (2 * z - z ^ 2) ≤ ∑ x : Vec (2 * m), ∑ y : Vec (2 * m), uL x * uL y * W p (x + y) := by
      have hpt : ∀ x y : Vec (2 * m),
          (if x = y then M * (uL x) ^ 2 else -M * ((uL x) ^ 2 * (uL y) ^ 2)) ≤ uL x * uL y * W p (x + y) := by
        intro x y; by_cases hxy : x = y
        · subst hxy; rw [if_pos rfl, vec_add_self, hWp0]; linarith [show uL x * uL x * M = M * (uL x) ^ 2 by ring]
        · rw [if_neg hxy]
          have hle := abs_le.mp (le_of_eq (hp_bent (x + y)))
          rcases huL_vals x with hx | hx | hx <;> rcases huL_vals y with hy | hy | hy <;> simp [hx, hy] <;> linarith
      have hsum_le := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
        Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hpt x y
      have hlhs : (∑ x : Vec (2 * m), ∑ y : Vec (2 * m),
          if x = y then M * (uL x) ^ 2 else -M * ((uL x) ^ 2 * (uL y) ^ 2)) = M * (2 * z - z ^ 2) := by
        have hrew : ∀ x y : Vec (2 * m),
            (if x = y then M * (uL x) ^ 2 else -M * ((uL x) ^ 2 * (uL y) ^ 2)) =
            (if x = y then 2 * M * (uL x) ^ 2 else 0) - M * ((uL x) ^ 2 * (uL y) ^ 2) := fun x y => by
          by_cases hxy : x = y
          · subst hxy; rw [if_pos rfl, if_pos rfl]; rcases huL_vals x with hx | hx | hx <;> simp [hx] <;> ring
          · rw [if_neg hxy, if_neg hxy, zero_sub]; ring
        simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, ← Finset.sum_mul,
          sum_sq_ternary uL huL_vals, hz_eq_uL]
        ring
      linarith
    let S4 := Finset.univ.filter (fun a : Vec (2 * m) => p a = 0 ∧ walsh uL a ≠ 0)
    have hS4_card : M ^ 2 * z + M * (2 * z - z ^ 2) ≤ 32 * (S4.card : ℤ) := by
      have hterm : ∀ a ∈ Finset.univ.filter (fun a : Vec (2 * m) => p a = 0),
          (walsh uL a) ^ 2 = if walsh uL a ≠ 0 then (16 : ℤ) else 0 := by
        intro a _; by_cases h0a : walsh uL a = 0
        · simp [h0a]
        · rw [if_pos h0a]
          have hbd : |walsh uL a| ≤ z := by
            calc |walsh uL a| ≤ ∑ y : Vec (2 * m), |uL y * sgn (dotProduct a y)| := Finset.abs_sum_le_sum_abs _ _
              _ = ∑ y : Vec (2 * m), (uL y) ^ 2 := Finset.sum_congr rfl fun y _ => by
                  rw [abs_mul, abs_sgn, mul_one]; rcases huL_vals y with h | h | h <;> simp [h]
              _ = z := by rw [sum_sq_ternary uL huL_vals, hz_eq_uL]
          rcases h4_uL a with ⟨k, hk⟩; rw [hk] at h0a hbd ⊢
          rw [abs_mul, show |(4 : ℤ)| = 4 by decide] at hbd
          have hk1 : |k| = 1 := by
            rcases lt_or_gt_of_ne (show k ≠ 0 by omega) with h | h
            · rw [abs_of_neg h] at hbd ⊢; omega
            · rw [abs_of_pos h] at hbd ⊢; omega
          have hsq : k ^ 2 = 1 := by rw [← sq_abs, hk1]; norm_num
          nlinarith only [hsq]
      have hsum16 : ∑ a ∈ Finset.univ.filter (fun a : Vec (2 * m) => p a = 0), (walsh uL a) ^ 2 = 16 * (S4.card : ℤ) := by
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]
        change (S4.card : ℤ) * 16 = 16 * (S4.card : ℤ); ring
      linarith only [hL5_id, hL5_lb, hsum16]
    have hEnergy_S4 : (S4.card : ℤ) * (64 * M - 256) ≤ 4 * M ^ 2 * h0 + L0 := by
      have hQ0_le : ∑ x ∈ Finset.univ.filter (fun x : Vec m1 => Q x = 0), (4 * M ^ 2 - (A x) ^ 2) ≤
          4 * M ^ 2 * h0 + L0 := by
        have hN2 : N ^ 2 = 4 * M ^ 2 := by rw [hN_eq]; ring
        have hnonneg_Q1 : 0 ≤ ∑ x ∈ Finset.univ.filter (fun x : Vec m1 => Q x = 1), ((N - 8) ^ 2 - (A x) ^ 2) :=
          Finset.sum_nonneg fun x hx => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            have h1 := hA_bd1 x hx; rw [← sq_abs (A x)]; nlinarith only [h1, hN_ge16, abs_nonneg (A x)]
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun x : Vec m1 => Q x = 0)) (fun x => A x = 0)]
        simp only [Finset.filter_filter]
        have hzero_le : ∑ x ∈ Finset.univ.filter (fun x : Vec m1 => Q x = 0 ∧ A x = 0), (4 * M ^ 2 - (A x) ^ 2) ≤
            4 * M ^ 2 * h0 := by
          have hcongr : ∑ x ∈ Finset.univ.filter (fun x : Vec m1 => Q x = 0 ∧ A x = 0), (4 * M ^ 2 - (A x) ^ 2) =
              ∑ _x ∈ Finset.univ.filter (fun x : Vec m1 => Q x = 0 ∧ A x = 0), 4 * M ^ 2 :=
            Finset.sum_congr rfl fun x hx => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx; rw [hx.2]; ring
          rw [hcongr, Finset.sum_const, nsmul_eq_mul]
          have hcle : ((Finset.univ.filter (fun x : Vec m1 => Q x = 0 ∧ A x = 0)).card : ℤ) ≤ h0 :=
            Nat.cast_le.mpr (Finset.card_le_card fun x hx => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.2)
          nlinarith only [hcle, hM_ge8]
        have hnz_eq : ∑ x ∈ Finset.univ.filter (fun x : Vec m1 => Q x = 0 ∧ A x ≠ 0), (4 * M ^ 2 - (A x) ^ 2) =
            ∑ x ∈ Finset.univ.filter (fun x : Vec m1 => Q x = 0 ∧ A x ≠ 0), (N ^ 2 - (A x) ^ 2) := by simp_rw [hN2]
        simp only [L0]; linarith
      have hpull : ∑ a ∈ S4, ∑ j : ZMod 2, (4 * M ^ 2 - (A (eQ (a, j))) ^ 2) ≤
          ∑ x ∈ Finset.univ.filter (fun x : Vec m1 => Q x = 0), (4 * M ^ 2 - (A x) ^ 2) := by
        have hall_eq : ∑ x ∈ Finset.univ.filter (fun x : Vec m1 => Q x = 0), (4 * M ^ 2 - (A x) ^ 2) =
            ∑ a ∈ Finset.univ.filter (fun a : Vec (2 * m) => p a = 0),
              ∑ j : ZMod 2, (4 * M ^ 2 - (A (eQ (a, j))) ^ 2) := by
          have h1 : ∑ x ∈ Finset.univ.filter (fun x : Vec m1 => Q x = 0), (4 * M ^ 2 - (A x) ^ 2) =
              ∑ x : Vec m1, if Q x = 0 then 4 * M ^ 2 - (A x) ^ 2 else 0 := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          rw [h1, ← Equiv.sum_comp eQ.toEquiv, Fintype.sum_prod_type]
          simp only [LinearEquiv.coe_toEquiv, hQp, hlam0, zero_mul, add_zero]
          have h2 : ∀ a : Vec (2 * m),
              (∑ j : ZMod 2, if p a = 0 then 4 * M ^ 2 - (A (eQ (a, j))) ^ 2 else 0) =
              if p a = 0 then ∑ j : ZMod 2, (4 * M ^ 2 - (A (eQ (a, j))) ^ 2) else 0 := fun a => by
            split_ifs <;> simp
          simp_rw [h2, Finset.sum_ite, Finset.sum_const_zero, add_zero]; rfl
        rw [hall_eq]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => by
          simp only [S4, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha.1) ?_
        intro a ha _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        refine Finset.sum_nonneg fun j _ => ?_
        have hbd := hA_bd0 (eQ (a, j)) (by rw [hQp, hlam0]; simpa using ha)
        rw [hN_eq] at hbd; rw [← sq_abs (A (eQ (a, j)))]; nlinarith only [hbd, hM_ge8, abs_nonneg (A (eQ (a, j)))]
      have hpair_lb : ∀ a ∈ S4, 64 * M - 256 ≤ ∑ j : ZMod 2, (4 * M ^ 2 - (A (eQ (a, j))) ^ 2) := by
        intro a ha; simp only [S4, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        have hq0 : Q (eQ (a, 0)) = 0 := by rw [hQp, hlam0]; simpa using ha.1
        have hq1 : Q (eQ (a, 1)) = 0 := by rw [hQp, hlam0]; simpa using ha.1
        have hbd0 := hA_bd0 (eQ (a, 0)) hq0; have hbd1 := hA_bd0 (eQ (a, 1)) hq1
        rw [hN_eq] at hbd0 hbd1
        have hdvd0 : (16 : ℤ) ∣ A (eQ (a, 0)) := by have h := (hA_spec (eQ (a, 0))).2; rw [hq0] at h; simpa using h
        have hdvd1 : (16 : ℤ) ∣ A (eQ (a, 1)) := by have h := (hA_spec (eQ (a, 1))).2; rw [hq1] at h; simpa using h
        have hsumA : A (eQ (a, 0)) + A (eQ (a, 1)) = 4 * walsh uL a := by
          simp only [A, hwalsh_u_split, hlam0, mul_zero, sgn_zero, sgn_one]; ring
        have huLa_abs : |walsh uL a| = 4 := by
          have hbd : |walsh uL a| ≤ z := by
            calc |walsh uL a| ≤ ∑ y : Vec (2 * m), |uL y * sgn (dotProduct a y)| := Finset.abs_sum_le_sum_abs _ _
              _ = ∑ y : Vec (2 * m), (uL y) ^ 2 := Finset.sum_congr rfl fun y _ => by
                  rw [abs_mul, abs_sgn, mul_one]; rcases huL_vals y with h | h | h <;> simp [h]
              _ = z := by rw [sum_sq_ternary uL huL_vals, hz_eq_uL]
          rcases h4_uL a with ⟨k, hk⟩; have hne := ha.2; rw [hk] at hne hbd ⊢
          rw [abs_mul, show |(4 : ℤ)| = 4 by decide] at hbd ⊢
          have hk_ge1 : 1 ≤ |k| := by
            rcases lt_or_gt_of_ne (show k ≠ 0 by omega) with h | h
            · rw [abs_of_neg h]; omega
            · rw [abs_of_pos h]; omega
          omega
        have hnot_both : |A (eQ (a, 0))| ≤ 2 * M - 16 ∨ |A (eQ (a, 1))| ≤ 2 * M - 16 := by
          rcases hdvd0 with ⟨k0, hk0⟩; rcases hdvd1 with ⟨k1, hk1⟩
          have h8M : (8 : ℤ) ∣ M := by
            have : (2 : ℤ) ^ m = 8 * (2 : ℤ) ^ (m - 3) := by
              calc (2 : ℤ) ^ m = (2 : ℤ) ^ (3 + (m - 3)) := by rw [Nat.add_sub_of_le hm_ge3]
                _ = 8 * (2 : ℤ) ^ (m - 3) := by rw [pow_add]; norm_num
            exact ⟨(2 : ℤ) ^ (m - 3), this⟩
          rcases h8M with ⟨qM, hqM⟩
          rw [hk0, hqM] at hbd0; rw [hk1, hqM] at hbd1; rw [hk0, hk1] at hsumA; rw [abs_le] at hbd0 hbd1
          have hsum_abs : |16 * k0 + 16 * k1| = 16 := by rw [hsumA, abs_mul, huLa_abs]; norm_num
          rw [hk0, hk1, hqM]
          have h1 : k0 + k1 = 1 ∨ k0 + k1 = -1 := by
            have : 16 * |k0 + k1| = 16 := by
              have hfac : 16 * k0 + 16 * k1 = 16 * (k0 + k1) := by ring
              rw [hfac, abs_mul, show |(16 : ℤ)| = 16 by decide] at hsum_abs; exact hsum_abs
            exact (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp (by omega)
          by_cases h0eq : k0 = qM ∨ k0 = -qM
          · right
            have h1le : -qM + 1 ≤ k1 ∧ k1 ≤ qM - 1 := by
              rcases h0eq with rfl | rfl <;> rcases h1 with h1 | h1 <;> omega
            rw [abs_le]; omega
          · left
            rw [abs_le]; omega
        rw [sum_zmod2]
        have hnn0 : 0 ≤ 4 * M ^ 2 - (A (eQ (a, 0))) ^ 2 := by rw [← sq_abs (A (eQ (a, 0)))]; nlinarith only [hbd0, hN_eq, hM_ge8, abs_nonneg (A (eQ (a, 0)))]
        have hnn1 : 0 ≤ 4 * M ^ 2 - (A (eQ (a, 1))) ^ 2 := by rw [← sq_abs (A (eQ (a, 1)))]; nlinarith only [hbd1, hN_eq, hM_ge8, abs_nonneg (A (eQ (a, 1)))]
        rcases hnot_both with hlt0 | hlt1
        · have : 64 * M - 256 ≤ 4 * M ^ 2 - (A (eQ (a, 0))) ^ 2 := by rw [← sq_abs (A (eQ (a, 0)))]; nlinarith only [hlt0, hN_eq, hM_ge8, abs_nonneg (A (eQ (a, 0)))]
          linarith
        · have : 64 * M - 256 ≤ 4 * M ^ 2 - (A (eQ (a, 1))) ^ 2 := by rw [← sq_abs (A (eQ (a, 1)))]; nlinarith only [hlt1, hN_eq, hM_ge8, abs_nonneg (A (eQ (a, 1)))]
          linarith
      have hsum_S4 := Finset.sum_le_sum hpair_lb
      rw [Finset.sum_const, nsmul_eq_mul] at hsum_S4; linarith
    have h32_bound : (M ^ 2 * z + M * (2 * z - z ^ 2)) * (64 * M - 256) ≤ 32 * (4 * M ^ 2 * h0 + L0) := by
      have hmul := mul_le_mul_of_nonneg_right hS4_card (by linarith only [hM_ge8] : 0 ≤ 64 * M - 256)
      linarith only [hmul, hEnergy_S4]
    have hM_cases : M = 8 ∨ M = 16 ∨ M = 32 := by
      have hm_le5 : m ≤ 5 := by
        by_contra hgt
        have hge : (2 : ℤ) ^ 6 ≤ (2 : ℤ) ^ m := pow_le_pow_right₀ (by decide) (by omega)
        linarith only [hM_le32, (show (64 : ℤ) ≤ M by simpa [M] using hge)]
      have hm_cases : m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hm_cases with h | h | h <;> simp [M, h]
    have hz_cases : z = 4 ∨ z = 6 := by rcases hz_even with ⟨k, hk⟩; omega
    rcases hM_cases with hM | hM | hM <;> rcases hz_cases with hz | hz <;>
      (rw [hM, hz] at hMaster_red h32_bound; nlinarith only [hMaster_red, h32_bound])
  -- Step 8: `z = 0` ⇒ `2 ≤ distH ε f₂ ≤ 2^m - 2` ⇒ Rigidity contradiction (`forbidden_bent_window`)!
  have hvL_nz : ∀ y : Vec (2 * m), vL y = -1 ∨ vL y = 1 := fun y => by
    have hnot0 : vL y ≠ 0 := by
      intro h0y
      have hpos : 0 < (Finset.univ.filter (fun y : Vec (2 * m) => vL y = 0)).card :=
        Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0y⟩⟩
      dsimp only [z] at hz_zero; omega
    rcases hvL_vals y with h | h | h
    · left; exact h
    · exact absurd h hnot0
    · right; exact h
  let f₂ : Vec (2 * m) → ZMod 2 := fun y => if vL y = 1 then 0 else 1
  have hvL_eq_sgn : ∀ y : Vec (2 * m), vL y = sgn (f₂ y) := fun y => by
    rcases hvL_nz y with h | h <;> simp [f₂, h, sgn]
  have hWf₂_bd : ∀ a : Vec (2 * m), |W f₂ a| ≤ M + 2 := by
    intro a
    have hWeq : W f₂ a = walsh vL a := Finset.sum_congr rfl fun y _ => by rw [hvL_eq_sgn]
    rw [hWeq]
    have h0 := (hB_spec (eQ (a, 0))).1; have h1 := (hB_spec (eQ (a, 1))).1
    simp only [B] at h0 h1
    rw [hwalsh_v_split, zero_mul, sgn_zero, one_mul, one_mul] at h0
    rw [hwalsh_v_split, hlam0, mul_zero, sgn_zero, one_mul, sgn_one] at h1
    rw [abs_mul, show |(2 : ℤ)| = 2 by decide, hN_eq] at h0 h1
    have hle0 : |walsh vL a + walsh vR a| ≤ M + 2 := by linarith only [h0]
    have hle1 : |walsh vL a - walsh vR a| ≤ M + 2 := by
      simpa [sub_eq_add_neg] using (by linarith only [h1] : |walsh vL a + -1 * walsh vR a| ≤ M + 2)
    rw [abs_le] at hle0 hle1 ⊢; constructor <;> linarith only [hle0, hle1]
  have hdist_eq_w : (distH ε f₂ : ℤ) = w := by
    simp only [distH, w]; congr 1; congr 1; ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod2_cases (ε y) with hε | hε <;> rcases hvL_nz y with hv | hv <;> simp [f₂, hε, hv, sgn]
  have hw_lo : 2 ≤ distH ε f₂ := by
    have hcomb_z0 : 8 * M ^ 2 * (4 * M - 12) + 64 * M ≤ 32 * M ^ 2 + (16 * M ^ 2 + 32 * M) * (2 * w) := by
      rw [hσ_neg1, hz_zero] at hEq5; rw [hz_zero] at hEq6
      nlinarith only [hEq5, hEq6, hA_loss_nn, hM2_pos]
    have hw_ge2 : 2 ≤ w := by nlinarith only [hcomb_z0, hM3_ge, hM2_pos, hM_ge8]
    omega
  have hw_hi : distH ε f₂ ≤ 2 ^ m - 2 := by
    have h4_z0 : 64 * M * w ≤ 60 * M ^ 2 - 64 * M := by
      rw [hσ_neg1, hz_zero] at hEq4; linarith only [hEq4, hA_loss_nn, hL1_ge4M2]
    have hw_le : w ≤ M - 2 := by
      have : w < M - 1 := by nlinarith only [h4_z0, hM_ge8]
      omega
    have hpow_ge : 2 ≤ 2 ^ m := by
      have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm_ge3; omega
    have hcast : (distH ε f₂ : ℤ) ≤ ((2 ^ m - 2 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hpow_ge]; simp [M] at hw_le ⊢; omega
    exact_mod_cast hcast
  exact forbidden_bent_window hm_ge3 hε_bent hw_lo hw_hi hWf₂_bd

/-- **Theorem 3 (Universal Even-Weight Walsh Spectrum Dichotomy for All `2n ≥ 8`)**:
    For every `n ≥ 4` and every even-weight Boolean function `g : Vec (2 * n) → ZMod 2`
    with `‖W g‖_∞ ≤ 2^n + 4`: if there exists ANY frequency `ω₀` with `|W g ω₀| ≤ 4`,
    then `W g ω ≡ 4 [ZMOD 8]` for **every** `ω : Vec (2 * n)`.
    In particular, no balanced function can have `‖W g‖_∞ ≤ 2^n + 4` (recovering Paper 3),
    and Subcase Ia of `E_{2n-3}` is completely empty for every `n ≥ 7`. -/
theorem even_weight_walsh_dichotomy {n : ℕ} (hn : 4 ≤ n)
    (g : Vec (2 * n) → ZMod 2) (heven : Even (wt g))
    (hW : ∀ ω : Vec (2 * n), |W g ω| ≤ (2 : ℤ) ^ n + 4)
    (hsmall : ∃ ω₀ : Vec (2 * n), |W g ω₀| ≤ 4) :
    ∀ ω : Vec (2 * n), (8 : ℤ) ∣ (W g ω - 4) := by
  have h4dvd : ∀ ω : Vec (2 * n), (4 : ℤ) ∣ W g ω := four_dvd_W_of_even_wt (by omega) g heven
  rcases hsmall with ⟨ω₀, hω₀_le⟩
  -- First rule out `W g ω₀ = 0` via Paper 3 (`balanced_nonlinearity_bound`)!
  have hω₀_ne : W g ω₀ ≠ 0 := by
    intro h0
    let g_bal : Vec (2 * n) → ZMod 2 := fun x => g x + dotProduct ω₀ x
    have hW_shift : ∀ ω : Vec (2 * n), W g_bal ω = W g (ω + ω₀) := fun ω => by
      simp only [W, walsh, g_bal]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [add_dotProduct, sgn_add, sgn_add]; ring
    have hbal : IsBalanced g_bal := by rw [IsBalanced, hW_shift, zero_add]; exact h0
    rcases balanced_nonlinearity_bound hn g_bal hbal with ⟨ω, hω⟩
    rw [hW_shift] at hω; linarith [hW (ω + ω₀)]
  have hω₀_abs4 : |W g ω₀| = 4 := by
    rcases h4dvd ω₀ with ⟨t, ht⟩
    rw [ht, abs_mul, show |(4 : ℤ)| = 4 by decide] at hω₀_le ⊢
    rw [ht] at hω₀_ne
    have : 1 ≤ |t| := by
      rcases lt_or_gt_of_ne (show t ≠ 0 by omega) with h | h
      · rw [abs_of_neg h]; omega
      · rw [abs_of_pos h]; omega
    omega
  -- `p_lin ω := ((W g ω / 4 : ℤ) : ZMod 2)` is affine linear: `p_lin ω = ω · b + c_lin`!
  let p_lin : Vec (2 * n) → ZMod 2 := fun ω => ((W g ω / 4 : ℤ) : ZMod 2)
  have hp_second : ∀ a u v : Vec (2 * n),
      p_lin a + p_lin (a + u) + p_lin (a + v) + p_lin (a + u + v) = 0 := by
    intro a u v
    have h8 := W_second_diff_mod_eight (by omega) g a u v
    have hdiv4 : ∀ ω : Vec (2 * n), 4 * (W g ω / 4) = W g ω := fun ω => Int.mul_ediv_cancel' (h4dvd ω)
    have h2dvd : (2 : ℤ) ∣ (W g a / 4 + W g (a + u) / 4 + W g (a + v) / 4 + W g (a + u + v) / 4) := by
      rcases h8 with ⟨t, ht⟩; refine ⟨t, ?_⟩
      have ha := hdiv4 a; have hu := hdiv4 (a + u); have hv := hdiv4 (a + v); have huv := hdiv4 (a + u + v)
      linarith
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2dvd
    simpa only [Int.cast_add, p_lin] using hz
  rcases affine_of_second_diff_zero p_lin hp_second with ⟨b, c_lin, hp_eq⟩
  have hpω₀ : p_lin ω₀ = 1 := by
    rcases (abs_eq (by decide : (0 : ℤ) ≤ 4)).mp hω₀_abs4 with h4 | hm4
    · simp [p_lin, h4]
    · simp [p_lin, hm4]
  by_cases hb0 : b = 0
  · -- `b = 0`: `p_lin ω = c_lin = p_lin ω₀ = 1` for ALL `ω`, i.e., `8 ∣ (W g ω - 4)` everywhere!
    have hc1 : c_lin = 1 := by
      have h0 := hp_eq ω₀; rw [hb0, dotProduct_zero, zero_add, hpω₀] at h0; exact h0.symm
    intro ω
    have hp1 : p_lin ω = 1 := by rw [hp_eq ω, hb0, dotProduct_zero, zero_add, hc1]
    have h4 := Int.mul_ediv_cancel' (h4dvd ω)
    have h2 : (2 : ℤ) ∣ (W g ω / 4 - 1) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
      rw [Int.cast_sub, Int.cast_one, show ((W g ω / 4 : ℤ) : ZMod 2) = p_lin ω from rfl, hp1, sub_self]
    rcases h2 with ⟨t, ht⟩
    exact ⟨t, by linarith⟩
  · -- `b ≠ 0` (Subcase Ia): derive `False` via `subcase_Ia_normalized_impossible`!
    exfalso
    -- Pick `ω₁` with `p_lin ω₁ = 0`!
    have hex1 : ∃ ω₁ : Vec (2 * n), p_lin ω₁ = 0 := by
      have hex_i : ∃ i : Fin (2 * n), b i ≠ 0 := by
        by_contra hall; push Not at hall; exact hb0 (funext hall)
      rcases hex_i with ⟨i, hi⟩
      have hbi : b i = 1 := by rcases zmod2_cases (b i) with h | h; exact absurd h hi; exact h
      by_cases hc : c_lin = 0
      · exact ⟨0, by rw [hp_eq 0, zero_dotProduct, hc, add_zero]⟩
      · have hc1 : c_lin = 1 := by rcases zmod2_cases c_lin with h | h; exact absurd h hc; exact h
        exact ⟨Pi.single i 1, by rw [hp_eq, single_dotProduct, one_mul, hbi, hc1]; decide⟩
    rcases hex1 with ⟨ω₁, hω₁⟩
    -- Shift `g` by `ω₁` so `p_lin' ω = ω · b` (with `p_lin' 0 = 0`, `|W g₁ (ω₀ + ω₁)| = 4`)!
    let g₁ : Vec (2 * n) → ZMod 2 := fun x => g x + dotProduct ω₁ x
    have hWg₁ : ∀ ω : Vec (2 * n), W g₁ ω = W g (ω + ω₁) := fun ω => by
      simp only [W, walsh, g₁]
      refine Finset.sum_congr rfl fun x _ => by rw [add_dotProduct, sgn_add, sgn_add]; ring
    have hp₁ : ∀ ω : Vec (2 * n), ((W g₁ ω / 4 : ℤ) : ZMod 2) = dotProduct ω b := fun ω => by
      rw [hWg₁, show ((W g (ω + ω₁) / 4 : ℤ) : ZMod 2) = p_lin (ω + ω₁) from rfl, hp_eq, add_dotProduct]
      have h1 := hp_eq ω₁; rw [hω₁] at h1
      linear_combination -h1
    let m1 := 2 * n - 1
    have hm1_eq : m1 + 1 = 2 * n := by omega
    let eFin : Vec (m1 + 1) ≃ₗ[ZMod 2] Vec (2 * n) := LinearEquiv.piCongrLeft' (ZMod 2) (fun _ => ZMod 2) (finCongr hm1_eq)
    have heFin_dot : ∀ u v : Vec (m1 + 1), dotProduct (eFin u) (eFin v) = dotProduct u v := by
      intro u v
      simp only [dotProduct, eFin, LinearEquiv.piCongrLeft'_apply]
      rw [← Equiv.sum_comp (finCongr hm1_eq)]
      refine Finset.sum_congr rfl fun i _ => by simp
    let f₀ : Vec (m1 + 1) → ZMod 2 := fun z => g₁ (eFin z)
    have hf₀_W : ∀ ω : Vec (m1 + 1), W f₀ ω = W g₁ (eFin ω) := by
      intro ω; simp only [W, walsh, f₀]
      rw [← Equiv.sum_comp eFin.toEquiv]
      refine Finset.sum_congr rfl fun z _ => by simp only [LinearEquiv.coe_toEquiv, heFin_dot]
    let b' : Vec (m1 + 1) := eFin.symm b
    have hb'_ne : b' ≠ 0 := by intro h0; exact hb0 (eFin.symm.injective (by simpa [b'] using h0))
    have hp₀ : ∀ ω : Vec (m1 + 1), ((W f₀ ω / 4 : ℤ) : ZMod 2) = dotProduct ω b' := fun ω => by
      rw [hf₀_W, hp₁, ← eFin.apply_symm_apply b, heFin_dot]
    let e_map : Vec (m1 + 1) ≃ₗ[ZMod 2] Vec (m1 + 1) := linearEquiv_map_last_to b' hb'_ne
    let f₁ : Vec (m1 + 1) → ZMod 2 := fun z => f₀ (e_map z)
    have hf₁_W : ∀ ω : Vec (m1 + 1), W f₁ ω = W f₀ ((linearEquivTranspose e_map).symm ω) := fun ω =>
      W_comp_linearEquiv f₀ e_map ω
    have hf₁_bd : ∀ ω : Vec (m1 + 1), |W f₁ ω| ≤ (2 : ℤ) ^ n + 4 := fun ω => by
      rw [hf₁_W, hf₀_W, hWg₁]; exact hW _
    have hf₁_mod8 : ∀ ω : Vec (m1 + 1), (8 : ℤ) ∣ (W f₁ ω - 4 * ((ω (Fin.last m1)).val : ℤ)) := by
      intro ω; rw [hf₁_W]
      set ω' := (linearEquivTranspose e_map).symm ω
      have h4 : (4 : ℤ) ∣ W f₀ ω' := by rw [hf₀_W, hWg₁]; exact h4dvd _
      have hdiv := Int.mul_ediv_cancel' h4
      have hp := hp₀ ω'
      have hdot_eq : dotProduct ω' b' = ω (Fin.last m1) := by
        rw [← linearEquiv_map_last_to_apply (k := m1) b' hb'_ne]
        change dotProduct ω' (e_map.toLinearMap (Pi.single (Fin.last m1) 1)) = _
        have htr := dotProduct_linearTranspose e_map.toLinearMap ω' (Pi.single (Fin.last m1) 1)
        have happ : linearTranspose e_map.toLinearMap ω' = ω := (linearEquivTranspose e_map).apply_symm_apply ω
        rw [happ] at htr; rw [← htr, dotProduct_single, mul_one]
      rw [hdot_eq] at hp
      have hdiff_mod2 : (((W f₀ ω' / 4) - ((ω (Fin.last m1)).val : ℤ) : ℤ) : ZMod 2) = 0 := by
        rw [Int.cast_sub, Int.cast_natCast, hp]
        have hval : ((ω (Fin.last m1)).val : ZMod 2) = ω (Fin.last m1) := by
          rcases zmod2_cases (ω (Fin.last m1)) with h | h <;> rw [h] <;> decide
        rw [hval, sub_self]
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hdiff_mod2 with ⟨t, ht⟩
      simp only [Nat.cast_ofNat] at ht
      exact ⟨t, by linarith⟩
    -- The frequency `ω_star := linearEquivTranspose e_map (eFin.symm (ω₀ + ω₁))` has `|W f₁ ω_star| = 4` AND `ω_star (Fin.last m1) = 1`!
    set ω_star : Vec (m1 + 1) := linearEquivTranspose e_map (eFin.symm (ω₀ + ω₁))
    have hω_star_abs4 : |W f₁ ω_star| = 4 := by
      rw [hf₁_W, (linearEquivTranspose e_map).symm_apply_apply, hf₀_W, eFin.apply_symm_apply, hWg₁,
        add_assoc, vec_add_self, add_zero]
      exact hω₀_abs4
    have hω_star_last : ω_star (Fin.last m1) = 1 := by
      have h8 := hf₁_mod8 ω_star
      rcases zmod2_cases (ω_star (Fin.last m1)) with h0 | h1
      · rw [h0, ZMod.val_zero, Nat.cast_zero, mul_zero, sub_zero] at h8
        rcases h8 with ⟨t, ht⟩; rw [ht, abs_mul, show |(8 : ℤ)| = 8 by decide] at hω_star_abs4; omega
      · exact h1
    -- Define `q : Vec (m1 + 1) → ZMod 2`, quadratic by `W_third_diff_mod_sixteen`!
    let q : Vec (m1 + 1) → ZMod 2 := fun ω => (((W f₁ ω - 4 * ((ω (Fin.last m1)).val : ℤ)) / 8 : ℤ) : ZMod 2)
    have hq_quad : IsQuadratic q := by
      intro a u₁ u₂ u₃
      have h16 := W_third_diff_mod_sixteen (by omega) f₁ a u₁ u₂ u₃
      have h4c := four_dvd_sum_zmod2_val_cube (a (Fin.last m1)) (u₁ (Fin.last m1))
        (u₂ (Fin.last m1)) (u₃ (Fin.last m1))
      have h16c : (16 : ℤ) ∣ ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
          4 * (((a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) (Fin.last m1)).val : ℤ) := by
        rcases h4c with ⟨t, ht⟩; refine ⟨t, ?_⟩
        simp only [← Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
      have h16diff : (16 : ℤ) ∣ ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
          (W f₁ (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) -
            4 * (((a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) (Fin.last m1)).val : ℤ)) := by
        simp_rw [Finset.sum_sub_distrib]; exact dvd_sub h16 h16c
      have hdiv8 : ∀ ω : Vec (m1 + 1), 8 * ((W f₁ ω - 4 * ((ω (Fin.last m1)).val : ℤ)) / 8) =
          W f₁ ω - 4 * ((ω (Fin.last m1)).val : ℤ) := fun ω => Int.mul_ediv_cancel' (hf₁_mod8 ω)
      have h2dvd : (2 : ℤ) ∣ ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
          ((W f₁ (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) -
            4 * (((a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) (Fin.last m1)).val : ℤ)) / 8) := by
        rcases h16diff with ⟨t, ht⟩; refine ⟨t, ?_⟩
        have hmul8 : 8 * ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
            ((W f₁ (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) -
              4 * (((a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) (Fin.last m1)).val : ℤ)) / 8) =
            ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
              (W f₁ (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) -
                4 * (((a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) (Fin.last m1)).val : ℤ)) := by
          simp_rw [Finset.mul_sum, hdiv8]
        linarith
      simp only [q, ← Int.cast_sum]
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast h2dvd
    let Q₀ : Vec m1 → ZMod 2 := fun a => q (snocEquiv m1 (a, 0))
    let Q₁ : Vec m1 → ZMod 2 := fun a => q (snocEquiv m1 (a, 1))
    have hQ₀_quad : IsQuadratic Q₀ :=
      isQuadratic_comp_linearMap hq_quad
        ((snocEquiv m1).toLinearMap.comp (LinearMap.inl (ZMod 2) (Vec m1) (ZMod 2)))
    let d_aff : Vec m1 → ZMod 2 := fun a => Q₀ a + Q₁ a
    have hd_aff : ∀ a u v : Vec m1, d_aff a + d_aff (a + u) + d_aff (a + v) + d_aff (a + u + v) = 0 := by
      intro a u v
      have h3 := hq_quad (snocEquiv m1 (a, 0)) (snocEquiv m1 (u, 0))
        (snocEquiv m1 (v, 0)) (snocEquiv m1 (0, 1))
      simp_rw [sum_zmod2, zero_smul, one_smul, add_zero, ← map_add] at h3
      simp only [Prod.mk_add_mk, add_zero, zero_add] at h3
      simp only [d_aff, Q₀, Q₁]; linear_combination h3
    rcases affine_of_second_diff_zero d_aff hd_aff with ⟨α, c₀, hd_eq⟩
    let shift : Vec (m1 + 1) := snocEquiv m1 (α, 0)
    let f₂ : Vec (m1 + 1) → ZMod 2 := fun z => f₁ (z + shift) + c₀
    let g₂ : Vec m1 → ZMod 2 → ZMod 2 := fun x y => f₂ (snocEquiv m1 (x, y))
    have hWg₂_eq : ∀ (a : Vec m1) (c : ZMod 2),
        (∑ x : Vec m1, (sgn (g₂ x 0) + sgn c * sgn (g₂ x 1)) * sgn (dotProduct a x)) =
          W f₂ (snocEquiv m1 (a, c)) := by
      intro a c; simp only [W, walsh]
      rw [← Equiv.sum_comp (snocEquiv m1).toEquiv]
      simp only [LinearEquiv.coe_toEquiv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [sum_zmod2]; simp only [dotProduct_snoc, mul_zero, mul_one, add_zero, sgn_add, g₂]; ring
    have hWf₂ : ∀ (a : Vec m1) (c : ZMod 2),
        W f₂ (snocEquiv m1 (a, c)) = sgn (dotProduct a α + c₀) * W f₁ (snocEquiv m1 (a, c)) := by
      intro a c; simp only [f₂, shift]
      rw [W_add_const, W_translate, dotProduct_snoc, mul_zero, add_zero, sgn_add]; ring
    have hg₂_spec : ∀ (a : Vec m1) (c : ZMod 2),
        let Wg := ∑ x : Vec m1, (sgn (g₂ x 0) + sgn c * sgn (g₂ x 1)) * sgn (dotProduct a x)
        |Wg| ≤ (2 : ℤ) ^ n + 4 ∧ (16 : ℤ) ∣ (Wg - 4 * (c.val : ℤ) - 8 * ((Q₀ a).val : ℤ)) := by
      intro a c; dsimp only; rw [hWg₂_eq, hWf₂]
      refine ⟨by rw [abs_mul, abs_sgn, one_mul]; exact hf₁_bd _, ?_⟩
      set ω := snocEquiv m1 (a, c)
      have hω_last : ω (Fin.last m1) = c := by simp [ω, snocEquiv, Fin.last]
      have h8 := Int.mul_ediv_cancel' (hf₁_mod8 ω); rw [hω_last] at h8
      set k := (W f₁ ω - 4 * (c.val : ℤ)) / 8
      have hWf₁ : W f₁ ω = 8 * k + 4 * (c.val : ℤ) := by linarith
      have hkq : (k : ZMod 2) = q ω := by simp only [q, k, hω_last]
      rw [hWf₁]
      rcases zmod2_cases c with hc | hc
      · have hkQ0 : (k : ZMod 2) = Q₀ a := by simpa [Q₀, ω, hc] using hkq
        have hk_mod : (2 : ℤ) ∣ (k - ((Q₀ a).val : ℤ)) := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
          push_cast; rw [hkQ0]; rcases zmod2_cases (Q₀ a) with hq0 | hq0 <;> rw [hq0] <;> decide
        rcases hk_mod with ⟨t, ht⟩; rw [hc, ZMod.val_zero]
        rcases zmod2_cases (dotProduct a α + c₀) with hs | hs
        · rw [hs, sgn_zero]; exact ⟨t, by simp only [Nat.cast_zero, mul_zero, add_zero, sub_zero, one_mul]; linarith⟩
        · rw [hs, sgn_one]; exact ⟨-t - ((Q₀ a).val : ℤ), by simp only [Nat.cast_zero, mul_zero, add_zero, sub_zero]; linarith⟩
      · have hkQ1 : (k : ZMod 2) = Q₁ a := by simpa [Q₁, ω, hc] using hkq
        have hda : dotProduct a α + c₀ = Q₀ a + Q₁ a := (hd_eq a).symm
        rw [hda, hc, ZMod.val_one]
        have hk_mod : (2 : ℤ) ∣ (k - ((Q₁ a).val : ℤ)) := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
          push_cast; rw [hkQ1]; rcases zmod2_cases (Q₁ a) with hq1 | hq1 <;> rw [hq1] <;> decide
        rcases hk_mod with ⟨t, ht⟩
        rcases zmod2_cases (Q₀ a) with hq0 | hq0 <;> rcases zmod2_cases (Q₁ a) with hq1 | hq1
        · rw [hq0, hq1, show (0 : ZMod 2) + 0 = 0 by decide, sgn_zero, ZMod.val_zero]
          rw [hq1, ZMod.val_zero] at ht; exact ⟨t, by simp at ht ⊢; linarith⟩
        · rw [hq0, hq1, show (0 : ZMod 2) + 1 = 1 by decide, sgn_one, ZMod.val_zero]
          rw [hq1, ZMod.val_one] at ht; exact ⟨-t - 1, by simp at ht ⊢; linarith⟩
        · rw [hq0, hq1, show (1 : ZMod 2) + 0 = 1 by decide, sgn_one, ZMod.val_one]
          rw [hq1, ZMod.val_zero] at ht; exact ⟨-t - 1, by simp at ht ⊢; linarith⟩
        · rw [hq0, hq1, show (1 : ZMod 2) + 1 = 0 by decide, sgn_zero, ZMod.val_one]
          rw [hq1, ZMod.val_one] at ht; exact ⟨t, by simp at ht ⊢; linarith⟩
    -- Check whether `∃ a₁, Q₀ a₁ = 0` or `∀ a, Q₀ a = 1`!
    by_cases hexQ0 : ∃ a₁ : Vec m1, Q₀ a₁ = 0
    · -- Shift `a ↦ a + a₁` via `g₃ x y := g₂ x y + dotProduct a₁ x` so `Q' 0 = 0`!
      rcases hexQ0 with ⟨a₁, ha₁⟩
      let g₃ : Vec m1 → ZMod 2 → ZMod 2 := fun x y => g₂ x y + dotProduct a₁ x
      let Q' : Vec m1 → ZMod 2 := fun a => Q₀ (a + a₁)
      have hQ'_quad : IsQuadratic Q' := fun a u₁ u₂ u₃ => by
        have h := hQ₀_quad (a + a₁) u₁ u₂ u₃
        have hrew : ∀ c₁ c₂ c₃ : ZMod 2, a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃ + a₁ =
            a + a₁ + c₁ • u₁ + c₂ • u₂ + c₃ • u₃ := fun _ _ _ => by abel
        simp only [Q', hrew]; exact h
      have hQ'_0 : Q' 0 = 0 := by simp [Q', ha₁]
      have hWg₃ : ∀ (a : Vec m1) (c : ZMod 2),
          (∑ x : Vec m1, (sgn (g₃ x 0) + sgn c * sgn (g₃ x 1)) * sgn (dotProduct a x)) =
          ∑ x : Vec m1, (sgn (g₂ x 0) + sgn c * sgn (g₂ x 1)) * sgn (dotProduct (a + a₁) x) := fun a c =>
        Finset.sum_congr rfl fun x _ => by simp only [g₃, add_dotProduct, sgn_add]; ring
      have hg₃_spec : ∀ (a : Vec m1) (c : ZMod 2),
          let Wg := ∑ x : Vec m1, (sgn (g₃ x 0) + sgn c * sgn (g₃ x 1)) * sgn (dotProduct a x)
          |Wg| ≤ (2 : ℤ) ^ n + 4 ∧ (16 : ℤ) ∣ (Wg - 4 * (c.val : ℤ) - 8 * ((Q' a).val : ℤ)) := fun a c => by
        dsimp only; rw [hWg₃]; exact hg₂_spec (a + a₁) c
      have ha₀ : ∃ a₀ : Vec m1,
          |∑ x : Vec m1, (sgn (g₃ x 0) + sgn (1 : ZMod 2) * sgn (g₃ x 1)) * sgn (dotProduct a₀ x)| = 4 := by
        set a_star := ((snocEquiv m1).symm ω_star).1
        have hω_star_eq : ω_star = snocEquiv m1 (a_star, 1) := by
          have h := ((snocEquiv m1).apply_symm_apply ω_star).symm
          have hc : ((snocEquiv m1).symm ω_star).2 = 1 := by
            have := hω_star_last
            conv_lhs at this => rw [h]
            simpa [snocEquiv, Fin.last] using this
          rw [← hc]; exact h
        refine ⟨a_star + a₁, ?_⟩
        rw [hWg₃, add_assoc, vec_add_self, add_zero, hWg₂_eq, hWf₂, abs_mul, abs_sgn, one_mul, ← hω_star_eq]
        exact hω_star_abs4
      exact subcase_Ia_normalized_impossible hn g₃ Q' hQ'_quad hQ'_0 hg₃_spec ha₀
    · -- `∀ a, Q₀ a = 1`: every `|A a| ≤ N - 8` and `|∑ B a| ≤ 2^{2n} = N^2`, contradicting Parseval!
      push Not at hexQ0
      have hQ1_all : ∀ a : Vec m1, Q₀ a = 1 := fun a => by
        rcases zmod2_cases (Q₀ a) with h | h
        · exact absurd h (hexQ0 a)
        · exact h
      let N : ℤ := (2 : ℤ) ^ n
      have hN_ge16 : 16 ≤ N := by
        have : (2 : ℤ) ^ 4 ≤ (2 : ℤ) ^ n := pow_le_pow_right₀ (by decide) hn; linarith
      have h16N : (16 : ℤ) ∣ N := by
        have : (2 : ℤ) ^ n = 16 * (2 : ℤ) ^ (n - 4) := by
          calc (2 : ℤ) ^ n = (2 : ℤ) ^ (4 + (n - 4)) := by rw [Nat.add_sub_of_le hn]
            _ = 16 * (2 : ℤ) ^ (n - 4) := by rw [pow_add]; norm_num
        exact ⟨(2 : ℤ) ^ (n - 4), this⟩
      set A : Vec m1 → ℤ := fun a => ∑ x : Vec m1, (sgn (g₂ x 0) + sgn (g₂ x 1)) * sgn (dotProduct a x)
      set B : Vec m1 → ℤ := fun a => ∑ x : Vec m1, (sgn (g₂ x 0) - sgn (g₂ x 1)) * sgn (dotProduct a x)
      have hA_le : ∀ a : Vec m1, (A a) ^ 2 ≤ (N - 8) ^ 2 := fun a => by
        have h := hg₂_spec a 0
        have hAe : (∑ x : Vec m1, (sgn (g₂ x 0) + sgn (0 : ZMod 2) * sgn (g₂ x 1)) * sgn (dotProduct a x)) = A a := by
          simp [A, sgn_zero]
        rw [hAe] at h; simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, sub_zero] at h
        have hbd := (bound_A_mod16 h16N h.1 h.2).2 (hQ1_all a)
        rw [← sq_abs (A a)]; nlinarith only [hbd, hN_ge16, abs_nonneg (A a)]
      have hB_le : ∀ a : Vec m1, (B a) ^ 2 ≤ N ^ 2 - 16 - 8 * B a := fun a => by
        have h := hg₂_spec a 1
        have hBe : (∑ x : Vec m1, (sgn (g₂ x 0) + sgn (1 : ZMod 2) * sgn (g₂ x 1)) * sgn (dotProduct a x)) = B a :=
          Finset.sum_congr rfl fun x _ => by rw [sgn_one]; ring
        rw [hBe] at h; simp only [ZMod.val_one, Nat.cast_one, mul_one] at h
        have hnn := nonneg_L1_term h16N h.1 h.2
        rw [hQ1_all a, sgn_one] at hnn; linarith
      have hP : (∑ a : Vec m1, (A a) ^ 2) + (∑ a : Vec m1, (B a) ^ 2) = N ^ 4 := by
        have hP2 := parseval (fun z : Vec (m1 + 1) => sgn (f₂ z))
        have hsq : ∑ z : Vec (m1 + 1), (sgn (f₂ z)) ^ 2 = (2 : ℤ) ^ (m1 + 1) := by
          simp_rw [sq, sgn_mul_self, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul,
            mul_one, Nat.cast_pow, Nat.cast_ofNat]
        rw [hsq] at hP2
        have hsplit : ∑ ω : Vec (m1 + 1), (W f₂ ω) ^ 2 = (∑ a : Vec m1, (A a) ^ 2) + (∑ a : Vec m1, (B a) ^ 2) := by
          rw [← Equiv.sum_comp (snocEquiv m1).toEquiv]
          simp only [LinearEquiv.coe_toEquiv, Fintype.sum_prod_type]
          simp_rw [sum_zmod2, Finset.sum_add_distrib, ← hWg₂_eq]
          congr 1
          · refine Finset.sum_congr rfl fun a _ => by simp [A, sgn_zero]
          · refine Finset.sum_congr rfl fun a _ => by
              have : (∑ x : Vec m1, (sgn (g₂ x 0) + sgn (1 : ZMod 2) * sgn (g₂ x 1)) * sgn (dotProduct a x)) = B a :=
                Finset.sum_congr rfl fun x _ => by rw [sgn_one]; ring
              rw [this]
        have hN4 : (2 : ℤ) ^ (m1 + 1) * (2 : ℤ) ^ (m1 + 1) = N ^ 4 := by
          simp only [N]; rw [← pow_add, ← pow_mul]; congr 1; omega
        change ∑ ω : Vec (m1 + 1), (W f₂ ω) ^ 2 = (2 : ℤ) ^ (m1 + 1) * (2 : ℤ) ^ (m1 + 1) at hP2
        rw [hsplit, hN4] at hP2; exact hP2
      have hsumB_bd : -N ^ 2 ≤ ∑ a : Vec m1, B a := by
        have hinv := walsh_walsh (fun x : Vec m1 => sgn (g₂ x 0) - sgn (g₂ x 1)) 0
        change ∑ a : Vec m1, B a * sgn (dotProduct 0 a) = (2 : ℤ) ^ m1 * (sgn (g₂ 0 0) - sgn (g₂ 0 1)) at hinv
        simp only [zero_dotProduct, sgn_zero, mul_one] at hinv
        have h2m1 : 2 * (2 : ℤ) ^ m1 = N ^ 2 := by simp only [N, m1]; rw [← pow_succ', ← pow_mul]; congr 1; omega
        have hge : -2 ≤ sgn (g₂ 0 0) - sgn (g₂ 0 1) := by
          rcases zmod2_cases (g₂ 0 0) with h0 | h0 <;> rcases zmod2_cases (g₂ 0 1) with h1 | h1 <;> simp [h0, h1, sgn]
        have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ m1 := by positivity
        nlinarith only [hinv, h2m1, hge, hpos]
      have hsumA := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hA_le a
      have hsumB := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hB_le a
      rw [Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsumA
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul,
        ← Finset.mul_sum, Nat.cast_pow, Nat.cast_ofNat] at hsumB
      have h2m1 : 2 * (2 : ℤ) ^ m1 = N ^ 2 := by simp only [N, m1]; rw [← pow_succ', ← pow_mul]; congr 1; omega
      have hN2pos : 0 < N ^ 2 := by positivity
      nlinarith only [hP, hsumA, hsumB, hsumB_bd, h2m1, hN_ge16, hN2pos]

/-- **Lemma (Subcase Ib Quadratic Structure and Rank `r ≥ 2`)**:
    For every `d ≥ 4` and every `g : Vec (2*d) → ZMod 2` with `∀ ω, 8 ∣ (W g ω - 4)`,
    `∀ ω, |W g ω| ≤ 2^d + 4`, and `W g 0 = 4`, the mod-16 function
    `Q ω := (((W g ω - 4) / 8 : ℤ) : ZMod 2)` is quadratic with `Q 0 = 0`, and its
    symplectic half-rank `r` satisfies `2 ≤ r ≤ d` (`r = 0` and `r = 1` are impossible!). -/
theorem subcase_Ib_quadratic_rank_ge_two {d : ℕ} (hd : 4 ≤ d)
    (g : Vec (2 * d) → ZMod 2)
    (hmod8 : ∀ ω : Vec (2 * d), (8 : ℤ) ∣ (W g ω - 4))
    (hW : ∀ ω : Vec (2 * d), |W g ω| ≤ (2 : ℤ) ^ d + 4)
    (hW0 : W g 0 = 4) :
    let Q : Vec (2 * d) → ZMod 2 := fun ω => (((W g ω - 4) / 8 : ℤ) : ZMod 2)
    IsQuadratic Q ∧ Q 0 = 0 ∧
    ∃ r : ℕ, 2 ≤ r ∧ r ≤ d ∧
      (∀ z : Vec (2 * d), |W Q z| ≤ (2 : ℤ) ^ (2 * d - r)) ∧
      (∑ z : Vec (2 * d), |W Q z| = (2 : ℤ) ^ (2 * d + r)) ∧
      (∑ ω : Vec (2 * d), sgn (Q ω) * W g ω ≥ 2 * (2 : ℤ) ^ (2 * d) + (2 : ℤ) ^ (2 * d - 3)) := by
  set Q : Vec (2 * d) → ZMod 2 := fun ω => (((W g ω - 4) / 8 : ℤ) : ZMod 2)
  have hQ0 : Q 0 = 0 := by simp [Q, hW0]
  have hQ_quad : IsQuadratic Q := by
    intro a u₁ u₂ u₃
    have h16 := W_third_diff_mod_sixteen (by omega) g a u₁ u₂ u₃
    have h16_4 : (16 : ℤ) ∣ ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2, (4 : ℤ) := by
      simp_rw [sum_zmod2]; norm_num
    have h16diff : (16 : ℤ) ∣ ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
        (W g (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) - 4) := by
      simp_rw [Finset.sum_sub_distrib]; exact dvd_sub h16 h16_4
    have hdiv8 : ∀ ω : Vec (2 * d), 8 * ((W g ω - 4) / 8) = W g ω - 4 := fun ω =>
      Int.mul_ediv_cancel' (hmod8 ω)
    have h2dvd : (2 : ℤ) ∣ ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
        ((W g (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) - 4) / 8) := by
      rcases h16diff with ⟨t, ht⟩; refine ⟨t, ?_⟩
      have hmul8 : 8 * ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
          ((W g (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) - 4) / 8) =
          ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
            (W g (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) - 4) := by
        simp_rw [Finset.mul_sum, hdiv8]
      linarith
    simp only [Q, ← Int.cast_sum]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast h2dvd
  have h16M : (16 : ℤ) ∣ (2 : ℤ) ^ d := by
    have : (2 : ℤ) ^ d = 16 * (2 : ℤ) ^ (d - 4) := by
      calc (2 : ℤ) ^ d = (2 : ℤ) ^ (4 + (d - 4)) := by rw [Nat.add_sub_of_le hd]
        _ = 16 * (2 : ℤ) ^ (d - 4) := by rw [pow_add]; norm_num
    exact ⟨(2 : ℤ) ^ (d - 4), this⟩
  have hmod16 : ∀ ω : Vec (2 * d), (16 : ℤ) ∣ (W g ω - 4 - 8 * ((Q ω).val : ℤ)) := by
    intro ω
    have h8 := Int.mul_ediv_cancel' (hmod8 ω)
    set k := (W g ω - 4) / 8
    have h2 : (2 : ℤ) ∣ (k - ((Q ω).val : ℤ)) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
      rw [Int.cast_sub, Int.cast_natCast]
      have hval : ((Q ω).val : ZMod 2) = Q ω := by rcases zmod2_cases (Q ω) with h | h <;> rw [h] <;> decide
      rw [hval]; simp [Q, k]
    rcases h2 with ⟨t, ht⟩; exact ⟨t, by linarith⟩
  -- Pointwise quadratic slack: `0 ≤ (2^d)^2 - 16 + 8*(sgn(Q ω)*W g ω) - (W g ω)^2`, and at `ω = 0` it equals `2^{2d}`!
  have hslack_nn : ∀ ω : Vec (2 * d),
      0 ≤ ((2 : ℤ) ^ d) ^ 2 - 16 + 8 * (sgn (Q ω) * W g ω) - (W g ω) ^ 2 := fun ω => by
    have h := nonneg_L1_term h16M (hW ω) (hmod16 ω)
    have hsq : (sgn (Q ω) * W g ω) ^ 2 = (W g ω) ^ 2 := by rw [mul_pow, sgn_sq, one_mul]
    linarith
  have hslack_0 : ((2 : ℤ) ^ d) ^ 2 - 16 + 8 * (sgn (Q 0) * W g 0) - (W g 0) ^ 2 = (2 : ℤ) ^ (2 * d) := by
    rw [hQ0, sgn_zero, one_mul, hW0, ← pow_mul, mul_comm d 2]; ring
  have hSy_lb : 2 * (2 : ℤ) ^ (2 * d) + (2 : ℤ) ^ (2 * d - 3) ≤ ∑ ω : Vec (2 * d), sgn (Q ω) * W g ω := by
    have hsum_sl : (2 : ℤ) ^ (2 * d) ≤
        ∑ ω : Vec (2 * d), (((2 : ℤ) ^ d) ^ 2 - 16 + 8 * (sgn (Q ω) * W g ω) - (W g ω) ^ 2) := by
      rw [← hslack_0]
      exact Finset.single_le_sum (fun ω _ => hslack_nn ω) (Finset.mem_univ 0)
    have hP : ∑ ω : Vec (2 * d), (W g ω) ^ 2 = (2 : ℤ) ^ (2 * d) * (2 : ℤ) ^ (2 * d) := by
      have h1 := parseval (fun x : Vec (2 * d) => sgn (g x))
      have hsq : ∑ x : Vec (2 * d), (sgn (g x)) ^ 2 = (2 : ℤ) ^ (2 * d) := by
        simp_rw [sq, sgn_mul_self, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul,
          mul_one, Nat.cast_pow, Nat.cast_ofNat]
      rw [hsq] at h1; exact h1
    have h2d_sq : ((2 : ℤ) ^ d) ^ 2 = (2 : ℤ) ^ (2 * d) := by rw [← pow_mul, mul_comm d 2]
    have hexp : ∑ ω : Vec (2 * d), (((2 : ℤ) ^ d) ^ 2 - 16 + 8 * (sgn (Q ω) * W g ω) - (W g ω) ^ 2) =
        8 * (∑ ω : Vec (2 * d), sgn (Q ω) * W g ω) - 16 * (2 : ℤ) ^ (2 * d) := by
      simp_rw [h2d_sq, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, card_vec, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_pow, Nat.cast_ofNat, hP]
      ring
    have h8eq : 8 * (2 : ℤ) ^ (2 * d - 3) = (2 : ℤ) ^ (2 * d) := by
      have h8 : (8 : ℤ) = (2 : ℤ) ^ 3 := by norm_num
      rw [h8, ← pow_add]; congr 1; omega
    linarith
  -- Normal form of `Q` gives `r`, `|W Q z| ≤ 2^(2d - r)`, and `∑ |W Q z| = 2^(2d + r)`!
  rcases quadratic_normal_form (2 * d) Q hQ_quad hQ0 with ⟨r, hr_le, e0, α, β, γ, hQ_eq⟩
  let adj : Vec (2 * d) →ₗ[ZMod 2] (Vec r × Vec r × Vec (2 * d - 2 * r)) :=
    { toFun := fun ω =>
        (fun i => dotProduct ω (e0 (Pi.single i 1, 0, 0)),
         fun i => dotProduct ω (e0 (0, Pi.single i 1, 0)),
         fun i => dotProduct ω (e0 (0, 0, Pi.single i 1)))
      map_add' := fun ω₁ ω₂ => by ext i <;> simp [add_dotProduct]
      map_smul' := fun c ω => by ext i <;> simp [smul_dotProduct] }
  have hadj_dot : ∀ (ω : Vec (2 * d)) (x y : Vec r) (z : Vec (2 * d - 2 * r)),
      dotProduct ω (e0 (x, y, z)) =
        dotProduct (adj ω).1 x + dotProduct (adj ω).2.1 y + dotProduct (adj ω).2.2 z := by
    intro ω x y z
    have hsplit : (x, y, z) = (x, 0, 0) + (0, y, 0) + (0, 0, z) := by ext <;> simp
    have h1 : dotProduct ω (e0 (x, 0, 0)) = dotProduct (adj ω).1 x := by
      have hsum : (x, (0 : Vec r), (0 : Vec (2 * d - 2 * r))) =
          ∑ i : Fin r, x i • (Pi.single i (1 : ZMod 2), (0 : Vec r), (0 : Vec (2 * d - 2 * r))) := by
        ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      rw [hsum, map_sum, dotProduct_sum]; simp_rw [map_smul, dotProduct_smul, smul_eq_mul]
      simp only [dotProduct, adj, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h2 : dotProduct ω (e0 (0, y, 0)) = dotProduct (adj ω).2.1 y := by
      have hsum : ((0 : Vec r), y, (0 : Vec (2 * d - 2 * r))) =
          ∑ i : Fin r, y i • ((0 : Vec r), Pi.single i (1 : ZMod 2), (0 : Vec (2 * d - 2 * r))) := by
        ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      rw [hsum, map_sum, dotProduct_sum]; simp_rw [map_smul, dotProduct_smul, smul_eq_mul]
      simp only [dotProduct, adj, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h3 : dotProduct ω (e0 (0, 0, z)) = dotProduct (adj ω).2.2 z := by
      have hsum : ((0 : Vec r), (0 : Vec r), z) =
          ∑ i : Fin (2 * d - 2 * r), z i • ((0 : Vec r), (0 : Vec r), Pi.single i (1 : ZMod 2)) := by
        ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      rw [hsum, map_sum, dotProduct_sum]; simp_rw [map_smul, dotProduct_smul, smul_eq_mul]
      simp only [dotProduct, adj, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hsplit, map_add, map_add, dotProduct_add, dotProduct_add, h1, h2, h3]
  have hadj_bij : Function.Bijective adj := by
    rw [Fintype.bijective_iff_injective_and_card]; refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]; intro ω hω; ext i
      have hdot : dotProduct ω (Pi.single i 1) = 0 := by
        rcases e0.surjective (Pi.single i 1) with ⟨⟨x, y, z⟩, hxyz⟩
        rw [← hxyz, hadj_dot, hω]; simp
      simpa [dotProduct_single] using hdot
    · simp only [Fintype.card_prod, card_vec]; rw [← pow_add, ← pow_add]; congr 1; omega
  let eAdj : Vec (2 * d) ≃ₗ[ZMod 2] (Vec r × Vec r × Vec (2 * d - 2 * r)) := LinearEquiv.ofBijective adj hadj_bij
  have hWQ_eval : ∀ ω : Vec (2 * d),
      W Q ω = (2 : ℤ) ^ r * sgn (dotProduct (α + (adj ω).1) (β + (adj ω).2.1)) *
        (if γ + (adj ω).2.2 = 0 then (2 : ℤ) ^ (2 * d - 2 * r) else 0) := by
    intro ω; simp only [W, walsh]; rw [← Equiv.sum_comp e0.toEquiv]
    simp only [LinearEquiv.coe_toEquiv, Fintype.sum_prod_type]
    have hterm : ∀ (x y : Vec r) (z : Vec (2 * d - 2 * r)),
        sgn (Q (e0 (x, y, z))) * sgn (dotProduct ω (e0 (x, y, z))) =
        sgn (dotProduct x y + dotProduct (α + (adj ω).1) x + dotProduct (β + (adj ω).2.1) y) *
          sgn (dotProduct (γ + (adj ω).2.2) z) := fun x y z => by
      rw [hQ_eq, hadj_dot, ← sgn_add, ← sgn_add]; congr 1; simp only [add_dotProduct]; ring
    simp_rw [hterm]
    have hfac :
        (∑ x : Vec r, ∑ y : Vec r, ∑ z : Vec (2 * d - 2 * r),
          sgn (dotProduct x y + dotProduct (α + (adj ω).1) x + dotProduct (β + (adj ω).2.1) y) *
            sgn (dotProduct (γ + (adj ω).2.2) z)) =
        (∑ x : Vec r, ∑ y : Vec r,
          sgn (dotProduct x y + dotProduct (α + (adj ω).1) x + dotProduct (β + (adj ω).2.1) y)) *
        (∑ z : Vec (2 * d - 2 * r), sgn (dotProduct (γ + (adj ω).2.2) z)) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hfac, sum_sgn_hyperbolic, sum_sgn_dotProduct_right]
  have hWQ_bd : ∀ z : Vec (2 * d), |W Q z| ≤ (2 : ℤ) ^ (2 * d - r) := fun z => by
    rw [hWQ_eval z]; split_ifs
    · rw [abs_mul, abs_mul, abs_sgn, mul_one, abs_of_nonneg (by positivity),
        abs_of_nonneg (by positivity), ← pow_add, show r + (2 * d - 2 * r) = 2 * d - r by omega]
    · rw [mul_zero, abs_zero]; positivity
  have hWQ_L1 : ∑ z : Vec (2 * d), |W Q z| = (2 : ℤ) ^ (2 * d + r) := by
    have hrew : ∀ z : Vec (2 * d), |W Q z| = if γ + (adj z).2.2 = 0 then (2 : ℤ) ^ (2 * d - r) else 0 := fun z => by
      rw [hWQ_eval z]; split_ifs
      · rw [abs_mul, abs_mul, abs_sgn, mul_one, abs_of_nonneg (by positivity),
          abs_of_nonneg (by positivity), ← pow_add, show r + (2 * d - 2 * r) = 2 * d - r by omega]
      · simp
    simp_rw [hrew]; rw [← Equiv.sum_comp eAdj.symm.toEquiv]
    have hsimp : ∀ p : Vec r × Vec r × Vec (2 * d - 2 * r),
        (if γ + (adj (eAdj.symm p)).2.2 = 0 then (2 : ℤ) ^ (2 * d - r) else 0) =
          if p.2.2 = γ then (2 : ℤ) ^ (2 * d - r) else 0 := fun p => by
      have happ : adj (eAdj.symm p) = p := eAdj.apply_symm_apply p; rw [happ]
      have hiff : (γ + p.2.2 = 0) ↔ (p.2.2 = γ) := by
        constructor
        · intro h; have := congrArg (γ + ·) h; simpa [← add_assoc, vec_add_self] using this
        · intro h; rw [h, vec_add_self]
      by_cases hp : p.2.2 = γ
      · rw [if_pos (hiff.mpr hp), if_pos hp]
      · rw [if_neg (mt hiff.mp hp), if_neg hp]
    simp_rw [LinearEquiv.coe_toEquiv, hsimp, Fintype.sum_prod_type, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, card_vec,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hSy_ub : ∑ ω : Vec (2 * d), sgn (Q ω) * W g ω ≤ (2 : ℤ) ^ (2 * d + r) := by
    have hinner : ∑ ω : Vec (2 * d), sgn (Q ω) * W g ω = ∑ z : Vec (2 * d), W Q z * sgn (g z) := by
      change ∑ ω : Vec (2 * d), sgn (Q ω) * walsh (fun z => sgn (g z)) ω = _
      rw [walsh_inner]; rfl
    rw [hinner, ← hWQ_L1]
    refine Finset.sum_le_sum fun z _ => ?_
    rcases zmod2_cases (g z) with hg | hg
    · rw [hg, sgn_zero, mul_one]; exact le_abs_self _
    · rw [hg, sgn_one, mul_neg_one]; exact neg_le_abs _
  have hr_ge2 : 2 ≤ r := by
    by_contra hlt
    have hr_le1 : r ≤ 1 := by omega
    have hpow : (2 : ℤ) ^ (2 * d + r) ≤ 2 * (2 : ℤ) ^ (2 * d) := by
      have h1 : (2 : ℤ) ^ (2 * d + r) ≤ (2 : ℤ) ^ (2 * d + 1) := pow_le_pow_right₀ (by decide) (by omega)
      rw [pow_succ] at h1; linarith
    have hpos : (0 : ℤ) < (2 : ℤ) ^ (2 * d - 3) := by positivity
    linarith
  exact ⟨hQ_quad, hQ0, r, hr_ge2, by omega, hWQ_bd, hWQ_L1, hSy_lb⟩

end HypercubeUncertainty2
