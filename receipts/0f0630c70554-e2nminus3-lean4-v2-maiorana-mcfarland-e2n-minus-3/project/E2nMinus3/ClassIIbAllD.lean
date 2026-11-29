import E2nMinus3.BesselDeficit
import E9Elimination.SubcaseIbAndOdd

/-!
# Complete Real-Valued Elimination of Class `IIb` Across ALL `d ≥ 4` (`2n ≥ 14`)

Proves the complete unconditional real-valued elimination of odd-weight Class `IIb` sign patterns
(`g' := g ⊕ δ_{x₀}` satisfies `∀ ω, 8 ∣ (W g' ω - 4)`, `|W g' 0| = 4`, `‖W g'‖_∞ ≤ 2^d + 4`)
for EVERY `d ≥ 4`:
1. **`e2n_minus_3_class_IIb_r_ge_3`**: Uniform convex tangent-plane 2-tier Bessel proof (`t₂ = 1/4, c₀ = 0`)
   eliminating ALL `d ≥ 4` and ALL quadratic half-ranks `r ≥ 3` in ONE single theorem!
2. **`e2n_minus_3_class_IIb_d4_r2`**: Exact elimination of `(d = 4, r = 2)`:
   - `S_y ≤ 832`: via `subcase_Ib_quadratic_dual_l1` + `single_flip_dual_transfer` (deficit `≥ 461 > 448`).
   - `S_y > 832` (`m_+ ≥ 118`): exact 2-tier Bessel with `(t₂ = 1/3, c₀ = 1/2)` (`σ = +1`, `m₆ ≥ 41`)
     or `(t₂ = 1/3, c₀ = 1)` (`σ = -1`, `m₆ ≥ 40`) via convex tangent-plane!
3. **`e2n_minus_3_class_IIb_complete`**: Unites `r ≥ 3`, `(d ≥ 5, r = 2)` (Paper 7's
   `e2n_minus_3_case_IIb_elimination`), and `(d = 4, r = 2)` for ALL `d ≥ 4` over `ℝ`!
-/

open Finset BigOperators E9Elimination

namespace E2nMinus3

/-! ### Shared Peak-Split Counting Lemmas for Normalized Class `IIb` -/

/-- Exact peak-split counting bounds for normalized Class `IIb`:
    Given `d ≥ 4`, `g' = g ⊕ δ_0` with `W g' 0 = 4`, `∀ ω, 8 ∣ (W g' ω - 4)`, `∀ ω, |W g' ω| ≤ M + 4`,
    `W g ω = W g' ω - 2 * sgn σ` (fixed `σ : ZMod 2`), and `Q ω := ((W g' ω - 4)/8 : ZMod 2)`
    of half-rank `r ≥ 2` (`|W Q 0| ≤ N / 2^r`):
    partition `S_+ = {ω : sgn (Q ω) * W g' ω = M + 4}` into
      `S₆ := S_+.filter (fun ω => sgn (Q ω) = -sgn σ)` (where `sgn (Q ω) * W g ω = M + 6`) and
      `S₂ := S_+.filter (fun ω => sgn (Q ω) = sgn σ)`  (where `sgn (Q ω) * W g ω = M + 2`).
    Then:
    1. `S₆` and `S₂` are disjoint, `0 ∉ S₆`, `0 ∉ S₂`, `S₆ ∪ S₂ = S_+`,
    2. `2 * M * S₂.card ≤ (M - 4) * E₂.card + (S_y + N) / 2` (and if `σ = 0`, an extra `-16` at `d = 4`!),
    3. `E₂.card ≤ N / 2 + N / (2 * 2^r)`,
    4. `16 * (M - 2) * N ≤ 32 * M * (S₆.card + S₂.card)`, and
    5. When `r ≥ 3`: `(7 * M - 20) * N ≤ 32 * M * S₆.card` (completely independent of `S_y`!). -/
private lemma class_IIb_peak_split_bounds {d : ℕ} (hd : 4 ≤ d)
    (g g' Q : Vec (2 * d) → ZMod 2) (σ : ZMod 2)
    (hg'_eq : g' = fun z => g z + if z = 0 then 1 else 0)
    (hQ_eq : Q = fun ω => (((W g' ω - 4) / 8 : ℤ) : ZMod 2))
    (hWg_rel : ∀ ω : Vec (2 * d), W g ω = W g' ω - 2 * sgn σ)
    (hmod8 : ∀ ω : Vec (2 * d), (8 : ℤ) ∣ (W g' ω - 4))
    (hW0 : W g' 0 = 4)
    (hW : ∀ ω : Vec (2 * d), |W g' ω| ≤ (2 : ℤ) ^ d + 4)
    (r : ℕ) (_hr2 : 2 ≤ r) (_hr_le : r ≤ d)
    (hWQ0 : |W Q 0| ≤ (2 : ℤ) ^ (2 * d - r)) :
    ∃ (Sp S6 S2 E2 : Finset (Vec (2 * d))) (Sy : ℤ),
      Sy = ∑ ω : Vec (2 * d), sgn (Q ω) * W g' ω ∧
      Disjoint S6 S2 ∧ (0 : Vec (2 * d)) ∉ S6 ∧ (0 : Vec (2 * d)) ∉ S2 ∧
      S6.card + S2.card = Sp.card ∧
      (∀ ω ∈ S6, sgn (Q ω) * W g ω = (2 : ℤ) ^ d + 6) ∧
      (∀ ω ∈ S2, sgn (Q ω) * W g ω = (2 : ℤ) ^ d + 2) ∧
      (2 * (E2.card : ℤ) ≤ (2 : ℤ) ^ (2 * d) + (2 : ℤ) ^ (2 * d - r)) ∧
      (4 * (2 : ℤ) ^ d * (S2.card : ℤ) ≤
        2 * ((2 : ℤ) ^ d - 4) * (E2.card : ℤ) + Sy + (2 : ℤ) ^ (2 * d) -
          (if σ = 0 then 2 * (2 : ℤ) ^ d else 0)) ∧
      (16 * ((2 : ℤ) ^ d - 2) * (2 : ℤ) ^ (2 * d) ≤ 32 * (2 : ℤ) ^ d * (Sp.card : ℤ)) ∧
      ((16 * (2 : ℤ) ^ d - 48) * (2 : ℤ) ^ (2 * d) + 8 * Sy ≤
        32 * (2 : ℤ) ^ d * (Sp.card : ℤ)) ∧
      (3 ≤ r → (7 * (2 : ℤ) ^ d - 20) * (2 : ℤ) ^ (2 * d) ≤ 32 * (2 : ℤ) ^ d * (S6.card : ℤ)) := by
  classical
  subst hg'_eq hQ_eq
  set g' : Vec (2 * d) → ZMod 2 := fun z => g z + if z = 0 then 1 else 0
  set Q : Vec (2 * d) → ZMod 2 := fun ω => (((W g' ω - 4) / 8 : ℤ) : ZMod 2)
  set y : Vec (2 * d) → ℤ := fun ω => sgn (Q ω) * W g' ω
  set M : ℤ := (2 : ℤ) ^ d
  set N : ℤ := (2 : ℤ) ^ (2 * d)
  set Sp : Finset (Vec (2 * d)) := Finset.univ.filter (fun ω => y ω = M + 4)
  set S6 : Finset (Vec (2 * d)) := Sp.filter (fun ω => sgn (Q ω) = -sgn σ)
  set S2 : Finset (Vec (2 * d)) := Sp.filter (fun ω => sgn (Q ω) = sgn σ)
  set E2 : Finset (Vec (2 * d)) := Finset.univ.filter (fun ω => sgn (Q ω) = sgn σ)
  have hM_ge16 : (16 : ℤ) ≤ M := by
    have : (2 : ℤ) ^ 4 ≤ (2 : ℤ) ^ d := pow_le_pow_right₀ (by decide) hd
    norm_num at this; exact this
  rcases subcase_Ib_peak_count_lb hd g' hmod8 hW with ⟨hy_bd, _, hSy_lb, hpeak⟩
  have hQ0 : Q 0 = 0 := by simp [Q, hW0]
  have h0_not_Sp : (0 : Vec (2 * d)) ∉ Sp := by
    intro h0
    have hy0 : y 0 = 4 := by simp [y, hQ0, sgn_zero, hW0]
    have hmem := (Finset.mem_filter.mp h0).2
    omega
  have hdisj : Disjoint S6 S2 := Finset.disjoint_filter.mpr fun ω _ h6 h2 => by
    have : sgn σ = -sgn σ := h2.symm.trans h6
    rcases zmod2_cases σ with rfl | rfl <;> simp [sgn_zero, sgn_one] at this
  have h0_not_S6 : (0 : Vec (2 * d)) ∉ S6 := fun h => h0_not_Sp (Finset.mem_filter.mp h).1
  have h0_not_S2 : (0 : Vec (2 * d)) ∉ S2 := fun h => h0_not_Sp (Finset.mem_filter.mp h).1
  have hcard_sum : S6.card + S2.card = Sp.card := by
    have hnot : Sp.filter (fun ω => ¬(sgn (Q ω) = sgn σ)) = S6 := by
      ext ω; simp only [S6, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rcases zmod2_cases (Q ω) with hq | hq <;> rcases zmod2_cases σ with hs | hs <;>
          simp [hq, hs, sgn_zero, sgn_one] at h2 ⊢
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rcases zmod2_cases (Q ω) with hq | hq <;> rcases zmod2_cases σ with hs | hs <;>
          simp [hq, hs, sgn_zero, sgn_one] at h2 ⊢
    rw [← hnot, add_comm]
    exact Finset.card_filter_add_card_filter_not (s := Sp) (p := fun ω => sgn (Q ω) = sgn σ)
  have hS6_val : ∀ ω ∈ S6, sgn (Q ω) * W g ω = M + 6 := fun ω hω => by
    have h1 := (Finset.mem_filter.mp hω).1
    have h2 := (Finset.mem_filter.mp hω).2
    have hy_eq : sgn (Q ω) * W g' ω = M + 4 := (Finset.mem_filter.mp h1).2
    rw [hWg_rel ω, mul_sub, hy_eq, h2]
    rcases zmod2_cases σ with rfl | rfl <;> simp [sgn_zero, sgn_one] <;> ring
  have hS2_val : ∀ ω ∈ S2, sgn (Q ω) * W g ω = M + 2 := fun ω hω => by
    have h1 := (Finset.mem_filter.mp hω).1
    have h2 := (Finset.mem_filter.mp hω).2
    have hy_eq : sgn (Q ω) * W g' ω = M + 4 := (Finset.mem_filter.mp h1).2
    rw [hWg_rel ω, mul_sub, hy_eq, h2]
    rcases zmod2_cases σ with rfl | rfl <;> simp [sgn_zero, sgn_one] <;> ring
  -- Bound `2 * E2.card ≤ N + 2^(2d - r)` from `∑_ω (1 + sgn σ * sgn (Q ω)) = N + sgn σ * W Q 0`!
  have hE2_ind : ∀ ω : Vec (2 * d), 1 + sgn σ * sgn (Q ω) = if ω ∈ E2 then (2 : ℤ) else 0 := fun ω => by
    simp only [E2, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod2_cases (Q ω) with hq | hq <;> rcases zmod2_cases σ with hs | hs <;>
      simp [hq, hs, sgn_zero, sgn_one]
  have hE2_eq : 2 * (E2.card : ℤ) = N + sgn σ * W Q 0 := by
    have hsum : ∑ ω : Vec (2 * d), (1 + sgn σ * sgn (Q ω)) = N + sgn σ * W Q 0 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul,
        mul_one, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
      have hWQ0_sum : ∑ ω : Vec (2 * d), sgn (Q ω) = W Q 0 := by
        simp [W, walsh, sgn_zero]
      rw [hWQ0_sum]
    have hlhs : ∑ ω : Vec (2 * d), (1 + sgn σ * sgn (Q ω)) = 2 * (E2.card : ℤ) := by
      simp_rw [hE2_ind, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
        Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      ring
    linarith only [hsum, hlhs]
  have hE2_ub : 2 * (E2.card : ℤ) ≤ N + (2 : ℤ) ^ (2 * d - r) := by
    have habs : sgn σ * W Q 0 ≤ (2 : ℤ) ^ (2 * d - r) := by
      calc sgn σ * W Q 0 ≤ |sgn σ * W Q 0| := le_abs_self _
        _ = |W Q 0| := by rw [abs_mul, abs_sgn, one_mul]
        _ ≤ (2 : ℤ) ^ (2 * d - r) := hWQ0
    linarith only [hE2_eq, habs]
  -- Exact sum on `E2`: `2 * ∑_{E2} y = ∑ y + sgn σ * ∑ W g' = ∑ y + sgn σ * N * sgn (g' 0) ≤ ∑ y + N`!
  have hsum_E2_ub : 2 * ∑ ω ∈ E2, y ω ≤ (∑ ω : Vec (2 * d), y ω) + N := by
    have h1 : 2 * ∑ ω ∈ E2, y ω = ∑ ω : Vec (2 * d), (1 + sgn σ * sgn (Q ω)) * y ω := by
      simp_rw [hE2_ind, ite_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
    have h2 : ∑ ω : Vec (2 * d), (1 + sgn σ * sgn (Q ω)) * y ω =
        (∑ ω : Vec (2 * d), y ω) + sgn σ * (∑ ω : Vec (2 * d), W g' ω) := by
      have hpt : ∀ ω : Vec (2 * d), (1 + sgn σ * sgn (Q ω)) * y ω = y ω + sgn σ * W g' ω := fun ω => by
        simp only [y]
        have hsq := sgn_mul_self (Q ω)
        linear_combination sgn σ * W g' ω * hsq
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum_Wg' : ∑ ω : Vec (2 * d), W g' ω = N * sgn (g' 0) := sum_W g'
    have hbd_sgn : sgn σ * (N * sgn (g' 0)) ≤ N := by
      rcases zmod2_cases σ with hs | hs <;> rcases zmod2_cases (g' 0) with hg | hg <;>
        simp [hs, hg, sgn_zero, sgn_one] <;> positivity
    rw [hsum_Wg'] at h2
    linarith only [h1, h2, hbd_sgn]
  -- Lower bound `∑_{E2} y` via `S2 ⊆ E2`, `y = M+4` on `S2`, `y ≥ -(M-4)` on `E2 \ S2`, and `y 0 = 4` if `σ = 0`!
  have hS2_sub : S2 ⊆ E2 := fun ω hω =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω).2⟩
  have hsum_E2_lb : 2 * M * (S2.card : ℤ) - (M - 4) * (E2.card : ℤ) +
      (if σ = 0 then M else 0) ≤ ∑ ω ∈ E2, y ω := by
    have hpt : ∀ ω ∈ E2,
        -(M - 4) + (if ω ∈ S2 then 2 * M else 0) + (if σ = 0 ∧ ω = 0 then M else 0) ≤ y ω := by
      intro ω _
      by_cases hmem : ω ∈ S2
      · have hne0 : ω ≠ 0 := fun h => h0_not_S2 (h ▸ hmem)
        rw [if_pos hmem, if_neg (fun h => hne0 h.2)]
        have hy_eq : y ω = M + 4 := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2
        linarith
      · rw [if_neg hmem]
        by_cases h0 : σ = 0 ∧ ω = 0
        · rw [if_pos h0]
          have hy0 : y ω = 4 := by rw [h0.2]; simp [y, hQ0, sgn_zero, hW0]
          linarith
        · rw [if_neg h0]; linarith [(hy_bd ω).1]
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero] at hsum
    have hf1 : E2.filter (fun ω => ω ∈ S2) = S2 := by
      ext ω; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hS2_sub h, h⟩⟩
    rw [hf1, Finset.sum_const, nsmul_eq_mul] at hsum
    have hf2 : ∑ _x ∈ E2.filter (fun ω => σ = 0 ∧ ω = 0), M = if σ = 0 then M else 0 := by
      by_cases hs : σ = 0
      · rw [if_pos hs]
        have h0E2 : (0 : Vec (2 * d)) ∈ E2 := by simp [E2, hQ0, hs]
        have heq : E2.filter (fun ω => σ = 0 ∧ ω = 0) = {0} := by
          ext ω; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => h.2.2, fun h => ⟨h ▸ h0E2, hs, h⟩⟩
        rw [heq, Finset.sum_singleton]
      · rw [if_neg hs]
        have heq : E2.filter (fun ω => σ = 0 ∧ ω = 0) = ∅ := by
          ext ω; simp [hs]
        rw [heq, Finset.sum_empty]
    rw [hf2] at hsum
    linarith only [hsum]
  have hS2_ub : 4 * M * (S2.card : ℤ) ≤
      2 * (M - 4) * (E2.card : ℤ) + (∑ ω : Vec (2 * d), y ω) + N - (if σ = 0 then 2 * M else 0) := by
    by_cases hs : σ = 0
    · simp only [if_pos hs] at hsum_E2_lb ⊢; linarith only [hsum_E2_lb, hsum_E2_ub]
    · simp only [if_neg hs] at hsum_E2_lb ⊢; linarith only [hsum_E2_lb, hsum_E2_ub]
  have hSp_lb : 16 * (M - 2) * N ≤ 32 * M * (Sp.card : ℤ) := by linarith only [hpeak, hSy_lb]
  -- When `r ≥ 3`, `8 * S_y` cancels identically to give `(7 * M - 20) * N ≤ 32 * M * S6.card`!
  have hS6_lb_r3 : 3 ≤ r → (7 * M - 20) * N ≤ 32 * M * (S6.card : ℤ) := by
    intro hr3
    have hpow8 : 8 * (2 : ℤ) ^ (2 * d - r) ≤ N := by
      have h1 : (2 : ℤ) ^ (2 * d - r) ≤ (2 : ℤ) ^ (2 * d - 3) :=
        pow_le_pow_right₀ (by decide) (by omega)
      have h2 : 8 * (2 : ℤ) ^ (2 * d - 3) = N := by
        simp only [N]
        have h8 : (8 : ℤ) = (2 : ℤ) ^ 3 := by norm_num
        rw [h8, ← pow_add]; congr 1; omega
      linarith
    have h16E2 : 16 * (E2.card : ℤ) ≤ 9 * N := by linarith only [hE2_ub, hpow8]
    have hS2_32 : 32 * M * (S2.card : ℤ) ≤ 16 * (M - 4) * (E2.card : ℤ) + 8 * (∑ ω : Vec (2 * d), y ω) + 8 * N := by
      have hnn : (0 : ℤ) ≤ if σ = 0 then 2 * M else 0 := by split_ifs <;> omega
      linarith only [hS2_ub, hnn]
    have hM4_nn : (0 : ℤ) ≤ M - 4 := by omega
    have h16E2_mul : (M - 4) * (16 * (E2.card : ℤ)) ≤ (M - 4) * (9 * N) :=
      mul_le_mul_of_nonneg_left h16E2 hM4_nn
    have hcard_Z : (S6.card : ℤ) + (S2.card : ℤ) = (Sp.card : ℤ) := by exact_mod_cast hcard_sum
    have h32_split : 32 * M * (Sp.card : ℤ) = 32 * M * (S6.card : ℤ) + 32 * M * (S2.card : ℤ) := by
      rw [← hcard_Z]; ring
    linarith only [hpeak, hS2_32, h16E2_mul, h32_split]
  exact ⟨Sp, S6, S2, E2, ∑ ω : Vec (2 * d), y ω, rfl, hdisj, h0_not_S6, h0_not_S2, hcard_sum,
    hS6_val, hS2_val, hE2_ub, hS2_ub, hSp_lb, hpeak, hS6_lb_r3⟩

/-! ### Part 1: Uniform Real Elimination of ALL Class `IIb` with `r ≥ 3` Across ALL `d ≥ 4` -/

set_option maxHeartbeats 800000 in
/-- **Theorem 2A (Uniform Class `IIb` Elimination for All `d ≥ 4`, All `r ≥ 3`)**:
    Single convex tangent-plane 2-tier Bessel proof (`t₂ = 1/4, c₀ = 0`) closing EVERY dimension
    `d ≥ 4` and EVERY rank `r ≥ 3` simultaneously with zero `S_y` cutoff! -/
theorem e2n_minus_3_class_IIb_r_ge_3 {d : ℕ} (hd : 4 ≤ d)
    (g : Vec (2 * d) → ZMod 2) (σ : ZMod 2)
    (hWg_rel : ∀ ω : Vec (2 * d),
      W g ω = W (fun z => g z + if z = 0 then 1 else 0) ω - 2 * sgn σ)
    (hmod8 : ∀ ω : Vec (2 * d),
      (8 : ℤ) ∣ (W (fun z => g z + if z = 0 then 1 else 0) ω - 4))
    (hW0 : W (fun z => g z + if z = 0 then 1 else 0) 0 = 4)
    (hW : ∀ ω : Vec (2 * d),
      |W (fun z => g z + if z = 0 then 1 else 0) ω| ≤ (2 : ℤ) ^ d + 4)
    (r : ℕ) (hr3 : 3 ≤ r) (hr_le : r ≤ d)
    (hWQ0 : |W (fun ω => (((W (fun z => g z + if z = 0 then 1 else 0) ω - 4) / 8 : ℤ) : ZMod 2)) 0| ≤
      (2 : ℤ) ^ (2 * d - r))
    (w : Vec (2 * d) → ℝ) (hwP : InPolytope d 8 8 w) (hwS : HasSign g w) :
    448 < ∑ z : Vec (2 * d), ((8 : ℝ) ^ 2 - (w z) ^ 2) := by
  classical
  set g' : Vec (2 * d) → ZMod 2 := fun z => g z + if z = 0 then 1 else 0
  set Q : Vec (2 * d) → ZMod 2 := fun ω => (((W g' ω - 4) / 8 : ℤ) : ZMod 2)
  set y : Vec (2 * d) → ℤ := fun ω => sgn (Q ω) * W g' ω
  set M : ℝ := (2 : ℝ) ^ d
  set N : ℝ := (2 : ℝ) ^ (2 * d)
  have hM_ge16 : (16 : ℝ) ≤ M := by
    have : (2 : ℝ) ^ 4 ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
    norm_num at this; exact this
  have hN_eq : N = M ^ 2 := by simp only [N, M]; rw [pow_mul']
  have hM_pos : 0 < M := by positivity
  have hN_pos : 0 < N := by positivity
  rcases class_IIb_peak_split_bounds hd g g' Q σ rfl rfl hWg_rel hmod8 hW0 hW r (by omega) hr_le hWQ0 with
    ⟨Sp, S6, S2, _, _, _, hdisj, h0_not_S6, h0_not_S2, hcard_sum, hS6_val, hS2_val, _, _, hSp_lb, _, hS6_lb_fn⟩
  have hS6_lb := hS6_lb_fn hr3
  -- Densities `x := S6.card / N`, `yv := S2.card / N`!
  set x : ℝ := (S6.card : ℝ) / N
  set yv : ℝ := (S2.card : ℝ) / N
  have hx_nn : 0 ≤ x := by positivity
  have hyv_nn : 0 ≤ yv := by positivity
  set x₀ : ℝ := (7 * M - 20) / (32 * M)
  set y₀ : ℝ := (9 * M - 12) / (32 * M)
  have hx_ge : x₀ ≤ x := by
    have hR : (7 * M - 20) * N ≤ 32 * M * (S6.card : ℝ) := by
      have := (by exact_mod_cast hS6_lb :
        (((7 * (2 : ℤ) ^ d - 20) * (2 : ℤ) ^ (2 * d) : ℤ) : ℝ) ≤
        ((32 * (2 : ℤ) ^ d * (S6.card : ℤ) : ℤ) : ℝ))
      simpa [M, N] using this
    rw [div_le_div_iff₀ (by positivity) hN_pos]; nlinarith only [hR]
  have hxy_ge : x₀ + y₀ ≤ x + yv := by
    have hR : 16 * (M - 2) * N ≤ 32 * M * ((S6.card : ℝ) + (S2.card : ℝ)) := by
      have hcardR : (Sp.card : ℝ) = (S6.card : ℝ) + (S2.card : ℝ) := by exact_mod_cast hcard_sum.symm
      have hSpR : 16 * (M - 2) * N ≤ 32 * M * (Sp.card : ℝ) := by
        have := (by exact_mod_cast hSp_lb :
          ((16 * ((2 : ℤ) ^ d - 2) * (2 : ℤ) ^ (2 * d) : ℤ) : ℝ) ≤
          ((32 * (2 : ℤ) ^ d * (Sp.card : ℤ) : ℤ) : ℝ))
        simpa [M, N] using this
      rw [hcardR] at hSpR; exact hSpR
    have hsum0 : x₀ + y₀ = (16 * (M - 2)) / (32 * M) := by simp only [x₀, y₀]; ring
    have hsum1 : x + yv = ((S6.card : ℝ) + (S2.card : ℝ)) / N := by simp only [x, yv]; ring
    rw [hsum0, hsum1, div_le_div_iff₀ (by positivity) hN_pos]
    linarith only [hR]
  -- Define 2-tier Fourier profile `Hhat ω := sgnR (Q ω)` on `S6`, `(1/4) * sgnR (Q ω)` on `S2`, `0` elsewhere!
  let Hhat : Vec (2 * d) → ℝ := fun ω =>
    if ω ∈ S6 then sgnR (Q ω) else if ω ∈ S2 then (1 / 4 : ℝ) * sgnR (Q ω) else 0
  have hμ₁_eq : (∑ ω : Vec (2 * d), Hhat ω * (W g ω : ℝ)) / N =
      x * (M + 6) + (1 / 4 : ℝ) * yv * (M + 2) := by
    have hpt : ∀ ω : Vec (2 * d), Hhat ω * (W g ω : ℝ) =
        (if ω ∈ S6 then M + 6 else 0) + (if ω ∈ S2 then (1 / 4 : ℝ) * (M + 2) else 0) := fun ω => by
      simp only [Hhat]
      by_cases h6 : ω ∈ S6
      · have hn2 : ω ∉ S2 := Finset.disjoint_left.mp hdisj h6
        rw [if_pos h6, if_pos h6, if_neg hn2, add_zero]
        have hv := hS6_val ω h6
        have hC : ((sgn (Q ω) * W g ω : ℤ) : ℝ) = (((2 : ℤ) ^ d + 6 : ℤ) : ℝ) := by exact_mod_cast hv
        simpa [M, sgnR] using hC
      · by_cases h2 : ω ∈ S2
        · rw [if_neg h6, if_pos h2, if_neg h6, if_pos h2, zero_add]
          have hv := hS2_val ω h2
          have hC : ((sgn (Q ω) * W g ω : ℤ) : ℝ) = (((2 : ℤ) ^ d + 2 : ℤ) : ℝ) := by exact_mod_cast hv
          have hR : sgnR (Q ω) * (W g ω : ℝ) = M + 2 := by simpa [M, sgnR] using hC
          linarith [show (1 / 4 : ℝ) * sgnR (Q ω) * (W g ω : ℝ) = (1 / 4 : ℝ) * (sgnR (Q ω) * (W g ω : ℝ)) by ring]
        · simp [h6, h2]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    simp only [x, yv]; ring
  have hμ₂_eq : (∑ ω : Vec (2 * d), (Hhat ω) ^ 2) / N = x + (1 / 16 : ℝ) * yv := by
    have hpt : ∀ ω : Vec (2 * d), (Hhat ω) ^ 2 =
        (if ω ∈ S6 then (1 : ℝ) else 0) + (if ω ∈ S2 then (1 / 16 : ℝ) else 0) := fun ω => by
      simp only [Hhat]
      by_cases h6 : ω ∈ S6
      · have hn2 : ω ∉ S2 := Finset.disjoint_left.mp hdisj h6
        rw [if_pos h6, if_pos h6, if_neg hn2, add_zero, sgnR_sq]
      · by_cases h2 : ω ∈ S2
        · rw [if_neg h6, if_pos h2, if_neg h6, if_pos h2, zero_add, mul_pow, sgnR_sq]; norm_num
        · simp [h6, h2]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    simp only [x, yv]; ring
  have hLH_eq : ∑ ω ∈ Finset.univ.erase (0 : Vec (2 * d)), |Hhat ω| =
      (S6.card : ℝ) + (1 / 4 : ℝ) * (S2.card : ℝ) := by
    have hpt : ∀ ω ∈ Finset.univ.erase (0 : Vec (2 * d)), |Hhat ω| =
        (if ω ∈ S6 then (1 : ℝ) else 0) + (if ω ∈ S2 then (1 / 4 : ℝ) else 0) := fun ω _ => by
      simp only [Hhat]
      by_cases h6 : ω ∈ S6
      · have hn2 : ω ∉ S2 := Finset.disjoint_left.mp hdisj h6
        rw [if_pos h6, if_pos h6, if_neg hn2, add_zero, abs_sgnR]
      · by_cases h2 : ω ∈ S2
        · rw [if_neg h6, if_pos h2, if_neg h6, if_pos h2, zero_add, abs_mul, abs_sgnR]; norm_num
        · simp [h6, h2]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hf6 : (Finset.univ.erase (0 : Vec (2 * d))).filter (fun ω => ω ∈ S6) = S6 := by
      ext ω; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => h.2, fun h => ⟨fun h0 => h0_not_S6 (h0 ▸ h), h⟩⟩
    have hf2 : (Finset.univ.erase (0 : Vec (2 * d))).filter (fun ω => ω ∈ S2) = S2 := by
      ext ω; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => h.2, fun h => ⟨fun h0 => h0_not_S2 (h0 ▸ h), h⟩⟩
    rw [hf6, hf2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
  -- Define linear coefficients `a, b, p, q` for the tangent-plane proof!
  set a : ℝ := (40 * M ^ 2 - 56 * M - 336) / M ^ 2
  set b : ℝ := (2 * M ^ 2 - 14 * M - 28) / M ^ 2
  set p : ℝ := (M + 6) / M
  set q : ℝ := (M + 2) / (4 * M)
  have ha_pos : 0 < a := div_pos (by nlinarith only [hM_ge16]) (by positivity)
  have hb_pos : 0 < b := div_pos (by nlinarith only [hM_ge16]) (by positivity)
  have hlin_form :
      8 * (x * (M + 6) + (1 / 4 : ℝ) * yv * (M + 2)) -
        (8 * M + 8) / N * ((S6.card : ℝ) + (1 / 4 : ℝ) * (S2.card : ℝ)) -
        56 * (x * (M + 6) + (1 / 4 : ℝ) * yv * (M + 2)) / N = a * x + b * yv := by
    simp only [a, b, x, yv]; rw [hN_eq]; field_simp; ring
  have hm1_form : (x * (M + 6) + (1 / 4 : ℝ) * yv * (M + 2)) ^ 2 / N = (p * x + q * yv) ^ 2 := by
    simp only [p, q]; rw [hN_eq]; field_simp
  apply bessel_l2_deficit_simple hd g w hwP hwS Hhat
  · rw [show (2 : ℝ) ^ (2 * d) = N from rfl, hμ₁_eq]; positivity
  · rw [show (2 : ℝ) ^ (2 * d) = N from rfl, show (2 : ℝ) ^ d = M from rfl, hμ₁_eq, hLH_eq, hlin_form]
    nlinarith only [ha_pos, hb_pos, hx_nn, hyv_nn]
  · rw [show (2 : ℝ) ^ (2 * d) = N from rfl, show (2 : ℝ) ^ d = M from rfl, hμ₁_eq, hμ₂_eq, hLH_eq,
      hlin_form, hm1_form]
    -- Convexity tangent-plane identity at `(x₀, y₀)`:
    -- `F(x, yv) - [F₀ + gx₀*(x - x₀) + gy₀*(yv - y₀)] = (a*(x-x₀)+b*(yv-y₀))² + 448*(p*(x-x₀)+q*(yv-y₀))² ≥ 0`!
    set lin₀ : ℝ := a * x₀ + b * y₀
    set m1₀ : ℝ := p * x₀ + q * y₀
    set F₀ : ℝ := lin₀ ^ 2 + 448 * m1₀ ^ 2 - 448 * (x₀ + (1 / 16 : ℝ) * y₀)
    set gx₀ : ℝ := 2 * a * lin₀ + 896 * p * m1₀ - 448
    set gy₀ : ℝ := 2 * b * lin₀ + 896 * q * m1₀ - 28
    have hconv : ((a * x + b * yv) ^ 2 - 448 * (x + (1 / 16 : ℝ) * yv - (p * x + q * yv) ^ 2)) -
        (F₀ + (gx₀ - gy₀) * (x - x₀) + gy₀ * ((x + yv) - (x₀ + y₀))) =
        (a * (x - x₀) + b * (yv - y₀)) ^ 2 + 448 * (p * (x - x₀) + q * (yv - y₀)) ^ 2 := by
      simp only [F₀, gx₀, gy₀, lin₀, m1₀]; ring
    have hsq_nn : 0 ≤ (a * (x - x₀) + b * (yv - y₀)) ^ 2 + 448 * (p * (x - x₀) + q * (yv - y₀)) ^ 2 := by
      positivity
    -- All-positive polynomial certificates in `t := M - 16 ≥ 0` for `F₀ > 0`, `gy₀ > 0`, `gx₀ - gy₀ > 0`!
    set t : ℝ := M - 16
    have ht : 0 ≤ t := by linarith only [hM_ge16]
    have hM_t : M = 16 + t := by linarith
    set An : ℝ := (7 * M - 20) * (40 * M ^ 2 - 56 * M - 336) + (9 * M - 12) * (2 * M ^ 2 - 14 * M - 28)
    set Bn : ℝ := 4 * (7 * M - 20) * (M + 6) + (9 * M - 12) * (M + 2)
    have hF₀_pos : 0 < F₀ := by
      have hden : (0 : ℝ) < (32 * M ^ 3) ^ 2 := by positivity
      have heq : F₀ = (An ^ 2 + 28 * M ^ 2 * Bn ^ 2 - 896 * M ^ 5 * (121 * M - 332)) / (32 * M ^ 3) ^ 2 := by
        simp only [F₀, lin₀, m1₀, a, b, p, q, x₀, y₀, An, Bn]; field_simp; ring
      have hpoly : An ^ 2 + 28 * M ^ 2 * Bn ^ 2 - 896 * M ^ 5 * (121 * M - 332) =
          23931844864 + 24147949952 * t + 6375033680 * t ^ 2 + 765255216 * t ^ 3 +
          47497188 * t ^ 4 + 1489528 * t ^ 5 + 18720 * t ^ 6 := by
        simp only [An, Bn, hM_t]; ring
      rw [heq, hpoly]; positivity
    have hgy₀_pos : 0 < gy₀ := by
      have hden : (0 : ℝ) < 32 * M ^ 5 := by positivity
      have heq : gy₀ = (2 * (2 * M ^ 2 - 14 * M - 28) * An + 56 * M ^ 2 * (M + 2) * Bn - 896 * M ^ 5) /
          (32 * M ^ 5) := by
        simp only [gy₀, lin₀, m1₀, a, b, p, q, x₀, y₀, An, Bn]; field_simp; ring
      have hpoly : 2 * (2 * M ^ 2 - 14 * M - 28) * An + 56 * M ^ 2 * (M + 2) * Bn - 896 * M ^ 5 =
          2211543680 + 706395168 * t + 90366656 * t ^ 2 + 5784552 * t ^ 3 +
          185136 * t ^ 4 + 2368 * t ^ 5 := by
        simp only [An, Bn, hM_t]; ring
      rw [heq, hpoly]; positivity
    have hgxy_pos : 0 < gx₀ - gy₀ := by
      have hden : (0 : ℝ) < 32 * M ^ 5 := by positivity
      have heq : gx₀ - gy₀ = (2 * (38 * M ^ 2 - 42 * M - 308) * An + 56 * M ^ 2 * (3 * M + 22) * Bn -
          13440 * M ^ 5) / (32 * M ^ 5) := by
        simp only [gx₀, gy₀, lin₀, m1₀, a, b, p, q, x₀, y₀, An, Bn]; field_simp; ring
      have hpoly : 2 * (38 * M ^ 2 - 42 * M - 308) * An + 56 * M ^ 2 * (3 * M + 22) * Bn - 13440 * M ^ 5 =
          11516027776 + 3898753888 * t + 525077696 * t ^ 2 + 35144248 * t ^ 3 +
          1168272 * t ^ 4 + 15424 * t ^ 5 := by
        simp only [An, Bn, hM_t]; ring
      rw [heq, hpoly]; positivity
    have ht1 : 0 ≤ (gx₀ - gy₀) * (x - x₀) := mul_nonneg (le_of_lt hgxy_pos) (by linarith only [hx_ge])
    have ht2 : 0 ≤ gy₀ * ((x + yv) - (x₀ + y₀)) := mul_nonneg (le_of_lt hgy₀_pos) (by linarith only [hxy_ge])
    linarith only [hconv, hsq_nn, hF₀_pos, ht1, ht2]

/-! ### Part 2: Exact Real Elimination of `(d = 4, r = 2)` Class `IIb` -/

set_option maxHeartbeats 800000 in
/-- **Theorem 2B (Exact Real Elimination of `(d = 4, r = 2)` Class `IIb`)**:
    - For `S_y ≤ 832`: `subcase_Ib_quadratic_dual_l1` + `single_flip_dual_transfer` gives deficit `≥ 461 > 448`.
    - For `S_y > 832` (`m_+ ≥ 118`): exact 2-tier Bessel with `(t₂ = 1/3, c₀ = 1/2)` (`σ = 0`, `m₆ ≥ 41`)
      or `(t₂ = 1/3, c₀ = 1)` (`σ = 1`, `m₆ ≥ 40`) via convex tangent-plane! -/
theorem e2n_minus_3_class_IIb_d4_r2
    (g : Vec 8 → ZMod 2) (σ : ZMod 2)
    (hWg_rel : ∀ ω : Vec 8,
      W g ω = W (fun z => g z + if z = 0 then 1 else 0) ω - 2 * sgn σ)
    (hmod8 : ∀ ω : Vec 8,
      (8 : ℤ) ∣ (W (fun z => g z + if z = 0 then 1 else 0) ω - 4))
    (hW0 : W (fun z => g z + if z = 0 then 1 else 0) 0 = 4)
    (hW : ∀ ω : Vec 8,
      |W (fun z => g z + if z = 0 then 1 else 0) ω| ≤ 20)
    (hWQ_bd : ∀ z : Vec 8,
      |W (fun ω => (((W (fun z => g z + if z = 0 then 1 else 0) ω - 4) / 8 : ℤ) : ZMod 2)) z| ≤ 64)
    (w : Vec 8 → ℝ) (hwP : InPolytope 4 8 8 w) (hwS : HasSign g w) :
    448 < ∑ z : Vec 8, ((8 : ℝ) ^ 2 - (w z) ^ 2) := by
  classical
  set g' : Vec 8 → ZMod 2 := fun z => g z + if z = 0 then 1 else 0
  set Q : Vec 8 → ZMod 2 := fun ω => (((W g' ω - 4) / 8 : ℤ) : ZMod 2)
  set y : Vec 8 → ℤ := fun ω => sgn (Q ω) * W g' ω
  set Sy : ℤ := ∑ ω : Vec 8, y ω
  have hW' : ∀ ω : Vec 8, |W g' ω| ≤ (2 : ℤ) ^ 4 + 4 := fun ω => by simpa using hW ω
  by_cases hSy_le : Sy ≤ 832
  · -- Branch 1 (`S_y ≤ 832`): bounded dual `H z := (1/4) * (sgnR (g' z) + (12/256) * W Q z)` + single-flip transfer!
    let H : Vec 8 → ℝ := fun z => (1 / 4 : ℝ) * (sgnR (g' z) + (12 / 256 : ℝ) * (W Q z : ℝ))
    have hH_bd : ∀ z : Vec 8, |H z| ≤ 1 := fun z => by
      have hWQ : |(W Q z : ℝ)| ≤ 64 := by exact_mod_cast hWQ_bd z
      have htri := abs_add_le (sgnR (g' z)) ((12 / 256 : ℝ) * (W Q z : ℝ))
      rw [abs_sgnR, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12 / 256)] at htri
      simp only [H, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      linarith
    have hwalsh_H : ∀ ω : Vec 8, walshR H ω = (1 / 4 : ℝ) * sgnR (Q ω) * ((y ω : ℝ) + 12) := fun ω => by
      have hWQ_inv : walshR (fun z : Vec 8 => (W Q z : ℝ)) ω = 256 * sgnR (Q ω) := by
        have h1 : (fun z : Vec 8 => (W Q z : ℝ)) = walshR (fun t : Vec 8 => sgnR (Q t)) :=
          funext fun z => (walshR_sgn Q z).symm
        rw [h1, walshR_walshR]; norm_num
      have h1 : walshR H ω = (1 / 4 : ℝ) * (walshR (fun z => sgnR (g' z)) ω +
          (12 / 256 : ℝ) * walshR (fun z => (W Q z : ℝ)) ω) := by
        simp only [H, walshR, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ => by ring
      rw [h1, walshR_sgn, hWQ_inv]
      have hyR : (y ω : ℝ) = sgnR (Q ω) * (W g' ω : ℝ) := by simp [y, sgnR]
      rw [hyR]
      have hsq := sgnR_mul_self (Q ω)
      linear_combination -(1 / 4 : ℝ) * (W g' ω : ℝ) * hsq
    rcases subcase_Ib_peak_count_lb (d := 4) (by omega) g' hmod8 hW' with ⟨hy_bd, _, _, _⟩
    have hy_nn : ∀ ω : Vec 8, 0 ≤ (y ω : ℝ) + 12 := fun ω => by
      have h1 : (-12 : ℤ) ≤ y ω := by simpa using (hy_bd ω).1
      have hR : (-12 : ℝ) ≤ (y ω : ℝ) := by exact_mod_cast h1
      linarith
    have hsum_hW : ∑ ω : Vec 8, walshR H ω * (W g' ω : ℝ) = (1 / 4 : ℝ) * (65536 + 12 * (Sy : ℝ)) := by
      have hpt : ∀ ω : Vec 8, walshR H ω * (W g' ω : ℝ) =
          (1 / 4 : ℝ) * ((W g' ω : ℝ) ^ 2 + 12 * (y ω : ℝ)) := fun ω => by
        rw [hwalsh_H ω]
        have hyR : (y ω : ℝ) = sgnR (Q ω) * (W g' ω : ℝ) := by simp [y, sgnR]
        rw [hyR]; have hsq := sgnR_mul_self (Q ω)
        linear_combination (1 / 4 : ℝ) * (W g' ω : ℝ) ^ 2 * hsq
      simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hP : ∑ ω : Vec 8, (W g' ω : ℝ) ^ 2 = 65536 := by
        have hp := parseval_W g'
        have hR : ((∑ ω : Vec 8, (W g' ω) ^ 2 : ℤ) : ℝ) = (((2 : ℤ) ^ (2 * 8) : ℤ) : ℝ) := by exact_mod_cast hp
        simpa using hR
      have hSyR : ∑ ω : Vec 8, (y ω : ℝ) = (Sy : ℝ) := by simp [Sy]
      rw [hP, hSyR]
    have hsum_Habs : ∑ ω ∈ Finset.univ.erase (0 : Vec 8), |walshR H ω| =
        (1 / 4 : ℝ) * ((Sy : ℝ) + 3056) := by
      have hpt : ∀ ω : Vec 8, |walshR H ω| = (1 / 4 : ℝ) * ((y ω : ℝ) + 12) := fun ω => by
        rw [hwalsh_H ω, abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_sgnR, mul_one,
          abs_of_nonneg (hy_nn ω)]
      have htot : ∑ ω : Vec 8, |walshR H ω| = (1 / 4 : ℝ) * ((Sy : ℝ) + 3072) := by
        simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          card_vec, nsmul_eq_mul]
        have hSyR : ∑ ω : Vec 8, (y ω : ℝ) = (Sy : ℝ) := by simp [Sy]
        rw [hSyR]; norm_num
      have h0 : |walshR H 0| = 4 := by
        rw [hpt 0]; have hy0 : y 0 = 4 := by simp [y, Q, hW0, sgn_zero]
        rw [hy0]; norm_num
      have hsp := Finset.add_sum_erase Finset.univ (fun ω => |walshR H ω|) (Finset.mem_univ (0 : Vec 8))
      linarith only [hsp, htot, h0]
    have hL1_g' : ∑ z : Vec 8, |sgnR (g' z) - H z| = 256 - ((1 / 4 : ℝ) * (65536 + 12 * (Sy : ℝ))) / 256 := by
      have hpt : ∀ z : Vec 8, |sgnR (g' z) - H z| = 1 - sgnR (g' z) * H z := fun z => by
        have hbd := abs_le.mp (hH_bd z)
        rcases zmod2_cases (g' z) with hg | hg
        · rw [hg, sgnR_zero, one_mul, abs_of_nonneg (by linarith)]
        · rw [hg, sgnR_one]
          have : -1 - H z = -(1 + H z) := by ring
          rw [this, abs_neg, abs_of_nonneg (by linarith)]; ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_vec,
        nsmul_eq_mul, mul_one]
      have hpl := sum_walshR_mul H (fun z => sgnR (g' z))
      simp_rw [walshR_sgn] at hpl
      have hcomm : ∑ z : Vec 8, sgnR (g' z) * H z = ∑ z : Vec 8, H z * sgnR (g' z) :=
        Finset.sum_congr rfl fun z _ => mul_comm _ _
      rw [hcomm]; norm_num at hpl ⊢; linarith only [hpl, hsum_hW]
    have hdual := dual_l1_bound (fun z => sgnR (g z)) H w 8 ((2 : ℝ) ^ 4 * 8 + 8) (by norm_num)
      (by norm_num) hwP.1 hwP.2.1 hwP.2.2
    have hl1_eq : ∑ z : Vec 8, sgnR (g z) * w z = ∑ z : Vec 8, |w z| :=
      Finset.sum_congr rfl fun z _ => (abs_eq_sgnR_mul_of_hasSign hwS z).symm
    have htrans := single_flip_dual_transfer g 0 H
    rw [hl1_eq, hsum_Habs] at hdual
    have hl1_ub : ∑ z : Vec 8, |w z| ≤ 8 * (256 - ((1 / 4 : ℝ) * (65536 + 12 * (Sy : ℝ))) / 256 + 2) +
        (136 / 256 : ℝ) * ((1 / 4 : ℝ) * ((Sy : ℝ) + 3056)) := by
      have h1 := mul_le_mul_of_nonneg_left htrans (by norm_num : (0 : ℝ) ≤ 8)
      rw [hL1_g'] at h1; norm_num at hdual ⊢; linarith only [hdual, h1]
    have hl2 := l2_le_K_mul_l1 w 8 hwP.1
    have hsum64 : ∑ _z : Vec 8, (8 : ℝ) ^ 2 = 16384 := by
      rw [Finset.sum_const, Finset.card_univ, card_vec]; norm_num
    have hSyR : (Sy : ℝ) ≤ 832 := by exact_mod_cast hSy_le
    rw [Finset.sum_sub_distrib, hsum64]
    linarith only [hl1_ub, hl2, hSyR]
  · -- Branch 2 (`S_y > 832`): at `d = 4`, `hpeak` alone gives `Sp.card ≥ 118` and `8*S_y` cancels!
    push Not at hSy_le
    rcases class_IIb_peak_split_bounds (d := 4) (by omega) g g' Q σ rfl rfl hWg_rel hmod8 hW0 hW' 2
      (by omega) (by omega) (by simpa using hWQ_bd 0) with
      ⟨Sp, S6, S2, E2, Sy', hSy'_eq, hdisj, h0_not_S6, h0_not_S2, hcard_sum, hS6_val, hS2_val, hE2_ub, hS2_ub, _, hpeak, _⟩
    have hSy_same : Sy' = Sy := hSy'_eq
    rw [hSy_same] at hpeak hS2_ub
    -- From `hpeak`: `(256 - 48) * 256 + 8 * Sy ≤ 512 * Sp.card` ⟹ `53248 + 8 * 833 = 59912 ≤ 512 * Sp.card` ⟹ `Sp.card ≥ 118`!
    have hSp_ge118 : (118 : ℤ) ≤ (Sp.card : ℤ) := by
      norm_num at hpeak; omega
    have hE2_le160 : (E2.card : ℤ) ≤ 160 := by
      norm_num at hE2_ub; omega
    -- Combine `hpeak` and `hS2_ub` to eliminate `Sy` completely!!
    -- `hpeak`: `53248 + 8 * Sy ≤ 512 * Sp.card`
    -- `hS2_ub`: `64 * S2.card ≤ 24 * E2.card + Sy + 256 - (if σ = 0 then 32 else 0)`
    -- Multiply `hS2_ub` by `8`: `512 * S2.card ≤ 192 * E2.card + 8 * Sy + 2048 - (if σ = 0 then 256 else 0)`
    -- Subtract `hpeak` (`8 * Sy` cancels!): `512 * S2.card + 53248 ≤ 192 * 160 + 2048 + 512 * Sp.card - (if σ = 0 then 256 else 0)`
    -- `512 * S6.card ≥ 53248 - 30720 - 2048 + (if σ = 0 then 256 else 0) = 20480 + (if σ = 0 then 256 else 0)`!
    -- Divide by `512`: `S6.card ≥ 40` (and `S6.card ≥ 41` if `σ = 0`!!)
    have hcardZ : (S6.card : ℤ) + (S2.card : ℤ) = (Sp.card : ℤ) := by exact_mod_cast hcard_sum
    have hS6_lb_exact : (if σ = 0 then (41 : ℤ) else 40) ≤ (S6.card : ℤ) := by
      norm_num at hpeak hS2_ub
      by_cases hs : σ = 0
      · rw [if_pos hs] at hS2_ub ⊢; omega
      · rw [if_neg hs] at hS2_ub ⊢; omega
    -- Split by `σ = 0` (`W g 0 = 2`, `m6 ≥ 41`, `c₀ = 1/2`) vs `σ = 1` (`W g 0 = 6`, `m6 ≥ 40`, `c₀ = 1`)!
    set x : ℝ := (S6.card : ℝ) / 256
    set yv : ℝ := (S2.card : ℝ) / 256
    have hx_nn : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) (by norm_num)
    have hyv_nn : 0 ≤ yv := div_nonneg (Nat.cast_nonneg _) (by norm_num)
    have hxy_ge : (118 / 256 : ℝ) ≤ x + yv := by
      have h1 : (118 : ℝ) ≤ (S6.card : ℝ) + (S2.card : ℝ) := by
        have : (118 : ℤ) ≤ (S6.card : ℤ) + (S2.card : ℤ) := by omega
        exact_mod_cast this
      simp only [x, yv]; linarith
    -- Helper: shared 2-tier + DC Fourier profile `Hhat(c₀)` with `t₂ = 1/3`!
    have hbessel_helper : ∀ (c₀ : ℝ) (Wg0_val : ℝ) (x₀ y₀ : ℝ),
        0 ≤ c₀ → (W g 0 : ℝ) = Wg0_val → 0 < Wg0_val →
        x₀ ≤ x → x₀ + y₀ = 118 / 256 →
        let a : ℝ := 40 - 56 * 22 / 256
        let b : ℝ := 8 / 3 - 56 * 18 / (3 * 256)
        let d₀ : ℝ := (8 - 56 / 256) * c₀ * Wg0_val / 256
        let p : ℝ := 22 / 16
        let q : ℝ := 18 / (3 * 16)
        let r₀ : ℝ := c₀ * Wg0_val / (256 * 16)
        let lin₀ : ℝ := a * x₀ + b * y₀ + d₀
        let m1₀ : ℝ := p * x₀ + q * y₀ + r₀
        let Cdef : ℝ := 1743 / 4
        let F₀ : ℝ := lin₀ ^ 2 + Cdef * m1₀ ^ 2 - Cdef * (x₀ + (1 / 9 : ℝ) * y₀ + c₀ ^ 2 / 256)
        let gx₀ : ℝ := 2 * a * lin₀ + 2 * Cdef * p * m1₀ - Cdef
        let gy₀ : ℝ := 2 * b * lin₀ + 2 * Cdef * q * m1₀ - Cdef / 9
        0 < F₀ → 0 < gy₀ → 0 < gx₀ - gy₀ →
        448 < ∑ z : Vec 8, ((8 : ℝ) ^ 2 - (w z) ^ 2) := by
      intro c₀ Wg0_val x₀ y₀ hc₀ hWg0_eq hWg0_pos hx_ge hxy0 a b d₀ p q r₀ lin₀ m1₀ Cdef F₀ gx₀ gy₀ hF₀ hgy₀ hgxy
      let Hhat : Vec 8 → ℝ := fun ω =>
        if ω = 0 then c₀
        else if ω ∈ S6 then sgnR (Q ω)
        else if ω ∈ S2 then (1 / 3 : ℝ) * sgnR (Q ω)
        else 0
      have hμ₁_eq : (∑ ω : Vec 8, Hhat ω * (W g ω : ℝ)) / (2 : ℝ) ^ (2 * 4) =
          x * 22 + (1 / 3 : ℝ) * yv * 18 + c₀ * Wg0_val / 256 := by
        have hpt : ∀ ω : Vec 8, Hhat ω * (W g ω : ℝ) =
            (if ω = 0 then c₀ * Wg0_val else 0) +
            (if ω ∈ S6 then (22 : ℝ) else 0) +
            (if ω ∈ S2 then (1 / 3 : ℝ) * 18 else 0) := fun ω => by
          simp only [Hhat]
          by_cases h0 : ω = 0
          · subst h0; simp [h0_not_S6, h0_not_S2, hWg0_eq]
          · by_cases h6 : ω ∈ S6
            · have hn2 : ω ∉ S2 := Finset.disjoint_left.mp hdisj h6
              rw [if_neg h0, if_pos h6, if_neg h0, if_pos h6, if_neg hn2, zero_add, add_zero]
              have hv := hS6_val ω h6
              have hC : ((sgn (Q ω) * W g ω : ℤ) : ℝ) = (((2 : ℤ) ^ 4 + 6 : ℤ) : ℝ) := by exact_mod_cast hv
              simpa [sgnR] using hC
            · by_cases h2 : ω ∈ S2
              · rw [if_neg h0, if_neg h6, if_pos h2, if_neg h0, if_neg h6, if_pos h2, zero_add, zero_add]
                have hv := hS2_val ω h2
                have hC : ((sgn (Q ω) * W g ω : ℤ) : ℝ) = (((2 : ℤ) ^ 4 + 2 : ℤ) : ℝ) := by exact_mod_cast hv
                have hR : sgnR (Q ω) * (W g ω : ℝ) = 18 := by simpa [sgnR] using hC
                linarith [show (1 / 3 : ℝ) * sgnR (Q ω) * (W g ω : ℝ) = (1 / 3 : ℝ) * (sgnR (Q ω) * (W g ω : ℝ)) by ring]
              · simp [h0, h6, h2]
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        have hf0 : Finset.univ.filter (fun ω : Vec 8 => ω = 0) = {0} := by ext ω; simp
        rw [hf0, Finset.card_singleton]; simp only [x, yv]; norm_num; ring
      have hμ₂_eq : (∑ ω : Vec 8, (Hhat ω) ^ 2) / (2 : ℝ) ^ (2 * 4) =
          x + (1 / 9 : ℝ) * yv + c₀ ^ 2 / 256 := by
        have hpt : ∀ ω : Vec 8, (Hhat ω) ^ 2 =
            (if ω = 0 then c₀ ^ 2 else 0) +
            (if ω ∈ S6 then (1 : ℝ) else 0) +
            (if ω ∈ S2 then (1 / 9 : ℝ) else 0) := fun ω => by
          simp only [Hhat]
          by_cases h0 : ω = 0
          · subst h0; simp [h0_not_S6, h0_not_S2]
          · by_cases h6 : ω ∈ S6
            · have hn2 : ω ∉ S2 := Finset.disjoint_left.mp hdisj h6
              rw [if_neg h0, if_pos h6, if_neg h0, if_pos h6, if_neg hn2, zero_add, add_zero, sgnR_sq]
            · by_cases h2 : ω ∈ S2
              · rw [if_neg h0, if_neg h6, if_pos h2, if_neg h0, if_neg h6, if_pos h2, zero_add, zero_add,
                  mul_pow, sgnR_sq]; norm_num
              · simp [h0, h6, h2]
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        have hf0 : Finset.univ.filter (fun ω : Vec 8 => ω = 0) = {0} := by ext ω; simp
        rw [hf0, Finset.card_singleton]; simp only [x, yv]; norm_num; ring
      have hLH_eq : ∑ ω ∈ Finset.univ.erase (0 : Vec 8), |Hhat ω| =
          (S6.card : ℝ) + (1 / 3 : ℝ) * (S2.card : ℝ) := by
        have hpt : ∀ ω ∈ Finset.univ.erase (0 : Vec 8), |Hhat ω| =
            (if ω ∈ S6 then (1 : ℝ) else 0) + (if ω ∈ S2 then (1 / 3 : ℝ) else 0) := fun ω hω => by
          have h0 : ω ≠ 0 := Finset.ne_of_mem_erase hω
          simp only [Hhat, if_neg h0]
          by_cases h6 : ω ∈ S6
          · have hn2 : ω ∉ S2 := Finset.disjoint_left.mp hdisj h6
            rw [if_pos h6, if_pos h6, if_neg hn2, add_zero, abs_sgnR]
          · by_cases h2 : ω ∈ S2
            · rw [if_neg h6, if_pos h2, if_neg h6, if_pos h2, zero_add, abs_mul, abs_sgnR]; norm_num
            · simp [h6, h2]
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_ite, Finset.sum_const_zero, add_zero]
        have hf6 : (Finset.univ.erase (0 : Vec 8)).filter (fun ω => ω ∈ S6) = S6 := by
          ext ω; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun h => h.2, fun h => ⟨fun h0 => h0_not_S6 (h0 ▸ h), h⟩⟩
        have hf2 : (Finset.univ.erase (0 : Vec 8)).filter (fun ω => ω ∈ S2) = S2 := by
          ext ω; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun h => h.2, fun h => ⟨fun h0 => h0_not_S2 (h0 ▸ h), h⟩⟩
        rw [hf6, hf2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
      have hlin_eq :
          8 * (x * 22 + (1 / 3 : ℝ) * yv * 18 + c₀ * Wg0_val / 256) -
            (8 * (2 : ℝ) ^ 4 + 8) / (2 : ℝ) ^ (2 * 4) * ((S6.card : ℝ) + (1 / 3 : ℝ) * (S2.card : ℝ)) -
            56 * (x * 22 + (1 / 3 : ℝ) * yv * 18 + c₀ * Wg0_val / 256) / (2 : ℝ) ^ (2 * 4) =
          a * x + b * yv + d₀ := by
        simp only [a, b, d₀, x, yv]; norm_num; ring
      have hm1_eq : (x * 22 + (1 / 3 : ℝ) * yv * 18 + c₀ * Wg0_val / 256) ^ 2 / (2 : ℝ) ^ (2 * 4) =
          (p * x + q * yv + r₀) ^ 2 := by
        simp only [p, q, r₀]; norm_num; ring
      have hCdef_eq : (448 : ℝ) - 3136 / (2 : ℝ) ^ (2 * 4) = Cdef := by simp only [Cdef]; norm_num
      apply bessel_l2_deficit_contradiction (d := 4) (by omega) g w hwP hwS Hhat
      · rw [hμ₁_eq]; positivity
      · rw [hμ₁_eq, hLH_eq, hlin_eq]
        have ha_p : 0 < a := by simp only [a]; norm_num
        have hb_p : 0 < b := by simp only [b]; norm_num
        have hd_nn : 0 ≤ d₀ := by simp only [d₀]; positivity
        nlinarith only [ha_p, hb_p, hd_nn, hx_nn, hyv_nn]
      · rw [hμ₁_eq, hμ₂_eq, hLH_eq, hlin_eq, hm1_eq, hCdef_eq]
        have hconv : ((a * x + b * yv + d₀) ^ 2 -
            Cdef * (x + (1 / 9 : ℝ) * yv + c₀ ^ 2 / 256 - (p * x + q * yv + r₀) ^ 2)) -
            (F₀ + (gx₀ - gy₀) * (x - x₀) + gy₀ * ((x + yv) - (x₀ + y₀))) =
            (a * (x - x₀) + b * (yv - y₀)) ^ 2 + Cdef * (p * (x - x₀) + q * (yv - y₀)) ^ 2 := by
          simp only [F₀, gx₀, gy₀, lin₀, m1₀]; ring
        have hsq_nn : 0 ≤ (a * (x - x₀) + b * (yv - y₀)) ^ 2 +
            Cdef * (p * (x - x₀) + q * (yv - y₀)) ^ 2 := by
          have hCpos : 0 ≤ Cdef := by simp only [Cdef]; norm_num
          positivity
        have ht1 : 0 ≤ (gx₀ - gy₀) * (x - x₀) := mul_nonneg (le_of_lt hgxy) (by linarith only [hx_ge])
        have ht2 : 0 ≤ gy₀ * ((x + yv) - (x₀ + y₀)) := mul_nonneg (le_of_lt hgy₀) (by linarith only [hxy_ge, hxy0])
        have hcomb : 0 < F₀ + (gx₀ - gy₀) * (x - x₀) + gy₀ * ((x + yv) - (x₀ + y₀)) :=
          add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hF₀ ht1) ht2
        exact sub_pos.mp (lt_of_lt_of_le hcomb (sub_nonneg.mp (hconv.symm ▸ hsq_nn)))
    rcases zmod2_cases σ with rfl | rfl
    · -- `σ = 0`: `W g 0 = 2`, `S6.card ≥ 41`, `(c₀ = 1/2, x₀ = 41/256, y₀ = 77/256)`!
      have hWg0 : (W g 0 : ℝ) = 2 := by
        have h1 := hWg_rel 0; rw [hW0, sgn_zero] at h1
        have : W g 0 = 2 := by omega
        exact_mod_cast this
      have hx41 : (41 / 256 : ℝ) ≤ x := by
        norm_num at hS6_lb_exact
        have hR : (41 : ℝ) ≤ (S6.card : ℝ) := by exact_mod_cast hS6_lb_exact
        simp only [x]; linarith
      exact hbessel_helper (1 / 2) 2 (41 / 256) (77 / 256) (by norm_num) hWg0 (by norm_num)
        hx41 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · -- `σ = 1`: `W g 0 = 6`, `S6.card ≥ 40`, `(c₀ = 1, x₀ = 40/256, y₀ = 78/256)`!
      have hWg0 : (W g 0 : ℝ) = 6 := by
        have h1 := hWg_rel 0; rw [hW0, sgn_one] at h1
        have : W g 0 = 6 := by omega
        exact_mod_cast this
      have hx40 : (40 / 256 : ℝ) ≤ x := by
        simp only [if_neg (by decide : (1 : ZMod 2) ≠ 0)] at hS6_lb_exact
        have hR : (40 : ℝ) ≤ (S6.card : ℝ) := by exact_mod_cast hS6_lb_exact
        simp only [x]; linarith
      exact hbessel_helper 1 6 (40 / 256) (78 / 256) (by norm_num) hWg0 (by norm_num)
        hx40 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### Theorem 2: Complete Real-Valued Elimination of ALL Class `IIb` Across ALL `d ≥ 4` -/

/-- **Theorem 2 (Complete Real-Valued Elimination of Class `IIb`, All `d ≥ 4`)**:
    For EVERY `d ≥ 4` (`2n ≥ 14`), EVERY odd-weight Class `IIb` sign pattern `g : Vec (2*d) → ZMod 2`
    with canonical flip `g' := g ⊕ δ_{x₀}` satisfying `∀ ω, 8 ∣ (W g' ω - 4)`, `|W g' 0| = 4`,
    and `∀ ω, |W g' ω| ≤ 2^d + 4`, and EVERY REAL vector `w ∈ 𝒫_d(8, 8)` sign-compatible with `g`:
      `448 < ∑ z, ((8 : ℝ)^2 - (w z)^2)`. -/
theorem e2n_minus_3_class_IIb_complete {d : ℕ} (hd : 4 ≤ d)
    (g : Vec (2 * d) → ZMod 2) (x₀ : Vec (2 * d))
    (hmod8 : ∀ ω : Vec (2 * d), (8 : ℤ) ∣ (W (fun z => g z + if z = x₀ then 1 else 0) ω - 4))
    (hW0 : |W (fun z => g z + if z = x₀ then 1 else 0) 0| = 4)
    (hW : ∀ ω : Vec (2 * d), |W (fun z => g z + if z = x₀ then 1 else 0) ω| ≤ (2 : ℤ) ^ d + 4)
    (w : Vec (2 * d) → ℝ) (hwP : InPolytope d 8 8 w) (hwS : HasSign g w) :
    448 < ∑ z : Vec (2 * d), ((8 : ℝ) ^ 2 - (w z) ^ 2) := by
  -- Step 1: Translate `x₀ ↦ 0`!
  let g₁ : Vec (2 * d) → ZMod 2 := fun z => g (z + x₀)
  let w₁ : Vec (2 * d) → ℝ := fun z => w (z + x₀)
  have hsum_eq1 : ∑ z : Vec (2 * d), ((8 : ℝ) ^ 2 - (w₁ z) ^ 2) =
      ∑ z : Vec (2 * d), ((8 : ℝ) ^ 2 - (w z) ^ 2) :=
    Equiv.sum_comp (Equiv.addRight x₀) (fun z => (8 : ℝ) ^ 2 - (w z) ^ 2)
  rw [← hsum_eq1]
  have hw₁P : InPolytope d 8 8 w₁ := inPolytope_translate hwP x₀
  have hw₁S : HasSign g₁ w₁ := hasSign_translate hwS x₀
  have hg'₁_eq : (fun z : Vec (2 * d) => g₁ z + if z = 0 then 1 else 0) =
      fun z => (fun y => g y + if y = x₀ then 1 else 0) (z + x₀) := by
    ext z; simp only [g₁]
    have hiff : (z = 0) ↔ (z + x₀ = x₀) := by
      constructor
      · intro h; rw [h, zero_add]
      · intro h; have := congrArg (· + x₀) h; simpa [add_assoc, vec_add_self] using this
    by_cases hz : z = 0
    · rw [if_pos hz, if_pos (hiff.mp hz)]
    · rw [if_neg hz, if_neg (mt hiff.mpr hz)]
  have hW'₁ : ∀ ω : Vec (2 * d),
      W (fun z => g₁ z + if z = 0 then 1 else 0) ω =
        sgn (dotProduct ω x₀) * W (fun z => g z + if z = x₀ then 1 else 0) ω := fun ω => by
    rw [hg'₁_eq]; exact W_translate (fun y => g y + if y = x₀ then 1 else 0) x₀ ω
  -- Step 2: Normalize `W g₂' 0 = +4` (negating `(g₁, w₁)` if `W g₁' 0 = -4`)!
  suffices hnorm : ∀ (g₂ : Vec (2 * d) → ZMod 2) (w₂ : Vec (2 * d) → ℝ),
      (∀ ω : Vec (2 * d), (8 : ℤ) ∣ (W (fun z => g₂ z + if z = 0 then 1 else 0) ω - 4)) →
      W (fun z => g₂ z + if z = 0 then 1 else 0) 0 = 4 →
      (∀ ω : Vec (2 * d), |W (fun z => g₂ z + if z = 0 then 1 else 0) ω| ≤ (2 : ℤ) ^ d + 4) →
      InPolytope d 8 8 w₂ → HasSign g₂ w₂ →
      448 < ∑ z : Vec (2 * d), ((8 : ℝ) ^ 2 - (w₂ z) ^ 2) by
    have hmod8₁ : ∀ ω : Vec (2 * d), (8 : ℤ) ∣ (W (fun z => g₁ z + if z = 0 then 1 else 0) ω - 4) := fun ω => by
      rw [hW'₁ ω]; rcases hmod8 ω with ⟨t, ht⟩
      rcases zmod2_cases (dotProduct ω x₀) with h | h
      · rw [h, sgn_zero, one_mul]; exact ⟨t, ht⟩
      · rw [h, sgn_one]; exact ⟨-t - 1, by linarith⟩
    have hW₁_bd : ∀ ω : Vec (2 * d), |W (fun z => g₁ z + if z = 0 then 1 else 0) ω| ≤ (2 : ℤ) ^ d + 4 := fun ω => by
      rw [hW'₁ ω, abs_mul, abs_sgn, one_mul]; exact hW ω
    have hW₁0_abs : |W (fun z => g₁ z + if z = 0 then 1 else 0) 0| = 4 := by
      rw [hW'₁ 0, zero_dotProduct, sgn_zero, one_mul]; exact hW0
    rcases eq_or_eq_neg_of_abs_eq hW₁0_abs with hp | hn
    · exact hnorm g₁ w₁ hmod8₁ hp hW₁_bd hw₁P hw₁S
    · let g₂ : Vec (2 * d) → ZMod 2 := fun z => g₁ z + 1
      let w₂ : Vec (2 * d) → ℝ := fun z => -w₁ z
      have hsq : ∑ z : Vec (2 * d), ((8 : ℝ) ^ 2 - (w₂ z) ^ 2) =
          ∑ z : Vec (2 * d), ((8 : ℝ) ^ 2 - (w₁ z) ^ 2) :=
        Finset.sum_congr rfl fun z _ => by simp [w₂]
      rw [← hsq]
      have hW'₂ : ∀ ω : Vec (2 * d),
          W (fun z => g₂ z + if z = 0 then 1 else 0) ω = -W (fun z => g₁ z + if z = 0 then 1 else 0) ω := fun ω => by
        have heq : (fun z : Vec (2 * d) => g₂ z + if z = 0 then 1 else 0) =
            fun z => (g₁ z + if z = 0 then 1 else 0) + 1 := funext fun z => by simp only [g₂]; ring
        rw [heq, W_add_const, sgn_one]; ring
      refine hnorm g₂ w₂ ?_ ?_ ?_ (inPolytope_neg hw₁P) (hasSign_neg hw₁S)
      · intro ω; rw [hW'₂ ω]; rcases hmod8₁ ω with ⟨t, ht⟩; exact ⟨-t - 1, by linarith⟩
      · rw [hW'₂ 0, hn]; norm_num
      · intro ω; rw [hW'₂ ω, abs_neg]; exact hW₁_bd ω
  -- Step 3: Normalized proof (`x₀ = 0`, `W g₂' 0 = +4`)!
  intro g₂ w₂ hmod8₂ hW0₂ hW₂ hw₂P hw₂S
  set g₂' : Vec (2 * d) → ZMod 2 := fun z => g₂ z + if z = 0 then 1 else 0
  have hWg₂_rel : ∀ ω : Vec (2 * d), W g₂ ω = W g₂' ω - 2 * sgn (g₂' 0) := fun ω => by
    have hfl := W_flip_point g₂ 0 ω
    change W g₂' ω = W g₂ ω - 2 * sgn (g₂ 0) * sgn (dotProduct ω 0) at hfl
    simp only [dotProduct_zero, sgn_zero, mul_one] at hfl
    have hg20 : sgn (g₂' 0) = -sgn (g₂ 0) := by
      simp only [g₂', ↓reduceIte, sgn_add, sgn_one]; ring
    linarith only [hfl, hg20]
  -- Extract half-rank `2 ≤ r ≤ d` from `subcase_Ib_quadratic_rank_ge_two`!
  rcases subcase_Ib_quadratic_rank_ge_two hd g₂' hmod8₂ hW₂ hW0₂ with
    ⟨_, _, r, hr2, hr_le, hWQ_bd, hWQ_L1, _⟩
  by_cases hr3 : 3 ≤ r
  · exact e2n_minus_3_class_IIb_r_ge_3 hd g₂ (g₂' 0) hWg₂_rel hmod8₂ hW0₂ hW₂ r hr3 hr_le
      (hWQ_bd 0) w₂ hw₂P hw₂S
  · have hr_eq2 : r = 2 := by omega
    subst hr_eq2
    by_cases hd5 : 5 ≤ d
    · -- `d ≥ 5, r = 2`: direct 1-line call to Paper 7's `e2n_minus_3_case_IIb_elimination`!
      have hr_hi : (d = 5 ∧ (2 : ℕ) ≤ 3) ∨ (6 ≤ d ∧ (2 : ℕ) ≤ d - 1) := by omega
      exact e2n_minus_3_case_IIb_elimination hd5 g₂ 0 hmod8₂ hW₂ hW0₂ 2 (by omega) hr_hi
        hWQ_bd hWQ_L1 w₂ hw₂P hw₂S
    · have hd4 : d = 4 := by omega
      subst hd4
      exact e2n_minus_3_class_IIb_d4_r2 g₂ (g₂' 0) hWg₂_rel hmod8₂ hW0₂ (by simpa using hW₂)
        (by simpa using hWQ_bd) w₂ hw₂P hw₂S

end E2nMinus3
