import E2nMinus3.BesselDeficit
import E9Elimination.E9Tools

/-!
# Complete Real-Valued Elimination of Class `IIa` Across ALL `d ≥ 4` (`2n ≥ 14`)

Proves the complete unconditional REAL-valued elimination of odd-weight Class `IIa` sign patterns
(`g' := g ⊕ δ_{x₀}` satisfies `∀ ω, 8 ∣ W g' ω`, with `|W g 0| ∈ {2, 6}` and `‖W g‖_∞ ≤ 2^d + 6`)
for EVERY `d ≥ 4` (zero even-lattice hypothesis needed!):

1. **`class_IIa_structure_true`**: After normalizing `x₀ = 0` and `g' 0 = 0` (`g 0 = 1`),
   we have `W g ω = W g' ω - 2`, `W g' 0 ∈ {0, 8}`, mod-16 quadratic `P ω := ((W g' ω / 8) : ZMod 2)`,
   Parseval slack `8 * S_P ≤ 7 * N - 64 * wt(P)`, quadratic half-rank `2 ≤ r ≤ d` (`r ∈ {0, 1}` are
   impossible for all `d ≥ 4`!), and exact peak lower bounds on `S_+ = {W g' = M + 8}` (`W g = M + 6`)
   and `S_- = {W g' = -M}` (`W g = -(M + 2)`):
   - `(16 * M - 64) * wt(P) + (if W g' 0 = 0 then N else N - 16 * M) ≤ 32 * M * |S_+|`,
   - `16 * M * N - 64 * wt(P) - 8 * N - 8 * S_P ≤ 32 * M * (|S_+| + |S_-|)`,
   - in particular `(16 * M - 15) * N ≤ 32 * M * (|S_+| + |S_-|)` (both `64 * wt(P)` and `8 * S_P` cancel!).
2. **`e2n_minus_3_class_IIa_d_ge_5`**: ONE single uniform convex tangent-plane 2-tier Bessel proof
   (`t₂ = 1/3, c₀ = 0`, simple `448`) eliminating ALL `d ≥ 5` and ALL ranks `r ≥ 2` simultaneously!
3. **`e2n_minus_3_class_IIa_d4`**: Complete real elimination at `d = 4` (`2n = 14`):
   - `r ≥ 3` (`wt(P) ≥ 112`, `m_+ ≥ 42`, `m_+ + m_- ≥ 121`): 2-tier Bessel (`t₂ = 1/3, c₀ = 0`),
   - `r = 2, wt(P) ≥ 128` (`m_+ ≥ 48`, `m_+ + m_- ≥ 121`): 2-tier Bessel (`t₂ = 1/3, c₀ = 0`),
   - `r = 2, wt(P) = 96, S_P < -768` (`128 ∣ S_P ⟹ S_P ≤ -896`, `m_+ + m_- ≥ 126`): 2-tier Bessel
     (`t₂ = 1/2`, `c₀ = 1/2` if `W g' 0 = 0` or `c₀ = 1` if `W g' 0 = 8`),
   - `r = 2, wt(P) = 96, -768 ≤ S_P`: closed-form bounded dual `H z = (2/7) sgn(g z) - (5/7)(W P z / 64)`
     yielding `∑ |w| ≤ 13947 / 7`, combined with the Zero-Mean Piecewise-Quadratic Lemma at `N = 256`
     (deficit `≥ 46695 / 98 > 476.47 > 448`!).
4. **`e2n_minus_3_class_IIa_complete`**: Unites normalization + `d ≥ 5` + `d = 4` for ALL `d ≥ 4` over `ℝ`!
-/

open Finset BigOperators E9Elimination

namespace E2nMinus3

/-! ### Helper: Zero-Mean Piecewise-Quadratic Lemma at `d = 4` (`N = 256`) -/

/-- Zero-Mean Piecewise-Quadratic Lemma at `d = 4`, `K = 8`:
    Any zero-mean `w : Vec 8 → ℝ` with `|w z| ≤ 8` and `∑ |w z| ≤ 13947 / 7` satisfies
    `∑ (w z)² ≤ 1558937 / 98 < 15936`, hence `448 < ∑ (8² - (w z)²)` (deficit `≥ 46695/98 > 476.47`). -/
private theorem zero_mean_l2_from_l1_d4 (w : Vec 8 → ℝ)
    (hw_bd : ∀ z : Vec 8, |w z| ≤ 8)
    (hw_zero : ∑ z : Vec 8, w z = 0)
    (hl1 : ∑ z : Vec 8, |w z| ≤ 13947 / 7) :
    448 < ∑ z : Vec 8, ((8 : ℝ) ^ 2 - (w z) ^ 2) := by
  classical
  let P : Finset (Vec 8) := Finset.univ.filter (fun z => 0 ≤ w z)
  let N : Finset (Vec 8) := Finset.univ.filter (fun z => ¬ (0 ≤ w z))
  have hsum_split : ∀ f : Vec 8 → ℝ, ∑ z : Vec 8, f z = (∑ z ∈ P, f z) + (∑ z ∈ N, f z) :=
    fun f => (Finset.sum_filter_add_sum_filter_not Finset.univ (fun z => 0 ≤ w z) f).symm
  let a : Vec 8 → ℝ := fun z => |w z|
  have ha_bd : ∀ z : Vec 8, 0 ≤ a z ∧ a z ≤ 8 := fun z => ⟨abs_nonneg _, hw_bd z⟩
  have hP_eq : ∑ z ∈ P, w z = ∑ z ∈ P, a z :=
    Finset.sum_congr rfl fun z hz => (abs_of_nonneg (Finset.mem_filter.mp hz).2).symm
  have hN_eq : ∑ z ∈ N, w z = -(∑ z ∈ N, a z) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hlt : w z < 0 := lt_of_not_ge (Finset.mem_filter.mp hz).2
    simp only [a, abs_of_neg hlt, neg_neg]
  have hPN_eq : ∑ z ∈ P, a z = ∑ z ∈ N, a z := by
    have h0 := hw_zero
    rw [hsum_split w, hP_eq, hN_eq] at h0; linarith
  have hP_le : ∑ z ∈ P, a z ≤ 13947 / 14 := by
    have h1 := hl1
    change ∑ z : Vec 8, a z ≤ 13947 / 7 at h1
    rw [hsum_split a] at h1; linarith
  have hN_le : ∑ z ∈ N, a z ≤ 13947 / 14 := by linarith
  have hpiece : ∀ E : Finset (Vec 8), ∑ z ∈ E, a z ≤ 13947 / 14 →
      ∑ z ∈ E, (a z) ^ 2 ≤ 1558937 / 196 := by
    intro E hE
    by_cases h992 : ∑ z ∈ E, a z ≤ 992
    · have hlin : ∑ z ∈ E, (a z) ^ 2 ≤ 8 * ∑ z ∈ E, a z := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun z _ => ?_
        nlinarith [(ha_bd z).1, (ha_bd z).2]
      linarith
    · push Not at h992
      set θ : ℝ := (∑ z ∈ E, a z) - 992
      have hθ0 : 0 ≤ θ := by linarith
      have hθhi : θ ≤ 59 / 14 := by linarith
      have hθ8 : θ ≤ 8 := by linarith
      have hsum_eq : ∑ z ∈ E, a z = ((124 : ℕ) : ℝ) * 8 + θ := by push_cast; linarith
      have hpw := sum_sq_le_piecewise E 8 (by norm_num) 124 θ hθ0 hθ8 a
        (fun z _ => ha_bd z) hsum_eq
      push_cast at hpw
      nlinarith
  have hsq_eq : ∑ z : Vec 8, (w z) ^ 2 = (∑ z ∈ P, (a z) ^ 2) + (∑ z ∈ N, (a z) ^ 2) := by
    rw [hsum_split (fun z => (w z) ^ 2)]
    congr 1 <;> exact Finset.sum_congr rfl fun z _ => (sq_abs (w z)).symm
  have hsq_le : ∑ z : Vec 8, (w z) ^ 2 ≤ 1558937 / 98 := by
    rw [hsq_eq]; linarith [hpiece P hP_le, hpiece N hN_le]
  have h64 : ∑ _z : Vec 8, (8 : ℝ) ^ 2 = 16384 := by
    rw [Finset.sum_const, Finset.card_univ, card_vec]; norm_num
  rw [Finset.sum_sub_distrib, h64]
  linarith

/-! ### Part 1: Exact Spectral, Parseval, and Rank Structure for Normalized Class `IIa` -/

set_option maxHeartbeats 800000 in
/-- Exact structural and Parseval counting bounds for normalized Class `IIa` (`x₀ = 0`, `g' 0 = 0`):
    - `W g ω = W g' ω - 2` and `W g' 0 ∈ {0, 8}`,
    - `P ω := ((W g' ω / 8 : ℤ) : ZMod 2)` is quadratic of half-rank `2 ≤ r ≤ d`,
    - `8 * S_P ≤ 7 * N - 64 * wt(P)`,
    - peak sets `S_+ = {W g' = M + 8}` (`W g = M + 6`) and `S_- = {W g' = -M}` (`W g = -(M + 2)`)
      are disjoint, avoid `0`, and satisfy exact Parseval lower bounds! -/
private lemma class_IIa_structure_true {d : ℕ} (hd : 4 ≤ d)
    (g g' P : Vec (2 * d) → ZMod 2)
    (hg'_eq : g' = fun z => g z + if z = 0 then 1 else 0)
    (hP_eq : P = fun ω => ((W g' ω / 8 : ℤ) : ZMod 2))
    (hg'0 : g' 0 = 0)
    (h8 : ∀ ω : Vec (2 * d), (8 : ℤ) ∣ W g' ω)
    (hW0_g : |W g 0| = 2 ∨ |W g 0| = 6)
    (hW_g : ∀ ω : Vec (2 * d), |W g ω| ≤ (2 : ℤ) ^ d + 6) :
    let M : ℤ := (2 : ℤ) ^ d
    let N : ℤ := (2 : ℤ) ^ (2 * d)
    ∃ (Sp Sm : Finset (Vec (2 * d))) (SP : ℤ),
      SP = ∑ ω : Vec (2 * d), sgn (P ω) * W g' ω ∧
      (∀ ω : Vec (2 * d), ω ∈ Sp → W g' ω = M + 8) ∧
      (∀ ω : Vec (2 * d), ω ∈ Sm → W g' ω = -M) ∧
      (∀ ω : Vec (2 * d), W g ω = W g' ω - 2) ∧
      (W g' 0 = 0 ∨ W g' 0 = 8) ∧
      (∀ ω : Vec (2 * d),
        (P ω = 0 → -M ≤ W g' ω ∧ W g' ω ≤ M) ∧
        (P ω = 1 → -(M - 8) ≤ W g' ω ∧ W g' ω ≤ M + 8)) ∧
      (8 * SP ≤ 7 * N - 64 * (wt P : ℤ)) ∧
      Disjoint Sp Sm ∧ (0 : Vec (2 * d)) ∉ Sp ∧ (0 : Vec (2 * d)) ∉ Sm ∧
      ((16 * M - 64) * (wt P : ℤ) + (if W g' 0 = 0 then N else N - 16 * M) ≤
        32 * M * (Sp.card : ℤ)) ∧
      (16 * M * N - 64 * (wt P : ℤ) - 8 * N - 8 * SP ≤
        32 * M * ((Sp.card : ℤ) + (Sm.card : ℤ))) ∧
      ((16 * M - 15) * N ≤ 32 * M * ((Sp.card : ℤ) + (Sm.card : ℤ))) ∧
      (∃ r : ℕ, 2 ≤ r ∧ r ≤ d ∧
        (∀ z : Vec (2 * d), W P z = 0 ∨ |W P z| = (2 : ℤ) ^ (2 * d - r)) ∧
        (∑ z : Vec (2 * d), |W P z|) = (2 : ℤ) ^ (2 * d + r) ∧
        (Finset.univ.filter (fun z : Vec (2 * d) => W P z ≠ 0)).card = 2 ^ (2 * r) ∧
        (N - (2 : ℤ) ^ (2 * d - r) ≤ 2 * (wt P : ℤ))) := by
  classical
  subst hg'_eq hP_eq
  set g' : Vec (2 * d) → ZMod 2 := fun z => g z + if z = 0 then 1 else 0
  set P : Vec (2 * d) → ZMod 2 := fun ω => ((W g' ω / 8 : ℤ) : ZMod 2)
  set M : ℤ := (2 : ℤ) ^ d
  set N : ℤ := (2 : ℤ) ^ (2 * d)
  set SP : ℤ := ∑ ω : Vec (2 * d), sgn (P ω) * W g' ω
  set Sp : Finset (Vec (2 * d)) := Finset.univ.filter (fun ω => W g' ω = M + 8)
  set Sm : Finset (Vec (2 * d)) := Finset.univ.filter (fun ω => W g' ω = -M)
  have hM_ge16 : (16 : ℤ) ≤ M := by
    have : (2 : ℤ) ^ 4 ≤ (2 : ℤ) ^ d := pow_le_pow_right₀ (by decide) hd
    norm_num at this; exact this
  have hN_eq : N = M ^ 2 := by simp only [N, M]; rw [pow_mul']
  have hN_pos : 0 < N := by positivity
  have h16M : (16 : ℤ) ∣ M := by
    have : M = 16 * (2 : ℤ) ^ (d - 4) := by
      simp only [M]
      calc (2 : ℤ) ^ d = (2 : ℤ) ^ (4 + (d - 4)) := by rw [Nat.add_sub_of_le hd]
        _ = 16 * (2 : ℤ) ^ (d - 4) := by rw [pow_add]; norm_num
    exact ⟨(2 : ℤ) ^ (d - 4), this⟩
  -- 1. `g 0 = 1`, hence `W g ω = W g' ω - 2` everywhere!
  have hg0 : g 0 = 1 := by
    have h1 : g 0 + 1 = 0 := by simpa [g'] using hg'0
    rcases zmod2_cases (g 0) with h | h
    · rw [h] at h1; exact absurd h1 (by decide)
    · exact h
  have hWg_rel : ∀ ω : Vec (2 * d), W g ω = W g' ω - 2 := fun ω => by
    have hfl := W_flip_point g 0 ω
    change W g' ω = W g ω - 2 * sgn (g 0) * sgn (dotProduct ω 0) at hfl
    rw [hg0, sgn_one, dotProduct_zero, sgn_zero] at hfl
    linarith
  -- 2. `W g' 0 = 0 ∨ W g' 0 = 8`!
  have hWg'0 : W g' 0 = 0 ∨ W g' 0 = 8 := by
    have h0rel := hWg_rel 0
    rcases h8 0 with ⟨k, hk⟩
    rcases hW0_g with h2 | h6
    · rcases (abs_eq (by decide : (0 : ℤ) ≤ 2)).mp h2 with h | h <;> omega
    · rcases (abs_eq (by decide : (0 : ℤ) ≤ 6)).mp h6 with h | h <;> omega
  -- 3. Mod-16 congruence and exact range on `P ω = 0` vs `P ω = 1`!
  have hmod16 : ∀ ω : Vec (2 * d), (16 : ℤ) ∣ (W g' ω - 8 * ((P ω).val : ℤ)) := fun ω => by
    have hdiv := Int.mul_ediv_cancel' (h8 ω)
    set k := W g' ω / 8
    have h2 : (2 : ℤ) ∣ (k - ((P ω).val : ℤ)) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
      rw [Int.cast_sub, Int.cast_natCast]
      have hval : ((P ω).val : ZMod 2) = P ω := by
        rcases zmod2_cases (P ω) with h | h <;> rw [h] <;> decide
      rw [hval]; simp [P, k]
    rcases h2 with ⟨t, ht⟩; exact ⟨t, by linarith⟩
  have hrange : ∀ ω : Vec (2 * d),
      (P ω = 0 → -M ≤ W g' ω ∧ W g' ω ≤ M) ∧
      (P ω = 1 → -(M - 8) ≤ W g' ω ∧ W g' ω ≤ M + 8) := fun ω => by
    have hbd := abs_le.mp (hW_g ω)
    rw [hWg_rel ω] at hbd
    rcases hmod16 ω with ⟨t, ht⟩
    rcases h16M with ⟨q, hq⟩
    constructor
    · intro hp; rw [hp, ZMod.val_zero] at ht; omega
    · intro hp; rw [hp, ZMod.val_one] at ht; omega
  -- Parseval `∑ (W g')^2 = N^2` and `∑ W g' = N`!
  have hParseval : ∑ ω : Vec (2 * d), (W g' ω) ^ 2 = N ^ 2 := by
    have hp := parseval_W g'
    rw [hp]; simp only [N]; rw [← pow_mul]; congr 1; omega
  have hSumWg' : ∑ ω : Vec (2 * d), W g' ω = N := by
    have hs := sum_W g'
    rw [hg'0, sgn_zero, mul_one] at hs; exact hs
  have hcard_univ : (Finset.univ : Finset (Vec (2 * d))).card = 2 ^ (2 * d) := by
    rw [Finset.card_univ, card_vec]
  have hwt_sum : ∑ ω : Vec (2 * d), (if P ω = 1 then (1 : ℤ) else 0) = (wt P : ℤ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
  -- 4. Parseval slack `8 * SP ≤ 7 * N - 64 * wt P`!
  have hSP_ub : 8 * SP ≤ 7 * N - 64 * (wt P : ℤ) := by
    have hpt : ∀ ω : Vec (2 * d),
        (W g' ω) ^ 2 ≤ M ^ 2 - (if P ω = 1 then (64 : ℤ) else 0) +
          8 * (1 - sgn (P ω)) * W g' ω - (if ω = 0 then N else 0) := fun ω => by
      by_cases h0 : ω = 0
      · subst h0; rw [if_pos rfl]
        rcases hWg'0 with hz | h8v
        · have hP0 : P 0 = 0 := by simp [P, hz]
          rw [if_neg (by rw [hP0]; decide), hP0, sgn_zero, hz, hN_eq]; ring_nf; rfl
        · have hP0 : P 0 = 1 := by simp [P, h8v]
          rw [if_pos hP0, hP0, sgn_one, h8v, hN_eq]; ring_nf; rfl
      · rw [if_neg h0, sub_zero]
        rcases zmod2_cases (P ω) with hp | hp
        · rw [if_neg (by rw [hp]; decide), hp, sgn_zero]
          have hr := (hrange ω).1 hp
          have hnn : 0 ≤ (M - W g' ω) * (M + W g' ω) := mul_nonneg (by omega) (by omega)
          linarith
        · rw [if_pos hp, hp, sgn_one]
          have hr := (hrange ω).2 hp
          have hnn : 0 ≤ (M + 8 - W g' ω) * (W g' ω + (M - 8)) := mul_nonneg (by omega) (by omega)
          linarith
    have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hpt ω
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, hcard_univ, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum
    have hwt64 : ∑ ω : Vec (2 * d), (if P ω = 1 then (64 : ℤ) else 0) = 64 * (wt P : ℤ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]; simp [wt, mul_comm]
    have hlin : ∑ ω : Vec (2 * d), 8 * (1 - sgn (P ω)) * W g' ω = 8 * N - 8 * SP := by
      have hexp : ∀ ω : Vec (2 * d), 8 * (1 - sgn (P ω)) * W g' ω = 8 * W g' ω - 8 * (sgn (P ω) * W g' ω) :=
        fun ω => by ring
      simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, hSumWg']; rfl
    have h0N : ∑ ω : Vec (2 * d), (if ω = 0 then N else 0) = N := by simp
    rw [hParseval, hwt64, hlin, h0N] at hsum
    have hN2 : N * M ^ 2 = N ^ 2 := by rw [hN_eq]; ring
    change N ^ 2 ≤ N * M ^ 2 - 64 * (wt P : ℤ) + (8 * N - 8 * SP) - N at hsum
    linarith only [hsum, hN2]
  -- 5. Peak sets `Sp, Sm` are disjoint and avoid `0`!
  have hdisj : Disjoint Sp Sm := Finset.disjoint_filter.mpr fun ω _ hp hm => by omega
  have h0_not_Sp : (0 : Vec (2 * d)) ∉ Sp := fun h => by
    have := (Finset.mem_filter.mp h).2; rcases hWg'0 with hz | h8v <;> omega
  have h0_not_Sm : (0 : Vec (2 * d)) ∉ Sm := fun h => by
    have := (Finset.mem_filter.mp h).2; rcases hWg'0 with hz | h8v <;> omega
  -- 6. Exact `Sp.card` lower bound!
  have hSp_lb : (16 * M - 64) * (wt P : ℤ) + (if W g' 0 = 0 then N else N - 16 * M) ≤
      32 * M * (Sp.card : ℤ) := by
    have hpt : ∀ ω : Vec (2 * d),
        (W g' ω) ^ 2 ≤ M ^ 2 - (if P ω = 1 then 16 * M - 64 else 0) +
          (if ω ∈ Sp then 32 * M else 0) -
          (if ω = 0 then (if W g' 0 = 0 then N else N - 16 * M) else 0) := fun ω => by
      by_cases h0 : ω = 0
      · subst h0; rw [if_pos rfl, if_neg h0_not_Sp, add_zero]
        rcases hWg'0 with hz | h8v
        · have hP0 : P 0 = 0 := by simp [P, hz]
          rw [if_pos hz, if_neg (by rw [hP0]; decide), hz, hN_eq]; ring_nf; rfl
        · have hP0 : P 0 = 1 := by simp [P, h8v]
          rw [if_pos hP0, if_neg (by omega : W g' 0 ≠ 0), h8v, hN_eq]; ring_nf; rfl
      · rw [if_neg h0, sub_zero]
        rcases zmod2_cases (P ω) with hp | hp
        · have hnot : ω ∉ Sp := fun hm => by
            have := (Finset.mem_filter.mp hm).2; have := (hrange ω).1 hp; omega
          rw [if_neg (by rw [hp]; decide), if_neg hnot, sub_zero, add_zero]
          have hr := (hrange ω).1 hp
          have hnn : 0 ≤ (M - W g' ω) * (M + W g' ω) := mul_nonneg (by omega) (by omega)
          linarith
        · rw [if_pos hp]
          by_cases hm : ω ∈ Sp
          · rw [if_pos hm, (Finset.mem_filter.mp hm).2]; ring_nf; rfl
          · rw [if_neg hm, add_zero]
            have hne : W g' ω ≠ M + 8 := fun h => hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hr := (hrange ω).2 hp
            rcases hmod16 ω with ⟨t, ht⟩; rw [hp, ZMod.val_one] at ht
            rcases h16M with ⟨q, hq⟩
            have hle : W g' ω ≤ M - 8 := by omega
            have hnn : 0 ≤ (M - 8 - W g' ω) * (W g' ω + (M - 8)) := mul_nonneg (by omega) (by omega)
            linarith
    have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hpt ω
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, hcard_univ, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum
    have hwt_term : ∑ ω : Vec (2 * d), (if P ω = 1 then 16 * M - 64 else 0) = (16 * M - 64) * (wt P : ℤ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]; simp [wt, mul_comm]
    have hSp_term : ∑ ω : Vec (2 * d), (if ω ∈ Sp then 32 * M else 0) = 32 * M * (Sp.card : ℤ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
        Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]; ring
    have h0_term : ∑ ω : Vec (2 * d), (if ω = 0 then (if W g' 0 = 0 then N else N - 16 * M) else 0) =
        (if W g' 0 = 0 then N else N - 16 * M) := by simp
    rw [hParseval, hwt_term, hSp_term, h0_term] at hsum
    have hN2 : N * M ^ 2 = N ^ 2 := by rw [hN_eq]; ring
    change N ^ 2 ≤ N * M ^ 2 - (16 * M - 64) * (wt P : ℤ) + 32 * M * (Sp.card : ℤ) -
        (if W g' 0 = 0 then N else N - 16 * M) at hsum
    linarith only [hsum, hN2]
  -- 7. Exact `Sp.card + Sm.card` lower bound!
  have hTot_lb : 16 * M * N - 64 * (wt P : ℤ) - 8 * N - 8 * SP ≤
      32 * M * ((Sp.card : ℤ) + (Sm.card : ℤ)) := by
    have hpt : ∀ ω : Vec (2 * d),
        (W g' ω) ^ 2 ≤ M * (M - 16) + (if P ω = 1 then (64 : ℤ) else 0) +
          8 * (1 + sgn (P ω)) * W g' ω + (if ω ∈ Sp then 32 * M else 0) +
          (if ω ∈ Sm then 32 * M else 0) := fun ω => by
      rcases zmod2_cases (P ω) with hp | hp
      · have hnotp : ω ∉ Sp := fun hm => by
          have := (Finset.mem_filter.mp hm).2; have := (hrange ω).1 hp; omega
        rw [if_neg (by rw [hp]; decide), if_neg hnotp, hp, sgn_zero]
        by_cases hm : ω ∈ Sm
        · rw [if_pos hm, (Finset.mem_filter.mp hm).2]; ring_nf; rfl
        · rw [if_neg hm]
          have hne : W g' ω ≠ -M := fun h => hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hr := (hrange ω).1 hp
          rcases hmod16 ω with ⟨t, ht⟩; rw [hp, ZMod.val_zero] at ht
          rcases h16M with ⟨q, hq⟩
          have hge : -(M - 16) ≤ W g' ω := by omega
          have hnn : 0 ≤ (M - W g' ω) * (W g' ω + (M - 16)) := mul_nonneg (by omega) (by omega)
          linarith
      · have hnotm : ω ∉ Sm := fun hm => by
          have := (Finset.mem_filter.mp hm).2; have := (hrange ω).2 hp; omega
        rw [if_pos hp, if_neg hnotm, hp, sgn_one]
        by_cases hm : ω ∈ Sp
        · rw [if_pos hm, (Finset.mem_filter.mp hm).2]; ring_nf; rfl
        · rw [if_neg hm]
          have hne : W g' ω ≠ M + 8 := fun h => hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hr := (hrange ω).2 hp
          rcases hmod16 ω with ⟨t, ht⟩; rw [hp, ZMod.val_one] at ht
          rcases h16M with ⟨q, hq⟩
          have hle : W g' ω ≤ M - 8 := by omega
          have hnn : 0 ≤ (M - 8 - W g' ω) * (W g' ω + (M - 8)) := mul_nonneg (by omega) (by omega)
          linarith
    have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hpt ω
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, hcard_univ, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat] at hsum
    have hwt64 : ∑ ω : Vec (2 * d), (if P ω = 1 then (64 : ℤ) else 0) = 64 * (wt P : ℤ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]; simp [wt, mul_comm]
    have hlin : ∑ ω : Vec (2 * d), 8 * (1 + sgn (P ω)) * W g' ω = 8 * N + 8 * SP := by
      have hexp : ∀ ω : Vec (2 * d), 8 * (1 + sgn (P ω)) * W g' ω = 8 * W g' ω + 8 * (sgn (P ω) * W g' ω) :=
        fun ω => by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hSumWg']; rfl
    have hSp_term : ∑ ω : Vec (2 * d), (if ω ∈ Sp then 32 * M else 0) = 32 * M * (Sp.card : ℤ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
        Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]; ring
    have hSm_term : ∑ ω : Vec (2 * d), (if ω ∈ Sm then 32 * M else 0) = 32 * M * (Sm.card : ℤ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
        Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hParseval, hwt64, hlin, hSp_term, hSm_term] at hsum
    have hN2 : N * (M * (M - 16)) = N ^ 2 - 16 * M * N := by rw [hN_eq]; ring
    change N ^ 2 ≤ N * (M * (M - 16)) + 64 * (wt P : ℤ) + (8 * N + 8 * SP) +
        32 * M * (Sp.card : ℤ) + 32 * M * (Sm.card : ℤ) at hsum
    linarith only [hsum, hN2]
  have hTot_clean : (16 * M - 15) * N ≤ 32 * M * ((Sp.card : ℤ) + (Sm.card : ℤ)) := by
    linarith only [hTot_lb, hSP_ub]
  -- 8. Quadratic spectral structure of `P` and proof that `2 ≤ r ≤ d`!
  have hP_quad : IsQuadratic P := isQuadratic_div8_of_eight_dvd_W (by omega) g' h8
  rcases quadratic_spectral_full P hP_quad with ⟨r, hr2d, hWP_vals, hWP_L1, hWP_card, _⟩
  have hSP_dual : SP = ∑ z : Vec (2 * d), W P z * sgn (g' z) := by
    change ∑ ω : Vec (2 * d), sgn (P ω) * walsh (fun z => sgn (g' z)) ω = _
    rw [walsh_inner]; rfl
  have hSP_lb_r : -((2 : ℤ) ^ (2 * d + r)) ≤ SP := by
    rw [hSP_dual, ← hWP_L1]
    have hle : ∑ z : Vec (2 * d), (-|W P z|) ≤ ∑ z : Vec (2 * d), W P z * sgn (g' z) := by
      refine Finset.sum_le_sum fun z _ => ?_
      rcases zmod2_cases (g' z) with hg | hg
      · rw [hg, sgn_zero, mul_one]; linarith [neg_abs_le (W P z)]
      · rw [hg, sgn_one, mul_neg_one]; linarith [le_abs_self (W P z)]
    rw [Finset.sum_neg_distrib] at hle; exact hle
  have hWP0_eq : W P 0 = N - 2 * (wt P : ℤ) := W_zero_eq P
  have hr_ge2 : 2 ≤ r := by
    by_contra hlt
    have hr01 : r = 0 ∨ r = 1 := by omega
    rcases hr01 with rfl | rfl
    · -- `r = 0`: `W P 0 ∈ {0, ±N}` ⟹ `wt P = 0` or `2 * wt P ≥ N`!
      have hSP_r0 : -N ≤ SP := by simpa [N] using hSP_lb_r
      rcases hWP_vals 0 with h0 | habs
      · have : 2 * (wt P : ℤ) = N := by linarith
        linarith only [hSP_ub, hSP_r0, this, hN_pos]
      · rcases eq_or_eq_neg_of_abs_eq (by simpa [N] using habs : |W P 0| = N) with hp | hn
        · -- `wt P = 0` ⟹ `P ω = 0` everywhere ⟹ `∀ ω, (W g' ω)^2 ≤ M^2`, contradicting `(W g' 0)^2 ≤ 64 < N`!
          have hwt0 : wt P = 0 := by omega
          have hP_all0 : ∀ ω : Vec (2 * d), P ω = 0 := fun ω => by
            by_contra hne
            have h1 : P ω = 1 := by rcases zmod2_cases (P ω) with h | h <;> simp_all
            have hmem : ω ∈ Finset.univ.filter (fun u : Vec (2 * d) => P u = 1) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
            have hpos := Finset.card_pos.mpr ⟨ω, hmem⟩
            change (Finset.univ.filter (fun u : Vec (2 * d) => P u = 1)).card = 0 at hwt0
            omega
          have hpt0 : ∀ ω : Vec (2 * d), (W g' ω) ^ 2 ≤ M ^ 2 - (if ω = 0 then N - 64 else 0) := fun ω => by
            by_cases h0 : ω = 0
            · subst h0; rw [if_pos rfl, hN_eq]; rcases hWg'0 with h | h <;> (rw [h]; norm_num)
            · rw [if_neg h0, sub_zero]
              have hr := (hrange ω).1 (hP_all0 ω)
              have hnn : 0 ≤ (M - W g' ω) * (M + W g' ω) := mul_nonneg (by omega) (by omega)
              linarith
          have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hpt0 ω
          rw [hParseval, Finset.sum_sub_distrib, Finset.sum_const, hcard_univ, nsmul_eq_mul,
            Nat.cast_pow, Nat.cast_ofNat] at hsum
          have h0t : ∑ ω : Vec (2 * d), (if ω = 0 then N - 64 else 0) = N - 64 := by simp
          rw [h0t] at hsum
          have hN2 : N * M ^ 2 = N ^ 2 := by rw [hN_eq]; ring
          have hN_ge256 : (256 : ℤ) ≤ N := by nlinarith only [hM_ge16, hN_eq]
          change N ^ 2 ≤ N * M ^ 2 - (N - 64) at hsum
          linarith only [hsum, hN2, hN_ge256]
        · have : 2 * (wt P : ℤ) = 2 * N := by linarith
          linarith only [hSP_ub, hSP_r0, this, hN_pos]
    · -- `r = 1`: `W P 0 ∈ {0, ±N/2}`!
      have h2N : (2 : ℤ) ^ (2 * d + 1) = 2 * N := by simp only [N, pow_succ]; ring
      have hN2 : 2 * (2 : ℤ) ^ (2 * d - 1) = N := by
        simp only [N]; rw [← pow_succ']; congr 1; omega
      have hSP_r1 : -2 * N ≤ SP := by linarith [h2N ▸ hSP_lb_r]
      rcases hWP_vals 0 with h0 | habs
      · have : 2 * (wt P : ℤ) = N := by linarith
        linarith only [hSP_ub, hSP_r1, this, hN_pos]
      · rcases eq_or_eq_neg_of_abs_eq habs with hp | hn
        · -- `W P 0 = +2^(2d - 1) = +N/2`: `wt P = N/4` AND `W P 0 * sgn(g' 0) = +N/2`,
          -- so `SP = W P 0 + ∑_{z ≠ 0} W P z * sgn(g' z) ≥ N/2 - (∑_{z ≠ 0} |W P z|) = N/2 - (2N - N/2) = -N`!
          have hwt_eq : 4 * (wt P : ℤ) = N := by linarith
          have hSP_ge_negN : -N ≤ SP := by
            rw [hSP_dual]
            have hsp1 := Finset.add_sum_erase Finset.univ (fun z : Vec (2 * d) => W P z * sgn (g' z))
              (Finset.mem_univ 0)
            have hsp2 := Finset.add_sum_erase Finset.univ (fun z : Vec (2 * d) => |W P z|)
              (Finset.mem_univ 0)
            have hrem : -(∑ z ∈ Finset.univ.erase (0 : Vec (2 * d)), |W P z|) ≤
                ∑ z ∈ Finset.univ.erase (0 : Vec (2 * d)), W P z * sgn (g' z) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_le_sum fun z _ => ?_
              rcases zmod2_cases (g' z) with hg | hg
              · rw [hg, sgn_zero, mul_one]; linarith [neg_abs_le (W P z)]
              · rw [hg, sgn_one, mul_neg_one]; linarith [le_abs_self (W P z)]
            have h0val : W P 0 * sgn (g' 0) = (2 : ℤ) ^ (2 * d - 1) := by
              rw [hp, hg'0, sgn_zero, mul_one]
            rw [hWP_L1, h2N, habs] at hsp2
            linarith only [hsp1, hsp2, hrem, h0val, hN2]
          linarith only [hSP_ub, hSP_ge_negN, hwt_eq, hN_pos]
        · have : 4 * (wt P : ℤ) = 3 * N := by linarith
          linarith only [hSP_ub, hSP_r1, this, hN_pos]
  have hwt_lb : N - (2 : ℤ) ^ (2 * d - r) ≤ 2 * (wt P : ℤ) := by
    have hle : W P 0 ≤ (2 : ℤ) ^ (2 * d - r) := by
      rcases hWP_vals 0 with h0 | habs
      · rw [h0]; positivity
      · linarith [le_abs_self (W P 0)]
    linarith only [hWP0_eq, hle]
  exact ⟨Sp, Sm, SP, rfl,
    fun ω h => (Finset.mem_filter.mp h).2,
    fun ω h => (Finset.mem_filter.mp h).2,
    hWg_rel, hWg'0, hrange, hSP_ub, hdisj, h0_not_Sp, h0_not_Sm, hSp_lb, hTot_lb, hTot_clean,
    ⟨r, hr_ge2, by omega, hWP_vals, hWP_L1, hWP_card, hwt_lb⟩⟩

/-! ### Part 2: Uniform Real Elimination of ALL Class `IIa` for ALL `d ≥ 5` (`2n ≥ 16`) -/

set_option maxHeartbeats 800000 in
/-- **Theorem 3A (Uniform Real Elimination of Class `IIa`, ALL `d ≥ 5`, ALL `r ≥ 2`)**:
    ONE single convex tangent-plane 2-tier Bessel proof (`t₂ = 1/3, c₀ = 0`, simple `448`)
    eliminating EVERY `d ≥ 5` and EVERY quadratic rank `r ≥ 2` simultaneously! -/
theorem e2n_minus_3_class_IIa_d_ge_5 {d : ℕ} (hd : 5 ≤ d)
    (g : Vec (2 * d) → ZMod 2)
    (hg'0 : (fun z => g z + if z = 0 then 1 else 0) 0 = 0)
    (h8 : ∀ ω : Vec (2 * d), (8 : ℤ) ∣ W (fun z => g z + if z = 0 then 1 else 0) ω)
    (hW0_g : |W g 0| = 2 ∨ |W g 0| = 6)
    (hW_g : ∀ ω : Vec (2 * d), |W g ω| ≤ (2 : ℤ) ^ d + 6)
    (w : Vec (2 * d) → ℝ) (hwP : InPolytope d 8 8 w) (hwS : HasSign g w) :
    448 < ∑ z : Vec (2 * d), ((8 : ℝ) ^ 2 - (w z) ^ 2) := by
  classical
  set g' : Vec (2 * d) → ZMod 2 := fun z => g z + if z = 0 then 1 else 0
  set P : Vec (2 * d) → ZMod 2 := fun ω => ((W g' ω / 8 : ℤ) : ZMod 2)
  set M : ℝ := (2 : ℝ) ^ d
  set N : ℝ := (2 : ℝ) ^ (2 * d)
  have hM_ge32 : (32 : ℝ) ≤ M := by
    have : (2 : ℝ) ^ 5 ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
    norm_num at this; exact this
  have hN_eq : N = M ^ 2 := by simp only [N, M]; rw [pow_mul']
  have hM_pos : 0 < M := by positivity
  have hN_pos : 0 < N := by positivity
  rcases class_IIa_structure_true (by omega) g g' P rfl rfl hg'0 h8 hW0_g hW_g with
    ⟨Sp, Sm, _, _, hSp_val, hSm_val, hWg_rel, _, _, _, hdisj, h0_not_Sp, h0_not_Sm, hSp_lb, _, hTot_clean,
      ⟨r, hr2, _, _, _, _, hwt_lb⟩⟩
  -- Density lower bounds: `x := Sp.card / N ≥ 3*(M - 4)/(16*M)` and `x + yv ≥ (M - 1)/(2*M)`!
  set x : ℝ := (Sp.card : ℝ) / N
  set yv : ℝ := (Sm.card : ℝ) / N
  have hx_nn : 0 ≤ x := by positivity
  have hyv_nn : 0 ≤ yv := by positivity
  set x₀ : ℝ := 3 * (M - 4) / (16 * M)
  set y₀ : ℝ := (5 * M + 4) / (16 * M)
  have hx_ge : x₀ ≤ x := by
    have h4pow : 4 * (2 : ℤ) ^ (2 * d - r) ≤ (2 : ℤ) ^ (2 * d) := by
      have h1 : (2 : ℤ) ^ (2 * d - r) ≤ (2 : ℤ) ^ (2 * d - 2) :=
        pow_le_pow_right₀ (by decide) (by omega)
      have h2 : 4 * (2 : ℤ) ^ (2 * d - 2) = (2 : ℤ) ^ (2 * d) := by
        have h4 : (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
        rw [h4, ← pow_add]; congr 1; omega
      linarith
    have h8wt : 3 * (2 : ℤ) ^ (2 * d) ≤ 8 * (wt P : ℤ) := by linarith only [hwt_lb, h4pow]
    have hM16Z : (16 : ℤ) ≤ (2 : ℤ) ^ d := by
      have : (2 : ℤ) ^ 5 ≤ (2 : ℤ) ^ d := pow_le_pow_right₀ (by decide) hd
      norm_num at this; omega
    have hslack_nn : (0 : ℤ) ≤ if W g' 0 = 0 then (2 : ℤ) ^ (2 * d) else (2 : ℤ) ^ (2 * d) - 16 * (2 : ℤ) ^ d := by
      have hsq : (2 : ℤ) ^ (2 * d) = ((2 : ℤ) ^ d) ^ 2 := by rw [pow_mul']
      split_ifs <;> nlinarith only [hM16Z, hsq]
    have h16M_nn : (0 : ℤ) ≤ 16 * (2 : ℤ) ^ d - 64 := by omega
    have hmul : (16 * (2 : ℤ) ^ d - 64) * (3 * (2 : ℤ) ^ (2 * d)) ≤
        (16 * (2 : ℤ) ^ d - 64) * (8 * (wt P : ℤ)) := mul_le_mul_of_nonneg_left h8wt h16M_nn
    have hSp_Z : 6 * ((2 : ℤ) ^ d - 4) * (2 : ℤ) ^ (2 * d) ≤ 32 * (2 : ℤ) ^ d * (Sp.card : ℤ) := by
      linarith only [hSp_lb, hslack_nn, hmul]
    have hR : 6 * (M - 4) * N ≤ 32 * M * (Sp.card : ℝ) := by
      have := (by exact_mod_cast hSp_Z :
        ((6 * ((2 : ℤ) ^ d - 4) * (2 : ℤ) ^ (2 * d) : ℤ) : ℝ) ≤
        ((32 * (2 : ℤ) ^ d * (Sp.card : ℤ) : ℤ) : ℝ))
      simpa [M, N] using this
    simp only [x₀, x]
    rw [div_le_div_iff₀ (by positivity) hN_pos]; linarith only [hR]
  have hxy_ge : x₀ + y₀ ≤ x + yv := by
    have hTot_Z : 16 * ((2 : ℤ) ^ d - 1) * (2 : ℤ) ^ (2 * d) ≤
        32 * (2 : ℤ) ^ d * ((Sp.card : ℤ) + (Sm.card : ℤ)) := by
      have hNposZ : (0 : ℤ) ≤ (2 : ℤ) ^ (2 * d) := by positivity
      linarith only [hTot_clean, hNposZ]
    have hR : 16 * (M - 1) * N ≤ 32 * M * ((Sp.card : ℝ) + (Sm.card : ℝ)) := by
      have := (by exact_mod_cast hTot_Z :
        ((16 * ((2 : ℤ) ^ d - 1) * (2 : ℤ) ^ (2 * d) : ℤ) : ℝ) ≤
        ((32 * (2 : ℤ) ^ d * ((Sp.card : ℤ) + (Sm.card : ℤ)) : ℤ) : ℝ))
      simpa [M, N] using this
    have h0 : x₀ + y₀ = (8 * (M - 1)) / (16 * M) := by simp only [x₀, y₀]; ring
    have h1 : x + yv = ((Sp.card : ℝ) + (Sm.card : ℝ)) / N := by simp only [x, yv]; ring
    rw [h0, h1, div_le_div_iff₀ (by positivity) hN_pos]; linarith only [hR]
  -- Define 2-tier Fourier profile: `+1` on `Sp` (`W g = M + 6`), `-1/3` on `Sm` (`W g = -(M + 2)`), `0` elsewhere!
  let Hhat : Vec (2 * d) → ℝ := fun ω =>
    if ω ∈ Sp then 1 else if ω ∈ Sm then -(1 / 3 : ℝ) else 0
  have hμ₁_eq : (∑ ω : Vec (2 * d), Hhat ω * (W g ω : ℝ)) / N =
      x * (M + 6) + (1 / 3 : ℝ) * yv * (M + 2) := by
    have hpt : ∀ ω : Vec (2 * d), Hhat ω * (W g ω : ℝ) =
        (if ω ∈ Sp then M + 6 else 0) + (if ω ∈ Sm then (1 / 3 : ℝ) * (M + 2) else 0) := fun ω => by
      simp only [Hhat]
      by_cases hp : ω ∈ Sp
      · have hnm : ω ∉ Sm := Finset.disjoint_left.mp hdisj hp
        rw [if_pos hp, if_pos hp, if_neg hnm, add_zero, one_mul]
        have heq : W g ω = (2 : ℤ) ^ d + 6 := by linarith [hWg_rel ω, hSp_val ω hp]
        have hC : ((W g ω : ℤ) : ℝ) = (((2 : ℤ) ^ d + 6 : ℤ) : ℝ) := by exact_mod_cast heq
        simpa [M] using hC
      · by_cases hm : ω ∈ Sm
        · rw [if_neg hp, if_pos hm, if_neg hp, if_pos hm, zero_add]
          have heq : W g ω = -((2 : ℤ) ^ d + 2) := by linarith [hWg_rel ω, hSm_val ω hm]
          have hC : ((W g ω : ℤ) : ℝ) = ((-((2 : ℤ) ^ d + 2) : ℤ) : ℝ) := by exact_mod_cast heq
          have hR : (W g ω : ℝ) = -(M + 2) := by simpa [M] using hC
          rw [hR]; ring
        · simp [hp, hm]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    simp only [x, yv]; ring
  have hμ₂_eq : (∑ ω : Vec (2 * d), (Hhat ω) ^ 2) / N = x + (1 / 9 : ℝ) * yv := by
    have hpt : ∀ ω : Vec (2 * d), (Hhat ω) ^ 2 =
        (if ω ∈ Sp then (1 : ℝ) else 0) + (if ω ∈ Sm then (1 / 9 : ℝ) else 0) := fun ω => by
      simp only [Hhat]
      by_cases hp : ω ∈ Sp
      · have hnm : ω ∉ Sm := Finset.disjoint_left.mp hdisj hp
        rw [if_pos hp, if_pos hp, if_neg hnm]; norm_num
      · by_cases hm : ω ∈ Sm
        · rw [if_neg hp, if_pos hm, if_neg hp, if_pos hm]; norm_num
        · simp [hp, hm]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    simp only [x, yv]; ring
  have hLH_eq : ∑ ω ∈ Finset.univ.erase (0 : Vec (2 * d)), |Hhat ω| =
      (Sp.card : ℝ) + (1 / 3 : ℝ) * (Sm.card : ℝ) := by
    have hpt : ∀ ω ∈ Finset.univ.erase (0 : Vec (2 * d)), |Hhat ω| =
        (if ω ∈ Sp then (1 : ℝ) else 0) + (if ω ∈ Sm then (1 / 3 : ℝ) else 0) := fun ω _ => by
      simp only [Hhat]
      by_cases hp : ω ∈ Sp
      · have hnm : ω ∉ Sm := Finset.disjoint_left.mp hdisj hp
        rw [if_pos hp, if_pos hp, if_neg hnm]; norm_num
      · by_cases hm : ω ∈ Sm
        · rw [if_neg hp, if_pos hm, if_neg hp, if_pos hm]; norm_num
        · simp [hp, hm]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hfp : (Finset.univ.erase (0 : Vec (2 * d))).filter (fun ω => ω ∈ Sp) = Sp := by
      ext ω; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => h.2, fun h => ⟨fun h0 => h0_not_Sp (h0 ▸ h), h⟩⟩
    have hfm : (Finset.univ.erase (0 : Vec (2 * d))).filter (fun ω => ω ∈ Sm) = Sm := by
      ext ω; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => h.2, fun h => ⟨fun h0 => h0_not_Sm (h0 ▸ h), h⟩⟩
    rw [hfp, hfm, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
  set a : ℝ := (40 * M ^ 2 - 56 * M - 336) / M ^ 2
  set b : ℝ := (8 * M ^ 2 - 56 * M - 112) / (3 * M ^ 2)
  set p : ℝ := (M + 6) / M
  set q : ℝ := (M + 2) / (3 * M)
  have ha_pos : 0 < a := div_pos (by nlinarith only [hM_ge32]) (by positivity)
  have hb_pos : 0 < b := div_pos (by nlinarith only [hM_ge32]) (by positivity)
  have hlin_form :
      8 * (x * (M + 6) + (1 / 3 : ℝ) * yv * (M + 2)) -
        (8 * M + 8) / N * ((Sp.card : ℝ) + (1 / 3 : ℝ) * (Sm.card : ℝ)) -
        56 * (x * (M + 6) + (1 / 3 : ℝ) * yv * (M + 2)) / N = a * x + b * yv := by
    simp only [a, b, x, yv]; rw [hN_eq]; field_simp; ring
  have hm1_form : (x * (M + 6) + (1 / 3 : ℝ) * yv * (M + 2)) ^ 2 / N = (p * x + q * yv) ^ 2 := by
    simp only [p, q]; rw [hN_eq]; field_simp
  apply bessel_l2_deficit_simple (by omega) g w hwP hwS Hhat
  · rw [show (2 : ℝ) ^ (2 * d) = N from rfl, hμ₁_eq]; positivity
  · rw [show (2 : ℝ) ^ (2 * d) = N from rfl, show (2 : ℝ) ^ d = M from rfl, hμ₁_eq, hLH_eq, hlin_form]
    nlinarith only [ha_pos, hb_pos, hx_nn, hyv_nn]
  · rw [show (2 : ℝ) ^ (2 * d) = N from rfl, show (2 : ℝ) ^ d = M from rfl, hμ₁_eq, hμ₂_eq, hLH_eq,
      hlin_form, hm1_form]
    set lin₀ : ℝ := a * x₀ + b * y₀
    set m1₀ : ℝ := p * x₀ + q * y₀
    set F₀ : ℝ := lin₀ ^ 2 + 448 * m1₀ ^ 2 - 448 * (x₀ + (1 / 9 : ℝ) * y₀)
    set gx₀ : ℝ := 2 * a * lin₀ + 896 * p * m1₀ - 448
    set gy₀ : ℝ := 2 * b * lin₀ + 896 * q * m1₀ - 448 / 9
    have hconv : ((a * x + b * yv) ^ 2 - 448 * (x + (1 / 9 : ℝ) * yv - (p * x + q * yv) ^ 2)) -
        (F₀ + (gx₀ - gy₀) * (x - x₀) + gy₀ * ((x + yv) - (x₀ + y₀))) =
        (a * (x - x₀) + b * (yv - y₀)) ^ 2 + 448 * (p * (x - x₀) + q * (yv - y₀)) ^ 2 := by
      simp only [F₀, gx₀, gy₀, lin₀, m1₀]; ring
    have hsq_nn : 0 ≤ (a * (x - x₀) + b * (yv - y₀)) ^ 2 + 448 * (p * (x - x₀) + q * (yv - y₀)) ^ 2 := by
      positivity
    -- All-positive polynomial certificates in `t := M - 32 ≥ 0`!
    set t : ℝ := M - 32
    have ht : 0 ≤ t := by linarith only [hM_ge32]
    have hM_t : M = 32 + t := by linarith
    set An : ℝ := 9 * (M - 4) * (40 * M ^ 2 - 56 * M - 336) + (5 * M + 4) * (8 * M ^ 2 - 56 * M - 112)
    set Bn : ℝ := 9 * (M - 4) * (M + 6) + (5 * M + 4) * (M + 2)
    have hF₀_pos : 0 < F₀ := by
      have hden : (0 : ℝ) < (48 * M ^ 3) ^ 2 := by positivity
      have heq : F₀ = (An ^ 2 + 448 * M ^ 2 * Bn ^ 2 - 57344 * M ^ 5 * (4 * M - 13)) / (48 * M ^ 3) ^ 2 := by
        simp only [F₀, lin₀, m1₀, a, b, p, q, x₀, y₀, An, Bn]; field_simp; ring
      have hpoly : An ^ 2 + 448 * M ^ 2 * Bn ^ 2 - 57344 * M ^ 5 * (4 * M - 13) =
          1050232111104 + 722488197120 * t + 99649032192 * t ^ 2 + 6034264064 * t ^ 3 +
          187261184 * t ^ 4 + 2932224 * t ^ 5 + 18432 * t ^ 6 := by
        simp only [An, Bn, hM_t]; ring
      rw [heq, hpoly]; positivity
    have hgy₀_pos : 0 < gy₀ := by
      have hden : (0 : ℝ) < 144 * M ^ 5 := by positivity
      have heq : gy₀ = (2 * (8 * M ^ 2 - 56 * M - 112) * An + 896 * M ^ 2 * (M + 2) * Bn - 7168 * M ^ 5) /
          (144 * M ^ 5) := by
        simp only [gy₀, lin₀, m1₀, a, b, p, q, x₀, y₀, An, Bn]; field_simp; ring
      have hpoly : 2 * (8 * M ^ 2 - 56 * M - 112) * An + 896 * M ^ 2 * (M + 2) * Bn - 7168 * M ^ 5 =
          368183816192 + 58343536640 * t + 3698660864 * t ^ 2 + 117242112 * t ^ 3 +
          1858048 * t ^ 4 + 11776 * t ^ 5 := by
        simp only [An, Bn, hM_t]; ring
      rw [heq, hpoly]; positivity
    have hgxy_pos : 0 < gx₀ - gy₀ := by
      have hden : (0 : ℝ) < 144 * M ^ 5 := by positivity
      have heq : gx₀ - gy₀ = (2 * (112 * M ^ 2 - 112 * M - 896) * An + 896 * M ^ 2 * (2 * M + 16) * Bn -
          57344 * M ^ 5) / (144 * M ^ 5) := by
        simp only [gx₀, gy₀, lin₀, m1₀, a, b, p, q, x₀, y₀, An, Bn]; field_simp; ring
      have hpoly : 2 * (112 * M ^ 2 - 112 * M - 896) * An + 896 * M ^ 2 * (2 * M + 16) * Bn - 57344 * M ^ 5 =
          1572233248768 + 256960442368 * t + 16760676352 * t ^ 2 + 545373696 * t ^ 3 +
          8852480 * t ^ 4 + 57344 * t ^ 5 := by
        simp only [An, Bn, hM_t]; ring
      rw [heq, hpoly]; positivity
    have ht1 : 0 ≤ (gx₀ - gy₀) * (x - x₀) := mul_nonneg (le_of_lt hgxy_pos) (by linarith only [hx_ge])
    have ht2 : 0 ≤ gy₀ * ((x + yv) - (x₀ + y₀)) := mul_nonneg (le_of_lt hgy₀_pos) (by linarith only [hxy_ge])
    linarith only [hconv, hsq_nn, hF₀_pos, ht1, ht2]

/-! ### Part 3: Complete Real Elimination of Class `IIa` at `d = 4` (`2n = 14`) -/

set_option maxHeartbeats 1200000 in
/-- **Theorem 3B (Complete Real Elimination of Class `IIa` at `d = 4`, `2n = 14`)**:
    Covers all ranks `r ≥ 3` and `r = 2` (`wt(P) ≥ 128` via Bessel, `wt(P) = 96, S_P < -768`
    via 2-tier Bessel + DC, and `wt(P) = 96, -768 ≤ S_P` via closed-form bounded dual +
    Zero-Mean Piecewise-Quadratic Lemma at `N = 256`). -/
theorem e2n_minus_3_class_IIa_d4
    (g : Vec 8 → ZMod 2)
    (hg'0 : (fun z => g z + if z = 0 then 1 else 0) 0 = 0)
    (h8 : ∀ ω : Vec 8, (8 : ℤ) ∣ W (fun z => g z + if z = 0 then 1 else 0) ω)
    (hW0_g : |W g 0| = 2 ∨ |W g 0| = 6)
    (hW_g : ∀ ω : Vec 8, |W g ω| ≤ 22)
    (w : Vec 8 → ℝ) (hwP : InPolytope 4 8 8 w) (hwS : HasSign g w) :
    448 < ∑ z : Vec 8, ((8 : ℝ) ^ 2 - (w z) ^ 2) := by
  classical
  set g' : Vec 8 → ZMod 2 := fun z => g z + if z = 0 then 1 else 0
  set P : Vec 8 → ZMod 2 := fun ω => ((W g' ω / 8 : ℤ) : ZMod 2)
  have hW_g' : ∀ ω : Vec 8, |W g ω| ≤ (2 : ℤ) ^ 4 + 6 := fun ω => by simpa using hW_g ω
  rcases class_IIa_structure_true (d := 4) (by omega) g g' P rfl rfl hg'0 h8 hW0_g hW_g' with
    ⟨Sp, Sm, SP, hSP_eq, hSp_val, hSm_val, hWg_rel, hWg'0, hrange, hSP_ub, hdisj, h0_not_Sp, h0_not_Sm, hSp_lb, hTot_lb, hTot_clean,
      ⟨r, hr2, hr_le4, hWP_vals, _, hWP_card, hwt_lb⟩⟩
  set x : ℝ := (Sp.card : ℝ) / 256
  set yv : ℝ := (Sm.card : ℝ) / 256
  have hx_nn : 0 ≤ x := by positivity
  have hyv_nn : 0 ≤ yv := by positivity
  -- Shared 2-tier + DC Bessel tangent-plane helper at `d = 4`!
  have hbessel_d4 : ∀ (t₂ c₀ sgn₀ Wg0_val x₀ y₀ : ℝ),
      0 < t₂ → 0 ≤ c₀ → |sgn₀| = 1 → (c₀ = 0 ∨ (W g 0 : ℝ) = Wg0_val) → 0 ≤ sgn₀ * Wg0_val →
      x₀ ≤ x → x₀ + y₀ ≤ x + yv →
      let a : ℝ := 40 - 56 * 22 / 256
      let b : ℝ := 8 * t₂ - 56 * t₂ * 18 / 256
      let d₀ : ℝ := (8 - 56 / 256) * c₀ * (sgn₀ * Wg0_val) / 256
      let p : ℝ := 22 / 16
      let q : ℝ := t₂ * 18 / 16
      let r₀ : ℝ := c₀ * (sgn₀ * Wg0_val) / (256 * 16)
      let lin₀ : ℝ := a * x₀ + b * y₀ + d₀
      let m1₀ : ℝ := p * x₀ + q * y₀ + r₀
      let Cdef : ℝ := 1743 / 4
      let F₀ : ℝ := lin₀ ^ 2 + Cdef * m1₀ ^ 2 - Cdef * (x₀ + t₂ ^ 2 * y₀ + c₀ ^ 2 / 256)
      let gx₀ : ℝ := 2 * a * lin₀ + 2 * Cdef * p * m1₀ - Cdef
      let gy₀ : ℝ := 2 * b * lin₀ + 2 * Cdef * q * m1₀ - Cdef * t₂ ^ 2
      0 < F₀ → 0 < gy₀ → 0 < gx₀ - gy₀ →
      448 < ∑ z : Vec 8, ((8 : ℝ) ^ 2 - (w z) ^ 2) := by
    intro t₂ c₀ sgn₀ Wg0_val x₀ y₀ ht₂ hc₀ hsgn₀ hWg0_eq hprod_nn hx_ge hxy_ge a b d₀ p q r₀ lin₀ m1₀ Cdef F₀ gx₀ gy₀ hF₀ hgy₀ hgxy
    let Hhat : Vec 8 → ℝ := fun ω =>
      if ω = 0 then c₀ * sgn₀
      else if ω ∈ Sp then 1
      else if ω ∈ Sm then -t₂
      else 0
    have hμ₁_eq : (∑ ω : Vec 8, Hhat ω * (W g ω : ℝ)) / (2 : ℝ) ^ (2 * 4) =
        x * 22 + t₂ * yv * 18 + c₀ * (sgn₀ * Wg0_val) / 256 := by
      have hpt : ∀ ω : Vec 8, Hhat ω * (W g ω : ℝ) =
          (if ω = 0 then c₀ * (sgn₀ * Wg0_val) else 0) +
          (if ω ∈ Sp then (22 : ℝ) else 0) +
          (if ω ∈ Sm then t₂ * 18 else 0) := fun ω => by
        simp only [Hhat]
        by_cases h0 : ω = 0
        · subst h0; rw [if_pos rfl, if_pos rfl, if_neg h0_not_Sp, if_neg h0_not_Sm, add_zero, add_zero]
          rcases hWg0_eq with hc0 | hweq
          · subst hc0; ring
          · rw [hweq]; ring
        · by_cases hp : ω ∈ Sp
          · have hnm : ω ∉ Sm := Finset.disjoint_left.mp hdisj hp
            rw [if_neg h0, if_pos hp, if_neg h0, if_pos hp, if_neg hnm, zero_add, add_zero, one_mul]
            have heq : W g ω = 22 := by
              have hv := hSp_val ω hp; norm_num at hv; linarith [hWg_rel ω, hv]
            exact_mod_cast heq
          · by_cases hm : ω ∈ Sm
            · rw [if_neg h0, if_neg hp, if_pos hm, if_neg h0, if_neg hp, if_pos hm, zero_add, zero_add]
              have heq : W g ω = -18 := by
                have hv := hSm_val ω hm; norm_num at hv; linarith [hWg_rel ω, hv]
              have hR : (W g ω : ℝ) = -18 := by exact_mod_cast heq
              rw [hR]; ring
            · simp [h0, hp, hm]
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      have hf0 : Finset.univ.filter (fun ω : Vec 8 => ω = 0) = {0} := by ext ω; simp
      rw [hf0, Finset.card_singleton]; simp only [x, yv]; norm_num; ring
    have hμ₂_eq : (∑ ω : Vec 8, (Hhat ω) ^ 2) / (2 : ℝ) ^ (2 * 4) =
        x + t₂ ^ 2 * yv + c₀ ^ 2 / 256 := by
      have hsgn_sq : sgn₀ ^ 2 = 1 := by rw [← sq_abs, hsgn₀]; norm_num
      have hpt : ∀ ω : Vec 8, (Hhat ω) ^ 2 =
          (if ω = 0 then c₀ ^ 2 else 0) +
          (if ω ∈ Sp then (1 : ℝ) else 0) +
          (if ω ∈ Sm then t₂ ^ 2 else 0) := fun ω => by
        simp only [Hhat]
        by_cases h0 : ω = 0
        · subst h0; rw [if_pos rfl, if_pos rfl, if_neg h0_not_Sp, if_neg h0_not_Sm, add_zero, add_zero,
            mul_pow, hsgn_sq, mul_one]
        · by_cases hp : ω ∈ Sp
          · have hnm : ω ∉ Sm := Finset.disjoint_left.mp hdisj hp
            rw [if_neg h0, if_pos hp, if_neg h0, if_pos hp, if_neg hnm]; norm_num
          · by_cases hm : ω ∈ Sm
            · rw [if_neg h0, if_neg hp, if_pos hm, if_neg h0, if_neg hp, if_pos hm]; ring
            · simp [h0, hp, hm]
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      have hf0 : Finset.univ.filter (fun ω : Vec 8 => ω = 0) = {0} := by ext ω; simp
      rw [hf0, Finset.card_singleton]; simp only [x, yv]; norm_num; ring
    have hLH_eq : ∑ ω ∈ Finset.univ.erase (0 : Vec 8), |Hhat ω| =
        (Sp.card : ℝ) + t₂ * (Sm.card : ℝ) := by
      have hpt : ∀ ω ∈ Finset.univ.erase (0 : Vec 8), |Hhat ω| =
          (if ω ∈ Sp then (1 : ℝ) else 0) + (if ω ∈ Sm then t₂ else 0) := fun ω hω => by
        have h0 : ω ≠ 0 := Finset.ne_of_mem_erase hω
        simp only [Hhat, if_neg h0]
        by_cases hp : ω ∈ Sp
        · have hnm : ω ∉ Sm := Finset.disjoint_left.mp hdisj hp
          rw [if_pos hp, if_pos hp, if_neg hnm]; norm_num
        · by_cases hm : ω ∈ Sm
          · rw [if_neg hp, if_pos hm, if_neg hp, if_pos hm, zero_add, abs_neg, abs_of_pos ht₂]
          · simp [hp, hm]
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hfp : (Finset.univ.erase (0 : Vec 8)).filter (fun ω => ω ∈ Sp) = Sp := by
        ext ω; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => h.2, fun h => ⟨fun h0 => h0_not_Sp (h0 ▸ h), h⟩⟩
      have hfm : (Finset.univ.erase (0 : Vec 8)).filter (fun ω => ω ∈ Sm) = Sm := by
        ext ω; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => h.2, fun h => ⟨fun h0 => h0_not_Sm (h0 ▸ h), h⟩⟩
      rw [hfp, hfm, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
    have hlin_eq :
        8 * (x * 22 + t₂ * yv * 18 + c₀ * (sgn₀ * Wg0_val) / 256) -
          (8 * (2 : ℝ) ^ 4 + 8) / (2 : ℝ) ^ (2 * 4) * ((Sp.card : ℝ) + t₂ * (Sm.card : ℝ)) -
          56 * (x * 22 + t₂ * yv * 18 + c₀ * (sgn₀ * Wg0_val) / 256) / (2 : ℝ) ^ (2 * 4) =
        a * x + b * yv + d₀ := by
      simp only [a, b, d₀, x, yv]; norm_num; ring
    have hm1_eq : (x * 22 + t₂ * yv * 18 + c₀ * (sgn₀ * Wg0_val) / 256) ^ 2 / (2 : ℝ) ^ (2 * 4) =
        (p * x + q * yv + r₀) ^ 2 := by
      simp only [p, q, r₀]; norm_num; ring
    have hCdef_eq : (448 : ℝ) - 3136 / (2 : ℝ) ^ (2 * 4) = Cdef := by simp only [Cdef]; norm_num
    apply bessel_l2_deficit_contradiction (d := 4) (by omega) g w hwP hwS Hhat
    · rw [hμ₁_eq]; positivity
    · rw [hμ₁_eq, hLH_eq, hlin_eq]
      have ha_p : 0 < a := by simp only [a]; norm_num
      have hb_p : 0 < b := by simp only [b]; linarith
      have hd_nn : 0 ≤ d₀ := by simp only [d₀]; positivity
      nlinarith only [ha_p, hb_p, hd_nn, hx_nn, hyv_nn]
    · rw [hμ₁_eq, hμ₂_eq, hLH_eq, hlin_eq, hm1_eq, hCdef_eq]
      have hconv : ((a * x + b * yv + d₀) ^ 2 -
          Cdef * (x + t₂ ^ 2 * yv + c₀ ^ 2 / 256 - (p * x + q * yv + r₀) ^ 2)) -
          (F₀ + (gx₀ - gy₀) * (x - x₀) + gy₀ * ((x + yv) - (x₀ + y₀))) =
          (a * (x - x₀) + b * (yv - y₀)) ^ 2 + Cdef * (p * (x - x₀) + q * (yv - y₀)) ^ 2 := by
        simp only [F₀, gx₀, gy₀, lin₀, m1₀]; ring
      have hsq_nn : 0 ≤ (a * (x - x₀) + b * (yv - y₀)) ^ 2 +
          Cdef * (p * (x - x₀) + q * (yv - y₀)) ^ 2 := by
        have hCpos : 0 ≤ Cdef := by simp only [Cdef]; norm_num
        positivity
      have ht1 : 0 ≤ (gx₀ - gy₀) * (x - x₀) := mul_nonneg (le_of_lt hgxy) (by linarith only [hx_ge])
      have ht2 : 0 ≤ gy₀ * ((x + yv) - (x₀ + y₀)) := mul_nonneg (le_of_lt hgy₀) (by linarith only [hxy_ge])
      have hcomb : 0 < F₀ + (gx₀ - gy₀) * (x - x₀) + gy₀ * ((x + yv) - (x₀ + y₀)) :=
        add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hF₀ ht1) ht2
      exact sub_pos.mp (lt_of_lt_of_le hcomb (sub_nonneg.mp (hconv.symm ▸ hsq_nn)))
  -- Generic `m_+ + m_- ≥ 120` from `hTot_clean` (`61696 ≤ 512 * (Sp + Sm)` ⟹ `Sp + Sm ≥ 121 ≥ 120`)!
  have hxy_120 : (120 / 256 : ℝ) ≤ x + yv := by
    have hZ : (120 : ℤ) ≤ (Sp.card : ℤ) + (Sm.card : ℤ) := by norm_num at hTot_clean; omega
    have hR : (120 : ℝ) ≤ (Sp.card : ℝ) + (Sm.card : ℝ) := by exact_mod_cast hZ
    simp only [x, yv]; linarith
  -- Split by `r ≥ 3` vs `r = 2`!
  by_cases hr3 : 3 ≤ r
  · -- `r ≥ 3`: `2^(8 - r) ≤ 32 ⟹ wt P ≥ 112 ⟹ Sp.card ≥ 42`, `t₂ = 1/3, c₀ = 0`!
    have hpow32 : (2 : ℤ) ^ (8 - r) ≤ 32 := by
      have h1 : (2 : ℤ) ^ (8 - r) ≤ (2 : ℤ) ^ 5 := pow_le_pow_right₀ (by decide) (by omega)
      norm_num at h1; exact h1
    have hwt112 : (112 : ℤ) ≤ (wt P : ℤ) := by norm_num at hwt_lb; omega
    have hSp42 : (42 : ℤ) ≤ (Sp.card : ℤ) := by
      norm_num at hSp_lb; split_ifs at hSp_lb <;> omega
    have hx42 : (42 / 256 : ℝ) ≤ x := by
      have hR : (42 : ℝ) ≤ (Sp.card : ℝ) := by exact_mod_cast hSp42
      simp only [x]; linarith
    exact hbessel_d4 (1 / 3) 0 1 0 (42 / 256) (78 / 256) (by norm_num) (by norm_num) (by norm_num)
      (Or.inl rfl) (by norm_num) hx42 (by linarith) (by norm_num) (by norm_num) (by norm_num)
  · -- `r = 2`: `W P 0 ∈ {0, ±64}` ⟹ `wt P ∈ {96, 128, 160}`!
    have hr2_eq : r = 2 := by omega
    subst hr2_eq
    by_cases hwt128 : (128 : ℤ) ≤ (wt P : ℤ)
    · -- `wt P ≥ 128` ⟹ `Sp.card ≥ 48`, `t₂ = 1/3, c₀ = 0`!
      have hSp48 : (48 : ℤ) ≤ (Sp.card : ℤ) := by
        norm_num at hSp_lb; split_ifs at hSp_lb <;> omega
      have hx48 : (48 / 256 : ℝ) ≤ x := by
        have hR : (48 : ℝ) ≤ (Sp.card : ℝ) := by exact_mod_cast hSp48
        simp only [x]; linarith
      exact hbessel_d4 (1 / 3) 0 1 0 (48 / 256) (72 / 256) (by norm_num) (by norm_num) (by norm_num)
        (Or.inl rfl) (by norm_num) hx48 (by linarith) (by norm_num) (by norm_num) (by norm_num)
    · -- `wt P = 96` (`W P 0 = +64`)!
      have hWP0_eq : W P 0 = 256 - 2 * (wt P : ℤ) := by simpa using W_zero_eq P
      have hWP_64 : ∀ z : Vec 8, W P z = 0 ∨ |W P z| = 64 := fun z => by simpa using hWP_vals z
      have hwt96 : (wt P : ℤ) = 96 := by
        rcases hWP_64 0 with h0 | habs
        · omega
        · rcases eq_or_eq_neg_of_abs_eq habs with hp | hn <;> omega
      have hWP0_64 : W P 0 = 64 := by omega
      have hSP_dual : SP = ∑ z : Vec 8, W P z * sgn (g' z) := by
        rw [hSP_eq]
        change ∑ ω : Vec 8, sgn (P ω) * walsh (fun z => sgn (g' z)) ω = _
        rw [walsh_inner]; rfl
      -- Split on `SP < -768` vs `-768 ≤ SP`!
      by_cases hSP_lt : SP < -768
      · -- Branch A (`SP < -768`): prove `128 ∣ SP`, hence `SP ≤ -896`, hence `Sp.card + Sm.card ≥ 126`!
        have h128_SP : (128 : ℤ) ∣ SP := by
          set supp := Finset.univ.filter (fun z : Vec 8 => W P z ≠ 0)
          have hcard16 : supp.card = 16 := by
            have h1 : supp = Finset.univ.filter (fun z : Vec 8 => W P z ≠ 0) := by ext z; simp [supp]
            rw [h1]; simpa using hWP_card
          have hSP_supp : SP = ∑ z ∈ supp, W P z * sgn (g' z) := by
            rw [hSP_dual, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : Vec 8 => W P z ≠ 0)]
            have hz : ∑ z ∈ Finset.univ.filter (fun z : Vec 8 => ¬ W P z ≠ 0), W P z * sgn (g' z) = 0 :=
              Finset.sum_eq_zero fun z hz => by
                have := not_not.mp (Finset.mem_filter.mp hz).2; simp [this]
            rw [hz, add_zero]
          have hdvd_diff : (128 : ℤ) ∣ ∑ z ∈ supp, (W P z * sgn (g' z) - 64) := by
            refine Finset.dvd_sum fun z hz => ?_
            have hne : W P z ≠ 0 := (Finset.mem_filter.mp hz).2
            have habs : |W P z| = 64 := (hWP_64 z).resolve_left hne
            rcases eq_or_eq_neg_of_abs_eq habs with h | h <;>
              rcases zmod2_cases (g' z) with hg | hg <;>
              simp [h, hg, sgn_zero, sgn_one]
          rw [Finset.sum_sub_distrib, Finset.sum_const, hcard16, nsmul_eq_mul, ← hSP_supp] at hdvd_diff
          rcases hdvd_diff with ⟨t, ht⟩
          exact ⟨t + 8, by push_cast at ht; linarith⟩
        have hSP_le896 : SP ≤ -896 := by rcases h128_SP with ⟨t, ht⟩; omega
        have hTot126 : (126 : ℤ) ≤ (Sp.card : ℤ) + (Sm.card : ℤ) := by
          norm_num at hTot_lb; omega
        have hxy126 : (126 / 256 : ℝ) ≤ x + yv := by
          have hR : (126 : ℝ) ≤ (Sp.card : ℝ) + (Sm.card : ℝ) := by exact_mod_cast hTot126
          simp only [x, yv]; linarith
        rcases hWg'0 with hz | h8v
        · -- `W g' 0 = 0` (`W g 0 = -2`), `Sp.card ≥ 37`, `t₂ = 1/2, c₀ = 1/2, sgn₀ = -1`!
          have hSp37 : (37 : ℤ) ≤ (Sp.card : ℤ) := by
            rw [if_pos hz] at hSp_lb; norm_num at hSp_lb; omega
          have hx37 : (37 / 256 : ℝ) ≤ x := by
            have hR : (37 : ℝ) ≤ (Sp.card : ℝ) := by exact_mod_cast hSp37
            simp only [x]; linarith
          have hWg0 : (W g 0 : ℝ) = -2 := by
            have : W g 0 = -2 := by linarith [hWg_rel 0, hz]
            exact_mod_cast this
          exact hbessel_d4 (1 / 2) (1 / 2) (-1) (-2) (37 / 256) (89 / 256) (by norm_num) (by norm_num)
            (by norm_num) (Or.inr hWg0) (by norm_num) hx37 (by linarith) (by norm_num) (by norm_num) (by norm_num)
        · -- `W g' 0 = 8` (`W g 0 = +6`), `Sp.card ≥ 36`, `t₂ = 1/2, c₀ = 1, sgn₀ = +1`!
          have hSp36 : (36 : ℤ) ≤ (Sp.card : ℤ) := by
            rw [if_neg (by omega : W g' 0 ≠ 0)] at hSp_lb; norm_num at hSp_lb; omega
          have hx36 : (36 / 256 : ℝ) ≤ x := by
            have hR : (36 : ℝ) ≤ (Sp.card : ℝ) := by exact_mod_cast hSp36
            simp only [x]; linarith
          have hWg0 : (W g 0 : ℝ) = 6 := by
            have : W g 0 = 6 := by linarith [hWg_rel 0, h8v]
            exact_mod_cast this
          exact hbessel_d4 (1 / 2) 1 1 6 (36 / 256) (90 / 256) (by norm_num) (by norm_num)
            (by norm_num) (Or.inr hWg0) (by norm_num) hx36 (by linarith) (by norm_num) (by norm_num) (by norm_num)
      · -- Branch B (`-768 ≤ SP`): bounded dual `H z = (2/7) sgnR(g z) - (5/7)(W P z / 64)` + piecewise quadratic!
        push Not at hSP_lt
        let H : Vec 8 → ℝ := fun z => (2 / 7 : ℝ) * sgnR (g z) - (5 / 7 : ℝ) * ((W P z : ℝ) / 64)
        have hH_bd : ∀ z : Vec 8, |H z| ≤ 1 := fun z => by
          have hWP_le : |(W P z : ℝ)| ≤ 64 := by
            rcases hWP_64 z with h0 | habs
            · rw [h0]; norm_num
            · have : |(W P z : ℝ)| = 64 := by exact_mod_cast habs
              linarith
          have htri := abs_sub ((2 / 7 : ℝ) * sgnR (g z)) ((5 / 7 : ℝ) * ((W P z : ℝ) / 64))
          rw [abs_mul, abs_sgnR, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 7), mul_one,
            abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 7), abs_div,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 64)] at htri
          simp only [H]; linarith
        have hwalsh_H : ∀ ω : Vec 8,
            walshR H ω = (2 / 7 : ℝ) * ((W g' ω : ℝ) - 2) - (20 / 7 : ℝ) * sgnR (P ω) := fun ω => by
          have hWP_inv : walshR (fun z : Vec 8 => (W P z : ℝ)) ω = 256 * sgnR (P ω) := by
            have h1 : (fun z : Vec 8 => (W P z : ℝ)) = walshR (fun t : Vec 8 => sgnR (P t)) :=
              funext fun z => (walshR_sgn P z).symm
            rw [h1, walshR_walshR]; norm_num
          have h1 : walshR H ω = (2 / 7 : ℝ) * walshR (fun z => sgnR (g z)) ω -
              (5 / 448 : ℝ) * walshR (fun z => (W P z : ℝ)) ω := by
            simp only [H, walshR, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun z _ => by ring
          rw [h1, walshR_sgn, hWP_inv]
          have hrelR : (W g ω : ℝ) = (W g' ω : ℝ) - 2 := by exact_mod_cast hWg_rel ω
          rw [hrelR]; ring
        -- Pointwise linear majorant `|walshR H ω| ≤ maj ω` (with `maj 0 = 32/7` in both cases)!
        let maj : Vec 8 → ℝ := fun ω =>
          if P ω = 0 then (32 / 7 : ℝ) - (3 / 14 : ℝ) * (W g' ω : ℝ)
          else (16 / 7 : ℝ) + (2 / 7 : ℝ) * (W g' ω : ℝ)
        have hmaj_le : ∀ ω : Vec 8, |walshR H ω| ≤ maj ω := fun ω => by
          rw [hwalsh_H ω]; simp only [maj]
          rcases zmod2_cases (P ω) with hp | hp
          · rw [if_pos hp, hp, sgnR_zero]
            have hr := (hrange ω).1 hp
            have hlo : (-16 : ℝ) ≤ (W g' ω : ℝ) := by exact_mod_cast hr.1
            have hhi : (W g' ω : ℝ) ≤ 16 := by exact_mod_cast hr.2
            rw [abs_le]; constructor <;> linarith
          · rw [if_neg (by rw [hp]; decide), hp, sgnR_one]
            have hr := (hrange ω).2 hp
            have hlo : (-8 : ℝ) ≤ (W g' ω : ℝ) := by exact_mod_cast hr.1
            rw [abs_le]; constructor <;> linarith
        have hmaj_0 : maj 0 = 32 / 7 := by
          simp only [maj]
          rcases hWg'0 with hz | h8v
          · have hP0 : P 0 = 0 := by simp [P, hz]
            rw [if_pos hP0, hz]; norm_num
          · have hP0 : P 0 = 1 := by simp [P, h8v]
            rw [if_neg (by rw [hP0]; decide), h8v]; norm_num
        have hsum_maj : ∑ ω : Vec 8, maj ω = 960 - (SP : ℝ) / 4 := by
          have hrew : ∀ ω : Vec 8, maj ω =
              (32 / 7 : ℝ) - (if P ω = 1 then (16 / 7 : ℝ) else 0) +
              (1 / 28 : ℝ) * (W g' ω : ℝ) - (1 / 4 : ℝ) * (sgnR (P ω) * (W g' ω : ℝ)) := fun ω => by
            simp only [maj]
            rcases zmod2_cases (P ω) with hp | hp
            · rw [if_pos hp, if_neg (by rw [hp]; decide), hp, sgnR_zero]; ring
            · rw [if_neg (by rw [hp]; decide), if_pos hp, hp, sgnR_one]; ring
          simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul, ← Finset.mul_sum]
          have hwt_t : ∑ ω : Vec 8, (if P ω = 1 then (16 / 7 : ℝ) else 0) = (16 / 7 : ℝ) * 96 := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
            have hwtR : ((wt P : ℤ) : ℝ) = 96 := by exact_mod_cast hwt96
            change ((wt P : ℕ) : ℝ) * (16 / 7 : ℝ) = _
            have : ((wt P : ℕ) : ℝ) = 96 := by simpa using hwtR
            rw [this]; ring
          have hSumW : ∑ ω : Vec 8, (W g' ω : ℝ) = 256 := by
            have hs := sum_W g'
            rw [hg'0, sgn_zero, mul_one] at hs
            have hR : ((∑ ω : Vec 8, W g' ω : ℤ) : ℝ) = (((2 : ℤ) ^ 8 : ℤ) : ℝ) := by exact_mod_cast hs
            simpa using hR
          have hSumSP : ∑ ω : Vec 8, sgnR (P ω) * (W g' ω : ℝ) = (SP : ℝ) := by
            rw [hSP_eq]; simp only [Int.cast_sum, Int.cast_mul, sgnR]
          rw [hwt_t, hSumW, hSumSP]; norm_num; ring
        have hHabs_ub : ∑ ω ∈ Finset.univ.erase (0 : Vec 8), |walshR H ω| ≤ 6688 / 7 - (SP : ℝ) / 4 := by
          have hle := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ.erase (0 : Vec 8)) => hmaj_le ω
          have hsp := Finset.add_sum_erase Finset.univ maj (Finset.mem_univ (0 : Vec 8))
          linarith only [hle, hsp, hmaj_0, hsum_maj]
        -- Exact `∑ z, |sgnR (g z) - H z| = 256 - (512/7 - (5/448)*(SP - 128))`!
        have hL1_g : ∑ z : Vec 8, |sgnR (g z) - H z| =
            256 - ((512 / 7 : ℝ) - (5 / 448 : ℝ) * ((SP : ℝ) - 128)) := by
          have hpt : ∀ z : Vec 8, |sgnR (g z) - H z| = 1 - sgnR (g z) * H z := fun z => by
            have hbd := abs_le.mp (hH_bd z)
            rcases zmod2_cases (g z) with hg | hg
            · rw [hg, sgnR_zero, one_mul, abs_of_nonneg (by linarith)]
            · rw [hg, sgnR_one]
              have : -1 - H z = -(1 + H z) := by ring
              rw [this, abs_neg, abs_of_nonneg (by linarith)]; ring
          simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_vec,
            nsmul_eq_mul, mul_one]
          have hdot : ∑ z : Vec 8, sgnR (g z) * H z =
              (512 / 7 : ℝ) - (5 / 448 : ℝ) * ((SP : ℝ) - 128) := by
            have hrew : ∀ z : Vec 8, sgnR (g z) * H z =
                (2 / 7 : ℝ) - (5 / 448 : ℝ) * (sgnR (g z) * (W P z : ℝ)) := fun z => by
              simp only [H]; have hsq := sgnR_mul_self (g z)
              linear_combination (2 / 7 : ℝ) * hsq
            simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_vec,
              nsmul_eq_mul, ← Finset.mul_sum]
            have hsg_WP : ∑ z : Vec 8, sgnR (g z) * (W P z : ℝ) = (SP : ℝ) - 128 := by
              have hdiff : ∀ z : Vec 8, sgnR (g z) * (W P z : ℝ) =
                  (W P z : ℝ) * sgnR (g' z) - (if z = 0 then (128 : ℝ) else 0) := fun z => by
                by_cases hz : z = 0
                · subst hz
                  have hg0 : g 0 = 1 := by
                    have h1 : g 0 + 1 = 0 := by simpa [g'] using hg'0
                    rcases zmod2_cases (g 0) with h | h
                    · rw [h] at h1; exact absurd h1 (by decide)
                    · exact h
                  rw [if_pos rfl, hg0, hg'0, sgnR_one, sgnR_zero]
                  have h64 : (W P 0 : ℝ) = 64 := by exact_mod_cast hWP0_64
                  rw [h64]; norm_num
                · rw [if_neg hz, sub_zero]; simp only [g', if_neg hz, add_zero, mul_comm]
              simp_rw [hdiff, Finset.sum_sub_distrib]
              have h0t : ∑ z : Vec 8, (if z = 0 then (128 : ℝ) else 0) = 128 := by simp
              have hSP_R : ∑ z : Vec 8, (W P z : ℝ) * sgnR (g' z) = (SP : ℝ) := by
                have := (by exact_mod_cast hSP_dual : (SP : ℝ) = ((∑ z : Vec 8, W P z * sgn (g' z) : ℤ) : ℝ))
                simpa [sgnR] using this.symm
              rw [h0t, hSP_R]
            rw [hsg_WP]; norm_num
          rw [hdot]; norm_num
        -- Apply `dual_l1_bound` and `zero_mean_l2_from_l1_d4`!
        have hdual := dual_l1_bound (fun z => sgnR (g z)) H w 8 ((2 : ℝ) ^ 4 * 8 + 8)
          (by norm_num) (by norm_num) hwP.1 hwP.2.1 hwP.2.2
        have hl1_eq : ∑ z : Vec 8, sgnR (g z) * w z = ∑ z : Vec 8, |w z| :=
          Finset.sum_congr rfl fun z _ => (abs_eq_sgnR_mul_of_hasSign hwS z).symm
        rw [hl1_eq, hL1_g] at hdual
        have hSPR : (-768 : ℝ) ≤ (SP : ℝ) := by exact_mod_cast hSP_lt
        have hl1_ub : ∑ z : Vec 8, |w z| ≤ 13947 / 7 := by
          norm_num at hdual hHabs_ub
          linarith only [hdual, hHabs_ub, hSPR]
        exact zero_mean_l2_from_l1_d4 w hwP.1 hwP.2.1 hl1_ub

/-! ### Theorem 3: Complete Real-Valued Elimination of ALL Class `IIa` Across ALL `d ≥ 4` -/

/-- **Theorem 3 (Complete Real-Valued Elimination of Class `IIa`, All `d ≥ 4`)**:
    For EVERY `d ≥ 4` (`2n ≥ 14`), EVERY odd-weight Class `IIa` sign pattern `g : Vec (2*d) → ZMod 2`
    with canonical flip `g' := g ⊕ δ_{x₀}` satisfying `∀ ω, 8 ∣ W g' ω`, `|W g 0| ∈ {2, 6}`,
    and `∀ ω, |W g ω| ≤ 2^d + 6`, and EVERY REAL vector `w ∈ 𝒫_d(8, 8)` sign-compatible with `g`:
      `448 < ∑ z, ((8 : ℝ)^2 - (w z)^2)`. -/
theorem e2n_minus_3_class_IIa_complete {d : ℕ} (hd : 4 ≤ d)
    (g : Vec (2 * d) → ZMod 2) (x₀ : Vec (2 * d))
    (h8 : ∀ ω : Vec (2 * d), (8 : ℤ) ∣ W (fun z => g z + if z = x₀ then 1 else 0) ω)
    (hW0_g : |W g 0| = 2 ∨ |W g 0| = 6)
    (hW_g : ∀ ω : Vec (2 * d), |W g ω| ≤ (2 : ℤ) ^ d + 6)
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
  have h8₁ : ∀ ω : Vec (2 * d), (8 : ℤ) ∣ W (fun z => g₁ z + if z = 0 then 1 else 0) ω := fun ω => by
    rw [hg'₁_eq, W_translate (fun y => g y + if y = x₀ then 1 else 0) x₀ ω]
    exact dvd_mul_of_dvd_right (h8 ω) _
  have hW0₁ : |W g₁ 0| = 2 ∨ |W g₁ 0| = 6 := by
    have : W g₁ 0 = W g 0 := by simp [g₁, W_translate, zero_dotProduct, sgn_zero]
    rw [this]; exact hW0_g
  have hW₁ : ∀ ω : Vec (2 * d), |W g₁ ω| ≤ (2 : ℤ) ^ d + 6 := fun ω => by
    simp only [g₁, W_translate, abs_mul, abs_sgn, one_mul]; exact hW_g ω
  -- Step 2: Normalize `g₂' 0 = 0` (negating `(g₁, w₁)` if `g₁' 0 = 1`)!
  suffices hnorm : ∀ (g₂ : Vec (2 * d) → ZMod 2) (w₂ : Vec (2 * d) → ℝ),
      (fun z => g₂ z + if z = 0 then 1 else 0) 0 = 0 →
      (∀ ω : Vec (2 * d), (8 : ℤ) ∣ W (fun z => g₂ z + if z = 0 then 1 else 0) ω) →
      (|W g₂ 0| = 2 ∨ |W g₂ 0| = 6) →
      (∀ ω : Vec (2 * d), |W g₂ ω| ≤ (2 : ℤ) ^ d + 6) →
      InPolytope d 8 8 w₂ → HasSign g₂ w₂ →
      448 < ∑ z : Vec (2 * d), ((8 : ℝ) ^ 2 - (w₂ z) ^ 2) by
    rcases zmod2_cases ((fun z : Vec (2 * d) => g₁ z + if z = 0 then 1 else 0) 0) with h0 | h1
    · exact hnorm g₁ w₁ h0 h8₁ hW0₁ hW₁ hw₁P hw₁S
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
      have hW₂_eq : ∀ ω : Vec (2 * d), W g₂ ω = -W g₁ ω := fun ω => by
        simp only [g₂, W_add_const, sgn_one]; ring
      refine hnorm g₂ w₂ ?_ ?_ ?_ ?_ (inPolytope_neg hw₁P) (hasSign_neg hw₁S)
      · simp only [g₂, ↓reduceIte]
        have h1' : g₁ 0 + 1 = 1 := by simpa using h1
        rw [h1']; decide
      · intro ω; rw [hW'₂ ω]; exact dvd_neg.mpr (h8₁ ω)
      · rw [hW₂_eq 0, abs_neg]; exact hW0₁
      · intro ω; rw [hW₂_eq ω, abs_neg]; exact hW₁ ω
  -- Step 3: Dispatch `d ≥ 5` vs `d = 4`!
  intro g₂ w₂ hg'0 h8₂ hW0₂ hW₂ hw₂P hw₂S
  by_cases hd5 : 5 ≤ d
  · exact e2n_minus_3_class_IIa_d_ge_5 hd5 g₂ hg'0 h8₂ hW0₂ hW₂ w₂ hw₂P hw₂S
  · have hd4 : d = 4 := by omega
    subst hd4
    exact e2n_minus_3_class_IIa_d4 g₂ hg'0 h8₂ hW0₂ (by simpa using hW₂) w₂ hw₂P hw₂S

end E2nMinus3
