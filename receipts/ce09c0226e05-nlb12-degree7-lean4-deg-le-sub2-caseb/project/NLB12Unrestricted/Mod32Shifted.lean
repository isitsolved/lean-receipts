import E9Elimination.Walsh
import E9Elimination.Quadratic
import E9Elimination.Balanced2nMain
import NLB12Unrestricted.PoissonRM

/-!
# Universal Mod-32 Shifted-`M` Phase Inequality and Case B Eliminations (Theorems 3 & 4)

This module proves:
1. **Theorem 3 (`caseB_mod32_phase_correlation`)**: For EVERY `n ≥ 4` and EVERY balanced
   `f : Vec (2*n) → ZMod 2` in Case B (`∀ ω, 8 ∣ W f ω` and `∀ ω, |W f ω| ≤ 2^n + 8`),
   defining `Q_B f ω := (W f ω / 8) mod 2` and `R3_B f ω := ((W f ω / 8 - (Q_B f ω).val) / 2) mod 2`:
   - `|W f ω - 8 * sM n * sgn (R3_B f ω)| ≤ 2^n` on every `ω` with `Q_B f ω = 1`, and
   - `D_0 + 64 * wt (Q_B f) ≤ 16 * ∑_{Q_B f ω = 1} W f ω * sM n * sgn (R3_B f ω)`.
2. **Theorem 4a (`caseB_Q_zero_impossible`)**: For EVERY `n ≥ 4`, `∀ ω, 16 ∣ W f ω` is
   incompatible with `|W f ω| ≤ 2^n + 8`.
3. **Theorem 4b (`caseB_linearQ_quadR3_low_rank_impossible`)**: For EVERY `n ≥ 4`, in Case B
   with linear `Q_B f` and quadratic `R3_B f` on `Q_B f = 1` of half-rank `r_q`,
   `2^(n - 1) + 16 ≤ 8 * 2^(r_q)`. In particular:
   - `r_q ≤ 1` is impossible for ALL `n ≥ 4`,
   - **`r_q ≤ 2` is impossible for ALL `n ≥ 6` (`2n ≥ 12`)** (eliminating the spectral class
     of Dobbertin's `2n = 8, 10` extremizers!),
   - **`caseB_linearQ_nonplateaued_r3_12var_impossible`**: at `2n = 12`, `r_q = 3` is ALSO
     impossible whenever `¬ ∀ ω, Q_B f ω = 0 → 64 ∣ W f ω`!
   - **`caseB_linearQ_nonzero_R3_0_impossible`**: for ALL `n ≥ 5`, if `R3_B f` restricted to
     `Q_B f = 0` is nonzero quadratic, then ALL `r_q ≤ n - 2` are impossible!
4. **Theorem 4c (`caseB_affineR3_low_rankQ_impossible`)**: For general Case B (arbitrary
   quadratic `Q_B f` of half-rank `r`) with affine `R3_B f` on `Q_B f = 1`:
   - `r ≤ 1` is impossible for ALL `n ≥ 4`,
   - **`r = 2` (polar rank 4, all types) is impossible for ALL `n ≥ 6` (`2n ≥ 12`)**!
-/

open Finset BigOperators
open E9Elimination

namespace NLB12Unrestricted

/-- The mod-16 bit `Q_B f ω = (W f ω / 8) mod 2` in Case B (`8 ∣ W f`). -/
def Q_B {m : ℕ} (f : Vec m → ZMod 2) (ω : Vec m) : ZMod 2 :=
  ((W f ω / 8 : ℤ) : ZMod 2)

/-- The mod-32 bit `R3_B f ω = ((W f ω / 8 - (Q_B f ω).val) / 2) mod 2` in Case B. -/
def R3_B {m : ℕ} (f : Vec m → ZMod 2) (ω : Vec m) : ZMod 2 :=
  (((W f ω / 8 - ((Q_B f ω).val : ℤ)) / 2 : ℤ) : ZMod 2)

/-- Sign factor `sM n = -1` for `n = 4` (`2^4 ≡ 16 [32]`) and `+1` for `n ≥ 5` (`32 ∣ 2^n`). -/
def sM (n : ℕ) : ℤ := if n = 4 then -1 else 1

lemma sM_sq (n : ℕ) : (sM n) ^ 2 = 1 := by
  simp only [sM]; split_ifs <;> decide

lemma abs_sM (n : ℕ) : |sM n| = 1 := by
  simp only [sM]; split_ifs <;> decide

/-- In Case B (`8 ∣ W f`), `Q_B f` is automatically quadratic with `Q_B f 0 = 0` (for `m ≥ 4`). -/
lemma caseB_Q_isQuadratic {m : ℕ} (hm : 4 ≤ m) (f : Vec m → ZMod 2)
    (hbal : IsBalanced f) (h8 : ∀ ω : Vec m, (8 : ℤ) ∣ W f ω) :
    IsQuadratic (Q_B f) ∧ Q_B f 0 = 0 := by
  constructor
  · intro a u₁ u₂ u₃
    have h16 := W_third_diff_mod_sixteen hm f a u₁ u₂ u₃
    have hdiv8 : ∀ ω : Vec m, 8 * (W f ω / 8) = W f ω := fun ω => Int.mul_ediv_cancel' (h8 ω)
    have h2dvd : (2 : ℤ) ∣ ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
        (W f (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) / 8) := by
      rcases h16 with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hmul : 8 * ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
          (W f (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) / 8) =
          ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2,
            W f (a + c₁ • u₁ + c₂ • u₂ + c₃ • u₃) := by
        simp_rw [Finset.mul_sum, hdiv8]
      linarith
    simp only [Q_B, ← Int.cast_sum]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast h2dvd
  · simp [Q_B, show W f 0 = 0 from hbal]

/-- Pointwise shifted-`M` bound in Case B (`n ≥ 4`):
    - On `Q_B f ω = 0`: `16 ∣ W f ω` and `|W f ω| ≤ 2^n`.
    - On `Q_B f ω = 1`: `|W f ω - 8 * sM n * sgn (R3_B f ω)| ≤ 2^n`. -/
lemma caseB_mod32_pointwise {n : ℕ} (hn : 4 ≤ n) (f : Vec (2 * n) → ZMod 2)
    (h8 : ∀ ω, (8 : ℤ) ∣ W f ω) (hbd : ∀ ω, |W f ω| ≤ (2 : ℤ) ^ n + 8) (ω : Vec (2 * n)) :
    (Q_B f ω = 0 → (16 : ℤ) ∣ W f ω ∧ |W f ω| ≤ (2 : ℤ) ^ n) ∧
    (Q_B f ω = 1 → |W f ω - 8 * sM n * sgn (R3_B f ω)| ≤ (2 : ℤ) ^ n) := by
  have h16_2n : (16 : ℤ) ∣ (2 : ℤ) ^ n := by
    have : (2 : ℤ) ^ n = 16 * (2 : ℤ) ^ (n - 4) := by
      calc (2 : ℤ) ^ n = (2 : ℤ) ^ (4 + (n - 4)) := by rw [Nat.add_sub_of_le hn]
        _ = 16 * (2 : ℤ) ^ (n - 4) := by rw [pow_add]; norm_num
    exact ⟨(2 : ℤ) ^ (n - 4), this⟩
  have hmul8 := Int.mul_ediv_cancel' (h8 ω)
  set a := W f ω / 8
  have hW : W f ω = 8 * a := hmul8.symm
  have habd := hbd ω
  rw [hW] at habd
  constructor
  · intro hq0
    have h2a : (2 : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp hq0
    rcases h2a with ⟨t, ht⟩
    have h16W : (16 : ℤ) ∣ W f ω := ⟨t, by linarith⟩
    refine ⟨h16W, ?_⟩
    rcases h16_2n with ⟨q, hq⟩
    rw [hW, ht, hq]
    rw [ht, hq] at habd
    rw [abs_le] at habd ⊢
    omega
  · intro hq1
    -- `a` is odd, so `a - 1 = 2 * b` where `(b : ZMod 2) = R3_B f ω`!
    have ha_odd : (2 : ℤ) ∣ (a - 1) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (a - 1) 2).mp
      push_cast
      have : (a : ZMod 2) = 1 := hq1
      rw [this]; decide
    set b := (a - 1) / 2
    have ha_eq : a = 2 * b + 1 := by
      have := Int.mul_ediv_cancel' ha_odd; linarith
    have hR3 : R3_B f ω = (b : ZMod 2) := by
      simp only [R3_B, hq1, ZMod.val_one, Nat.cast_one]
      rfl
    have hW_eq : W f ω = 16 * b + 8 := by linarith
    rw [hW_eq, hR3]
    by_cases hn4 : n = 4
    · subst hn4
      simp only [sM, ↓reduceIte]
      rw [ha_eq] at habd
      rw [abs_le] at habd
      rcases zmod2_cases (b : ZMod 2) with hb0 | hb1
      · have h2b : (2 : ℤ) ∣ b := (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mp hb0
        rcases h2b with ⟨t, ht⟩
        rw [hb0, sgn_zero, abs_le]; norm_num at habd ⊢; omega
      · have h2b : (2 : ℤ) ∣ (b - 1) := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd (b - 1) 2).mp
          push_cast; rw [hb1]; decide
        rcases h2b with ⟨t, ht⟩
        rw [hb1, sgn_one, abs_le]; norm_num at habd ⊢; omega
    · have hn5 : 5 ≤ n := by omega
      have h32_2n : (32 : ℤ) ∣ (2 : ℤ) ^ n := by
        have : (2 : ℤ) ^ n = 32 * (2 : ℤ) ^ (n - 5) := by
          calc (2 : ℤ) ^ n = (2 : ℤ) ^ (5 + (n - 5)) := by rw [Nat.add_sub_of_le hn5]
            _ = 32 * (2 : ℤ) ^ (n - 5) := by rw [pow_add]; norm_num
        exact ⟨(2 : ℤ) ^ (n - 5), this⟩
      rcases h32_2n with ⟨q, hq⟩
      simp only [sM, hn4, ↓reduceIte]
      rw [ha_eq, hq] at habd
      rw [hq, abs_le]
      rw [abs_le] at habd
      rcases zmod2_cases (b : ZMod 2) with hb0 | hb1
      · have h2b : (2 : ℤ) ∣ b := (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mp hb0
        rcases h2b with ⟨t, ht⟩
        rw [hb0, sgn_zero]; omega
      · have h2b : (2 : ℤ) ∣ (b - 1) := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd (b - 1) 2).mp
          push_cast; rw [hb1]; decide
        rcases h2b with ⟨t, ht⟩
        rw [hb1, sgn_one]; omega

/-- **Theorem 3 (Universal Mod-32 Shifted-`M` Phase Correlation Inequality, ALL `n ≥ 4`)**:
    For EVERY balanced `f : Vec (2*n) → ZMod 2` in Case B (`8 ∣ W f`, `|W f| ≤ 2^n + 8`):
    `(∑_{Q_B f ω = 0} (2^(2n) - (W f ω)^2)) + 64 * wt (Q_B f) ≤ 16 * ∑_{Q_B f ω = 1} W f ω * sM n * sgn (R3_B f ω)`. -/
theorem caseB_mod32_phase_correlation {n : ℕ} (hn : 4 ≤ n)
    (f : Vec (2 * n) → ZMod 2) (h8 : ∀ ω, (8 : ℤ) ∣ W f ω)
    (hbd : ∀ ω, |W f ω| ≤ (2 : ℤ) ^ n + 8) :
    (∑ ω ∈ Finset.univ.filter (fun ω : Vec (2 * n) => Q_B f ω = 0),
        ((2 : ℤ) ^ (2 * n) - (W f ω) ^ 2)) + 64 * (wt (Q_B f) : ℤ) ≤
    16 * ∑ ω ∈ Finset.univ.filter (fun ω : Vec (2 * n) => Q_B f ω = 1),
        W f ω * sM n * sgn (R3_B f ω) := by
  let S0 := Finset.univ.filter (fun ω : Vec (2 * n) => Q_B f ω = 0)
  let S1 := Finset.univ.filter (fun ω : Vec (2 * n) => Q_B f ω = 1)
  have hS1_eq : Finset.univ.filter (fun ω : Vec (2 * n) => ¬ Q_B f ω = 0) = S1 := by
    ext ω; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod2_cases (Q_B f ω) with h | h <;> rw [h] <;> decide
  have hpart :
      (∑ ω ∈ S0, (W f ω) ^ 2) + (∑ ω ∈ S1, (W f ω) ^ 2) = (2 : ℤ) ^ (4 * n) := by
    rw [← hS1_eq, Finset.sum_filter_add_sum_filter_not, parseval_W]
    congr 1; ring
  have hcard_part : (S0.card : ℤ) + (S1.card : ℤ) = (2 : ℤ) ^ (2 * n) := by
    have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Vec (2 * n)))
      (fun ω => Q_B f ω = 0) (fun _ => (1 : ℤ))
    rw [hS1_eq] at h1
    simpa [S0, S1, card_vec] using h1
  -- Pointwise shifted-`M` squared inequality on `S1`:
  have hS1_ineq :
      ∑ ω ∈ S1, ((W f ω) ^ 2 - 16 * (W f ω * sM n * sgn (R3_B f ω)) + 64) ≤
      (S1.card : ℤ) * (2 : ℤ) ^ (2 * n) := by
    calc ∑ ω ∈ S1, ((W f ω) ^ 2 - 16 * (W f ω * sM n * sgn (R3_B f ω)) + 64)
        = ∑ ω ∈ S1, (W f ω - 8 * sM n * sgn (R3_B f ω)) ^ 2 := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          have h1 := sM_sq n
          have h2 := sgn_sq (R3_B f ω)
          linear_combination -64 * (sM n) ^ 2 * h2 - 64 * h1
      _ ≤ ∑ _ω ∈ S1, (2 : ℤ) ^ (2 * n) := by
          refine Finset.sum_le_sum fun ω hω => ?_
          have hpt := (caseB_mod32_pointwise hn f h8 hbd ω).2 (Finset.mem_filter.mp hω).2
          rw [← sq_abs]
          calc |W f ω - 8 * sM n * sgn (R3_B f ω)| ^ 2
              ≤ ((2 : ℤ) ^ n) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hpt 2
            _ = (2 : ℤ) ^ (2 * n) := by rw [← pow_mul, mul_comm]
      _ = (S1.card : ℤ) * (2 : ℤ) ^ (2 * n) := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul] at hS1_ineq
  have hD0_eq :
      ∑ ω ∈ S0, ((2 : ℤ) ^ (2 * n) - (W f ω) ^ 2) =
      (S0.card : ℤ) * (2 : ℤ) ^ (2 * n) - ∑ ω ∈ S0, (W f ω) ^ 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have h4n : (2 : ℤ) ^ (4 * n) = (2 : ℤ) ^ (2 * n) * (2 : ℤ) ^ (2 * n) := by
    rw [← pow_add]; congr 1; ring
  have hwt_eq : (S1.card : ℤ) = (wt (Q_B f) : ℤ) := rfl
  nlinarith

/-! ### Theorem 4a: Case B `Q ≡ 0` (`16 ∣ W f`) Impossible for ALL `n ≥ 4` -/

/-- **Theorem 4a (`caseB_Q_zero_impossible`)**:
    For every `n ≥ 4`, no balanced `f : Vec (2*n) → ZMod 2` can satisfy `16 ∣ W f ω` and
    `|W f ω| ≤ 2^n + 8` everywhere. -/
theorem caseB_Q_zero_impossible {n : ℕ} (hn : 4 ≤ n)
    (f : Vec (2 * n) → ZMod 2) (hbal : IsBalanced f)
    (h16 : ∀ ω : Vec (2 * n), (16 : ℤ) ∣ W f ω)
    (hbd : ∀ ω : Vec (2 * n), |W f ω| ≤ (2 : ℤ) ^ n + 8) : False := by
  have h8 : ∀ ω, (8 : ℤ) ∣ W f ω := fun ω => dvd_trans (by decide) (h16 ω)
  have hQ0 : ∀ ω, Q_B f ω = 0 := fun ω => by
    simp only [Q_B]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    rcases h16 ω with ⟨t, ht⟩
    exact ⟨t, by omega⟩
  have hle : ∀ ω, |W f ω| ≤ (2 : ℤ) ^ n := fun ω =>
    ((caseB_mod32_pointwise hn f h8 hbd ω).1 (hQ0 ω)).2
  have hsum_le : ∑ ω : Vec (2 * n), (W f ω) ^ 2 ≤ ((2 : ℤ) ^ (2 * n) - 1) * (2 : ℤ) ^ (2 * n) := by
    have hsplit : ∑ ω : Vec (2 * n), (W f ω) ^ 2 =
        (W f 0) ^ 2 + ∑ ω ∈ Finset.univ.erase 0, (W f ω) ^ 2 :=
      (Finset.add_sum_erase Finset.univ (fun ω => (W f ω) ^ 2) (Finset.mem_univ 0)).symm
    rw [hsplit, show W f 0 = 0 from hbal, zero_pow (by decide), zero_add]
    calc ∑ ω ∈ Finset.univ.erase 0, (W f ω) ^ 2
        ≤ ∑ _ω ∈ Finset.univ.erase (0 : Vec (2 * n)), (2 : ℤ) ^ (2 * n) := by
          refine Finset.sum_le_sum fun ω _ => ?_
          rw [← sq_abs]
          calc |W f ω| ^ 2 ≤ ((2 : ℤ) ^ n) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hle ω) 2
            _ = (2 : ℤ) ^ (2 * n) := by rw [← pow_mul, mul_comm]
      _ = ((2 : ℤ) ^ (2 * n) - 1) * (2 : ℤ) ^ (2 * n) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
            Finset.card_univ, card_vec, nsmul_eq_mul]
          have h1 : 1 ≤ 2 ^ (2 * n) := Nat.one_le_pow _ _ (by decide)
          rw [Nat.cast_sub h1]; simp
  have hp := parseval_W f
  have h4n : (2 : ℤ) ^ (2 * (2 * n)) = (2 : ℤ) ^ (2 * n) * (2 : ℤ) ^ (2 * n) := by
    rw [← pow_add]; congr 1; ring
  have hpos : (0 : ℤ) < (2 : ℤ) ^ (2 * n) := by positivity
  nlinarith

/-! ### Helper: Exact Walsh L¹ norm of ANY quadratic function `q : Vec m → ZMod 2` (even `q 0 ≠ 0`) -/

/-- For any quadratic `q : Vec m → ZMod 2` (with arbitrary constant term `q 0`), its Walsh L¹ norm
    is `2^(m + r)` for its unique half-rank `r` (`2*r ≤ m`). -/
lemma quadratic_l1_of_normal_form {m r : ℕ} (hr : 2 * r ≤ m) (q : Vec m → ZMod 2)
    (e0 : (Vec r × Vec r × Vec (m - 2 * r)) ≃ₗ[ZMod 2] Vec m)
    (α β : Vec r) (γ : Vec (m - 2 * r)) (c₀ : ZMod 2)
    (hq_eq : ∀ x y z, q (e0 (x, y, z)) = dotProduct x y + dotProduct α x + dotProduct β y + dotProduct γ z + c₀) :
    (∑ ω : Vec m, |W q ω|) = (2 : ℤ) ^ (m + r) := by
  let q0 : Vec m → ZMod 2 := fun v => q v + c₀
  have hq0_eq : ∀ x y z, q0 (e0 (x, y, z)) = dotProduct x y + dotProduct α x + dotProduct β y + dotProduct γ z := by
    intro x y z; simp only [q0, hq_eq]; rw [add_assoc, zmod2_add_self, add_zero]
  have hWabs : ∀ ω : Vec m, |W q ω| = |W q0 ω| := by
    intro ω
    have hq_shift : q = fun v => q0 v + c₀ := by
      ext v; simp only [q0, add_assoc, zmod2_add_self, add_zero]
    rw [hq_shift, W_add_const, abs_mul, abs_sgn, one_mul]
  simp_rw [hWabs]
  -- Compute `∑ ω, |W q0 ω| = 2^(m + r)` via the adjoint of `e0` (identical to `quadratic_classify_odd`)!
  let adj : Vec m →ₗ[ZMod 2] (Vec r × Vec r × Vec (m - 2 * r)) :=
    { toFun := fun ω =>
        (fun i => dotProduct ω (e0 (Pi.single i 1, 0, 0)),
         fun i => dotProduct ω (e0 (0, Pi.single i 1, 0)),
         fun i => dotProduct ω (e0 (0, 0, Pi.single i 1)))
      map_add' := fun ω₁ ω₂ => by ext i <;> simp [add_dotProduct]
      map_smul' := fun c ω => by ext i <;> simp [smul_dotProduct] }
  have hadj_dot : ∀ (ω : Vec m) (x y : Vec r) (z : Vec (m - 2 * r)),
      dotProduct ω (e0 (x, y, z)) =
        dotProduct (adj ω).1 x + dotProduct (adj ω).2.1 y + dotProduct (adj ω).2.2 z := by
    intro ω x y z
    have hsplit : (x, y, z) = (x, 0, 0) + (0, y, 0) + (0, 0, z) := by ext <;> simp
    have h1 : dotProduct ω (e0 (x, 0, 0)) = dotProduct (adj ω).1 x := by
      have hsum : (x, (0 : Vec r), (0 : Vec (m - 2 * r))) =
          ∑ i : Fin r, x i • (Pi.single i (1 : ZMod 2), (0 : Vec r), (0 : Vec (m - 2 * r))) := by
        ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      rw [hsum, map_sum, dotProduct_sum]
      simp_rw [map_smul, dotProduct_smul, smul_eq_mul]
      simp only [dotProduct, adj, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h2 : dotProduct ω (e0 (0, y, 0)) = dotProduct (adj ω).2.1 y := by
      have hsum : ((0 : Vec r), y, (0 : Vec (m - 2 * r))) =
          ∑ i : Fin r, y i • ((0 : Vec r), Pi.single i (1 : ZMod 2), (0 : Vec (m - 2 * r))) := by
        ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      rw [hsum, map_sum, dotProduct_sum]
      simp_rw [map_smul, dotProduct_smul, smul_eq_mul]
      simp only [dotProduct, adj, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h3 : dotProduct ω (e0 (0, 0, z)) = dotProduct (adj ω).2.2 z := by
      have hsum : ((0 : Vec r), (0 : Vec r), z) =
          ∑ i : Fin (m - 2 * r), z i • ((0 : Vec r), (0 : Vec r), Pi.single i (1 : ZMod 2)) := by
        ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      rw [hsum, map_sum, dotProduct_sum]
      simp_rw [map_smul, dotProduct_smul, smul_eq_mul]
      simp only [dotProduct, adj, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hsplit, map_add, map_add, dotProduct_add, dotProduct_add, h1, h2, h3]
  have hadj_bij : Function.Bijective adj := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro ω hω; ext i
      have hdot : dotProduct ω (Pi.single i 1) = 0 := by
        rcases e0.surjective (Pi.single i 1) with ⟨⟨x, y, z⟩, hxyz⟩
        rw [← hxyz, hadj_dot, hω]; simp
      simpa [dotProduct_single] using hdot
    · simp only [Fintype.card_prod, card_vec]
      rw [← pow_add, ← pow_add]; congr 1; omega
  let eAdj : Vec m ≃ (Vec r × Vec r × Vec (m - 2 * r)) := Equiv.ofBijective adj hadj_bij
  have hWQ_eval : ∀ ω : Vec m,
      W q0 ω =
        (2 : ℤ) ^ r * sgn (dotProduct (α + (adj ω).1) (β + (adj ω).2.1)) *
          (if γ + (adj ω).2.2 = 0 then (2 : ℤ) ^ (m - 2 * r) else 0) := by
    intro ω
    simp only [W, walsh]
    rw [← Equiv.sum_comp e0.toEquiv]
    simp only [LinearEquiv.coe_toEquiv, Fintype.sum_prod_type]
    have hterm : ∀ (x y : Vec r) (z : Vec (m - 2 * r)),
        sgn (q0 (e0 (x, y, z))) * sgn (dotProduct ω (e0 (x, y, z))) =
        sgn (dotProduct x y + dotProduct (α + (adj ω).1) x + dotProduct (β + (adj ω).2.1) y) *
          sgn (dotProduct (γ + (adj ω).2.2) z) := by
      intro x y z
      rw [hq0_eq, hadj_dot, ← sgn_add, ← sgn_add]
      congr 1; simp only [add_dotProduct]; ring
    simp_rw [hterm]
    have hfac :
        (∑ x : Vec r, ∑ y : Vec r, ∑ z : Vec (m - 2 * r),
          sgn (dotProduct x y + dotProduct (α + (adj ω).1) x + dotProduct (β + (adj ω).2.1) y) *
            sgn (dotProduct (γ + (adj ω).2.2) z)) =
        (∑ x : Vec r, ∑ y : Vec r,
          sgn (dotProduct x y + dotProduct (α + (adj ω).1) x + dotProduct (β + (adj ω).2.1) y)) *
        (∑ z : Vec (m - 2 * r), sgn (dotProduct (γ + (adj ω).2.2) z)) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hfac, sum_sgn_hyperbolic, sum_sgn_dotProduct_right]
  have habs : ∀ ω : Vec m, |W q0 ω| = if (adj ω).2.2 = γ then (2 : ℤ) ^ (m - r) else 0 := by
    intro ω
    rw [hWQ_eval]
    have hiff : (γ + (adj ω).2.2 = 0) ↔ ((adj ω).2.2 = γ) := by
      constructor
      · intro h
        calc (adj ω).2.2 = (γ + γ) + (adj ω).2.2 := by rw [vec_add_self, zero_add]
          _ = γ + (γ + (adj ω).2.2) := by rw [add_assoc]
          _ = γ := by rw [h, add_zero]
      · intro h; rw [h, vec_add_self]
    simp only [hiff]
    split_ifs
    · rw [abs_mul, abs_mul, abs_sgn, mul_one,
        abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), ← pow_add]
      congr 1; omega
    · simp
  simp_rw [habs]
  rw [← Equiv.sum_comp eAdj.symm]
  have hsymm : ∀ p : Vec r × Vec r × Vec (m - 2 * r), adj (eAdj.symm p) = p :=
    eAdj.apply_symm_apply
  simp_rw [hsymm, Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, card_vec, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← pow_add, ← pow_add]; congr 1; omega

/-- Helper: `IsQuadratic h` on `Vec m` implies `EvenOnFlats 3 h`, so any nonzero quadratic
    function has Hamming weight at least `2^(m - 2)`. -/
lemma quadratic_wt_ge {m : ℕ} (hm : 3 ≤ m) (h : Vec m → ZMod 2)
    (hQ : IsQuadratic h) (hnz : ∃ x : Vec m, h x = 1) :
    2 ^ (m - 2) ≤ wt h := by
  have heven : EvenOnFlats 3 h := by
    intro a₀ L _
    have h3 := hQ a₀ (L (Pi.single 0 1)) (L (Pi.single 1 1)) (L (Pi.single 2 1))
    -- Reindex `Vec 3` as `(c₁, c₂, c₃) : ZMod 2 × ZMod 2 × ZMod 2`!
    let e3 : (ZMod 2 × ZMod 2 × ZMod 2) ≃ Vec 3 :=
      { toFun := fun p i => match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2.1 | ⟨2, _⟩ => p.2.2
        invFun := fun u => (u 0, u 1, u 2)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun u => by ext i; fin_cases i <;> rfl }
    rw [← Equiv.sum_comp e3, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    refine Eq.trans ?_ h3
    refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ =>
      Finset.sum_congr rfl fun c₃ _ => ?_
    congr 1
    have hu : e3 (c₁, c₂, c₃) =
        c₁ • Pi.single (0 : Fin 3) (1 : ZMod 2) +
        c₂ • Pi.single (1 : Fin 3) (1 : ZMod 2) +
        c₃ • Pi.single (2 : Fin 3) (1 : ZMod 2) := by
      ext i; fin_cases i <;> simp [e3]
    rw [hu, map_add, map_add, map_smul, map_smul, map_smul]; abel
  have hwt := wt_ge_of_even_on_flats m 3 (by decide) hm h heven hnz
  have hexp : m - 3 + 1 = m - 2 := by omega
  rwa [hexp] at hwt

/-! ### Theorem 4b: Case B with Linear `Q` and Quadratic `R3|_{Q=1}` -/

/-- Core linear-`Q` normalization helper: if `f : Vec (2*n) → ZMod 2` is balanced in Case B
    with `Q_B f ω = dotProduct ω β` (`β ≠ 0`), then we obtain `u, v : Vec (2*n - 1) → {-1, 0, +1}`
    representing the `c = 0` (`Q = 0`) and `c = 1` (`Q = 1`) slices, along with the exact
    `k ≤ 8 * (2^{r_q} - 2)` bound when `R3|_{Q=1}` has Walsh L¹ norm `2^(2*n - 1 + r_q)`. -/
lemma caseB_linearQ_k_bounds {n r_q : ℕ} (hn : 4 ≤ n)
    (f : Vec (2 * n) → ZMod 2) (hbal : IsBalanced f)
    (h8 : ∀ ω, (8 : ℤ) ∣ W f ω) (hbd : ∀ ω, |W f ω| ≤ (2 : ℤ) ^ n + 8)
    (_β : Vec (2 * n)) (_hβ : _β ≠ 0) (_hQlin : ∀ ω, Q_B f ω = dotProduct ω _β)
    -- `R3_B f` on the affine hyperplane `{ω · β = 1}` has L¹ norm at most `2^(2*n - 1 + r_q)`:
    (e_lin : (Vec (2 * n - 1) × ZMod 2) ≃ₗ[ZMod 2] Vec (2 * n))
    (he_Q : ∀ a c, Q_B f (e_lin (a, c)) = c)
    (hR3_L1 : (∑ y : Vec (2 * n - 1), |W (fun a => R3_B f (e_lin (a, 1))) y|) ≤
      (2 : ℤ) ^ (2 * n - 1 + r_q)) :
    let m1 := 2 * n - 1
    let D0 := ∑ a : Vec m1, ((2 : ℤ) ^ (2 * n) - (W f (e_lin (a, 0))) ^ 2)
    -- (1) Universal lower bound `D0 ≥ 2^n * 2^(2n)` (i.e. `k ≥ 2^(n-1)`)
    (2 : ℤ) ^ n * (2 : ℤ) ^ (2 * n) ≤ D0 ∧
    -- (2) Upper bound `D0 + 32 * 2^(2n) ≤ 16 * 2^(2n) * 2^{r_q}` (i.e. `k + 16 ≤ 8 * 2^{r_q}`)
    D0 + 32 * (2 : ℤ) ^ (2 * n) ≤ 16 * (2 : ℤ) ^ (2 * n) * (2 : ℤ) ^ r_q ∧
    -- (3) Non-plateaued upgrade: if `¬ ∀ a, 2^n ∣ W f (e_lin (a, 0))`, then `D0 ≥ 2^(2n) + 3 * 2^(n-1) * 2^(2n)`
    ((¬ ∀ a : Vec m1, (2 : ℤ) ^ n ∣ W f (e_lin (a, 0))) →
      (2 : ℤ) ^ (2 * n) + 3 * (2 : ℤ) ^ (n - 1) * (2 : ℤ) ^ (2 * n) ≤ D0) := by
  let m1 := 2 * n - 1
  -- Build the adjoint equivalence `eAdj : Vec (2*n) ≃ (Vec m1 × ZMod 2)` so
  -- `dotProduct (e_lin (a, c)) x = dotProduct a (eAdj x).1 + c * (eAdj x).2`!
  let adj : Vec (2 * n) →ₗ[ZMod 2] (Vec m1 × ZMod 2) :=
    { toFun := fun x =>
        (fun i => dotProduct (e_lin (Pi.single i 1, 0)) x,
         dotProduct (e_lin (0, 1)) x)
      map_add' := fun x₁ x₂ => by ext i <;> simp [dotProduct_add]
      map_smul' := fun c x => by ext i <;> simp [dotProduct_smul] }
  have hadj_dot : ∀ (a : Vec m1) (c : ZMod 2) (x : Vec (2 * n)),
      dotProduct (e_lin (a, c)) x = dotProduct a (adj x).1 + c * (adj x).2 := by
    intro a c x
    have hsplit : (a, c) = (a, 0) + (0, c) := by ext <;> simp
    have h1 : dotProduct (e_lin (a, 0)) x = dotProduct a (adj x).1 := by
      have ha : (a, (0 : ZMod 2)) = ∑ i : Fin m1, a i • (Pi.single i (1 : ZMod 2), (0 : ZMod 2)) := by
        ext k <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      rw [ha, map_sum, sum_dotProduct]
      simp_rw [map_smul, smul_dotProduct, smul_eq_mul]
      simp only [dotProduct, adj, LinearMap.coe_mk, AddHom.coe_mk]
    have h2 : dotProduct (e_lin (0, c)) x = c * (adj x).2 := by
      have hc : ((0 : Vec m1), c) = c • ((0 : Vec m1), (1 : ZMod 2)) := by ext <;> simp
      rw [hc, map_smul, smul_dotProduct, smul_eq_mul]; rfl
    rw [hsplit, map_add, add_dotProduct, h1, h2]
  have hadj_bij : Function.Bijective adj := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro x hx; ext i
      have hdot : dotProduct (Pi.single i 1) x = 0 := by
        rcases e_lin.surjective (Pi.single i 1) with ⟨⟨a, c⟩, hac⟩
        rw [← hac, hadj_dot, hx]; simp
      simpa [single_dotProduct] using hdot
    · simp only [Fintype.card_prod, card_vec, ZMod.card]
      rw [← pow_succ]; congr 1; omega
  let eAdj : Vec (2 * n) ≃ (Vec m1 × ZMod 2) := Equiv.ofBijective adj hadj_bij
  -- Define ternary `u, v : Vec m1 → {-1, 0, +1}` with `W f (e_lin (a, 0)) = 2 * walsh u a`
  -- and `W f (e_lin (a, 1)) = 2 * walsh v a`!
  let u : Vec m1 → ℤ := fun y => (sgn (f (eAdj.symm (y, 0))) + sgn (f (eAdj.symm (y, 1)))) / 2
  let v : Vec m1 → ℤ := fun y => (sgn (f (eAdj.symm (y, 0))) - sgn (f (eAdj.symm (y, 1)))) / 2
  have hu_vals : ∀ y : Vec m1, u y = -1 ∨ u y = 0 ∨ u y = 1 := fun y => by
    simp only [u]
    rcases zmod2_cases (f (eAdj.symm (y, 0))) with h0 | h0 <;>
    rcases zmod2_cases (f (eAdj.symm (y, 1))) with h1 | h1 <;> simp [h0, h1, sgn]
  have hv_vals : ∀ y : Vec m1, v y = -1 ∨ v y = 0 ∨ v y = 1 := fun y => by
    simp only [v]
    rcases zmod2_cases (f (eAdj.symm (y, 0))) with h0 | h0 <;>
    rcases zmod2_cases (f (eAdj.symm (y, 1))) with h1 | h1 <;> simp [h0, h1, sgn]
  have hW0_eq : ∀ a : Vec m1, W f (e_lin (a, 0)) = 2 * walsh u a := by
    intro a
    simp only [W, walsh, Finset.mul_sum]
    rw [← Equiv.sum_comp eAdj.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [sum_zmod2]
    have ha0 : adj (eAdj.symm (y, 0)) = (y, 0) := eAdj.apply_symm_apply (y, 0)
    have ha1 : adj (eAdj.symm (y, 1)) = (y, 1) := eAdj.apply_symm_apply (y, 1)
    rw [hadj_dot, hadj_dot, ha0, ha1]
    simp only [zero_mul, add_zero, u]
    rcases zmod2_cases (f (eAdj.symm (y, 0))) with h0 | h0 <;>
    rcases zmod2_cases (f (eAdj.symm (y, 1))) with h1 | h1 <;>
      simp only [h0, h1, sgn_zero, sgn_one] <;> ring
  have hW1_eq : ∀ a : Vec m1, W f (e_lin (a, 1)) = 2 * walsh v a := by
    intro a
    simp only [W, walsh, Finset.mul_sum]
    rw [← Equiv.sum_comp eAdj.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [sum_zmod2]
    have ha0 : adj (eAdj.symm (y, 0)) = (y, 0) := eAdj.apply_symm_apply (y, 0)
    have ha1 : adj (eAdj.symm (y, 1)) = (y, 1) := eAdj.apply_symm_apply (y, 1)
    rw [hadj_dot, hadj_dot, ha0, ha1]
    simp only [one_mul, add_zero, sgn_add, sgn_one, v]
    rcases zmod2_cases (f (eAdj.symm (y, 0))) with h0 | h0 <;>
    rcases zmod2_cases (f (eAdj.symm (y, 1))) with h1 | h1 <;>
      simp only [h0, h1, sgn_zero, sgn_one] <;> ring
  -- Part (1) & Part (3): apply `div_walsh_deficit_bound` directly to `F a := W f (e_lin (a, 0))`!
  let F : Vec m1 → ℤ := fun a => W f (e_lin (a, 0))
  have hF0 : F 0 = 0 := by
    have hz : e_lin (0, 0) = 0 := map_zero e_lin
    simp [F, hz, show W f 0 = 0 from hbal]
  have hFbd : ∀ a : Vec m1, |F a| ≤ (2 : ℤ) ^ n := fun a =>
    ((caseB_mod32_pointwise hn f h8 hbd (e_lin (a, 0))).1 (he_Q a 0)).2
  have hF2 : ∀ a : Vec m1, (2 : ℤ) ∣ F a := fun a => ⟨walsh u a, hW0_eq a⟩
  have hWdiv : ∀ y : Vec m1, (2 : ℤ) ^ (m1 + 1) ∣ walsh F y := by
    intro y
    have hlin : walsh F y = 2 * walsh (walsh u) y := by
      rw [walsh, walsh, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by simp only [F, hW0_eq]; ring
    rw [hlin, walsh_walsh, ← mul_assoc, ← pow_succ']
    exact dvd_mul_right _ _
  have hmaster := div_walsh_deficit_bound (by omega : 2 ≤ n) (by omega : n ≤ m1) F hF0 hFbd hF2 hWdiv
  have hexp1 : m1 - n + 1 = n := by omega
  have hexp2 : m1 - n = n - 1 := by omega
  rw [hexp1, hexp2] at hmaster
  -- Part (2): combine Theorem 3 (`caseB_mod32_phase_correlation`) with `hR3_L1`!
  have hth3 := caseB_mod32_phase_correlation hn f h8 hbd
  -- Reindex `S0`, `S1`, and `wt (Q_B f)` through `e_lin`:
  have hD0_reindex :
      ∑ ω ∈ Finset.univ.filter (fun ω : Vec (2 * n) => Q_B f ω = 0),
        ((2 : ℤ) ^ (2 * n) - (W f ω) ^ 2) =
      ∑ a : Vec m1, ((2 : ℤ) ^ (2 * n) - (W f (e_lin (a, 0))) ^ 2) := by
    refine Finset.sum_bij (fun ω _ => (e_lin.symm ω).1) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro ω₁ h₁ ω₂ h₂ hEq
      have hc1 : (e_lin.symm ω₁).2 = 0 := by
        have h := he_Q (e_lin.symm ω₁).1 (e_lin.symm ω₁).2
        rw [Prod.mk.eta, LinearEquiv.apply_symm_apply] at h
        rw [← h]; exact (Finset.mem_filter.mp h₁).2
      have hc2 : (e_lin.symm ω₂).2 = 0 := by
        have h := he_Q (e_lin.symm ω₂).1 (e_lin.symm ω₂).2
        rw [Prod.mk.eta, LinearEquiv.apply_symm_apply] at h
        rw [← h]; exact (Finset.mem_filter.mp h₂).2
      apply e_lin.symm.injective
      ext
      · exact congrFun hEq _
      · exact hc1.trans hc2.symm
    · intro a _
      refine ⟨e_lin (a, 0), ?_, ?_⟩
      · simp [he_Q]
      · simp
    · intro ω hω
      have hc : (e_lin.symm ω).2 = 0 := by
        have h := he_Q (e_lin.symm ω).1 (e_lin.symm ω).2
        rw [Prod.mk.eta, LinearEquiv.apply_symm_apply] at h
        rw [← h]; exact (Finset.mem_filter.mp hω).2
      have hpair : e_lin ((e_lin.symm ω).1, 0) = ω := by
        rw [← hc, Prod.mk.eta, LinearEquiv.apply_symm_apply]
      rw [hpair]
  have hS1_reindex :
      ∑ ω ∈ Finset.univ.filter (fun ω : Vec (2 * n) => Q_B f ω = 1),
        W f ω * sM n * sgn (R3_B f ω) =
      ∑ a : Vec m1, W f (e_lin (a, 1)) * sM n * sgn (R3_B f (e_lin (a, 1))) := by
    refine Finset.sum_bij (fun ω _ => (e_lin.symm ω).1) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro ω₁ h₁ ω₂ h₂ hEq
      have hc1 : (e_lin.symm ω₁).2 = 1 := by
        have h := he_Q (e_lin.symm ω₁).1 (e_lin.symm ω₁).2
        rw [Prod.mk.eta, LinearEquiv.apply_symm_apply] at h
        rw [← h]; exact (Finset.mem_filter.mp h₁).2
      have hc2 : (e_lin.symm ω₂).2 = 1 := by
        have h := he_Q (e_lin.symm ω₂).1 (e_lin.symm ω₂).2
        rw [Prod.mk.eta, LinearEquiv.apply_symm_apply] at h
        rw [← h]; exact (Finset.mem_filter.mp h₂).2
      apply e_lin.symm.injective
      ext
      · exact congrFun hEq _
      · exact hc1.trans hc2.symm
    · intro a _
      refine ⟨e_lin (a, 1), ?_, ?_⟩
      · simp [he_Q]
      · simp
    · intro ω hω
      have hc : (e_lin.symm ω).2 = 1 := by
        have h := he_Q (e_lin.symm ω).1 (e_lin.symm ω).2
        rw [Prod.mk.eta, LinearEquiv.apply_symm_apply] at h
        rw [← h]; exact (Finset.mem_filter.mp hω).2
      have hpair : e_lin ((e_lin.symm ω).1, 1) = ω := by
        rw [← hc, Prod.mk.eta, LinearEquiv.apply_symm_apply]
      rw [hpair]
  have hwtQ : (wt (Q_B f) : ℤ) = (2 : ℤ) ^ m1 := by
    have hsum : (wt (Q_B f) : ℤ) =
        ∑ ω ∈ Finset.univ.filter (fun ω : Vec (2 * n) => Q_B f ω = 1), (1 : ℤ) := by
      simp [wt]
    rw [hsum]
    have hbij :
        ∑ ω ∈ Finset.univ.filter (fun ω : Vec (2 * n) => Q_B f ω = 1), (1 : ℤ) =
        ∑ _a : Vec m1, (1 : ℤ) := by
      refine Finset.sum_bij (fun ω _ => (e_lin.symm ω).1) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro ω₁ h₁ ω₂ h₂ hEq
        have hc1 : (e_lin.symm ω₁).2 = 1 := by
          have h := he_Q (e_lin.symm ω₁).1 (e_lin.symm ω₁).2
          rw [Prod.mk.eta, LinearEquiv.apply_symm_apply] at h
          rw [← h]; exact (Finset.mem_filter.mp h₁).2
        have hc2 : (e_lin.symm ω₂).2 = 1 := by
          have h := he_Q (e_lin.symm ω₂).1 (e_lin.symm ω₂).2
          rw [Prod.mk.eta, LinearEquiv.apply_symm_apply] at h
          rw [← h]; exact (Finset.mem_filter.mp h₂).2
        apply e_lin.symm.injective
        ext
        · exact congrFun hEq _
        · exact hc1.trans hc2.symm
      · intro a _; refine ⟨e_lin (a, 1), by simp [he_Q], by simp⟩
      · intro _ _; rfl
    rw [hbij, Finset.sum_const, Finset.card_univ, card_vec, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
  -- Upper bound the RHS using `walsh_inner` + `|v y| ≤ 1` + `hR3_L1`:
  let q : Vec m1 → ZMod 2 := fun a => R3_B f (e_lin (a, 1))
  have hrhs_ub :
      ∑ a : Vec m1, W f (e_lin (a, 1)) * sM n * sgn (q a) ≤
      2 * (2 : ℤ) ^ (m1 + r_q) := by
    have hrew :
        ∑ a : Vec m1, W f (e_lin (a, 1)) * sM n * sgn (q a) =
        2 * sM n * ∑ y : Vec m1, v y * W q y := by
      have h1 :
          ∑ a : Vec m1, W f (e_lin (a, 1)) * sM n * sgn (q a) =
          2 * sM n * ∑ a : Vec m1, sgn (q a) * walsh v a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hW1_eq a]; ring
      rw [h1, walsh_inner]
      congr 1; refine Finset.sum_congr rfl fun y _ => by simp [W, mul_comm]
    rw [hrew]
    have habs_sum : |∑ y : Vec m1, v y * W q y| ≤ ∑ y : Vec m1, |W q y| := by
      calc |∑ y : Vec m1, v y * W q y|
          ≤ ∑ y : Vec m1, |v y * W q y| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ y : Vec m1, |W q y| := by
            refine Finset.sum_le_sum fun y _ => ?_
            rw [abs_mul]
            rcases hv_vals y with h | h | h <;> simp [h]
    have hle1 : sM n * ∑ y : Vec m1, v y * W q y ≤ ∑ y : Vec m1, |W q y| := by
      calc sM n * ∑ y : Vec m1, v y * W q y
          ≤ |sM n * ∑ y : Vec m1, v y * W q y| := le_abs_self _
        _ = |∑ y : Vec m1, v y * W q y| := by rw [abs_mul, abs_sM, one_mul]
        _ ≤ ∑ y : Vec m1, |W q y| := habs_sum
    linarith [hR3_L1]
  rw [hD0_reindex, hS1_reindex, hwtQ] at hth3
  have h64 : 64 * (2 : ℤ) ^ m1 = 32 * (2 : ℤ) ^ (2 * n) := by
    have : (2 : ℤ) ^ (2 * n) = 2 * (2 : ℤ) ^ m1 := by rw [← pow_succ']; congr 1; omega
    linarith
  have h32pow : 16 * (2 * (2 : ℤ) ^ (m1 + r_q)) = 16 * (2 : ℤ) ^ (2 * n) * (2 : ℤ) ^ r_q := by
    have : 2 * (2 : ℤ) ^ (m1 + r_q) = (2 : ℤ) ^ (2 * n) * (2 : ℤ) ^ r_q := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    linarith
  exact ⟨hmaster.1, by linarith, hmaster.2⟩

/-- **Theorem 4b (Case B Linear-`Q`, Quadratic-`R3` Low-Rank Elimination, ALL `n ≥ 4`)**:
    For EVERY `n ≥ 4` and EVERY balanced `f : Vec (2*n) → ZMod 2` in Case B (`8 ∣ W f`,
    `|W f| ≤ 2^n + 8`) with linear `Q_B f` (`Q_B f (e_lin (a, c)) = c`) and quadratic
    `R3|_{Q=1}` of half-rank `r_q`:
    if `8 * 2^(r_q) < 2^(n - 1) + 16`, we obtain a contradiction!
    In particular:
    - `r_q ≤ 1` is IMPOSSIBLE for ALL `n ≥ 4`,
    - **`r_q ≤ 2` is IMPOSSIBLE for ALL `n ≥ 6` (`2n ≥ 12`)**,
    - all `r_q ≤ n - 4` are IMPOSSIBLE for ALL `n ≥ 4`. -/
theorem caseB_linearQ_quadR3_low_rank_impossible {n r_q : ℕ} (hn : 4 ≤ n)
    (f : Vec (2 * n) → ZMod 2) (hbal : IsBalanced f)
    (h8 : ∀ ω, (8 : ℤ) ∣ W f ω) (hbd : ∀ ω, |W f ω| ≤ (2 : ℤ) ^ n + 8)
    (e_lin : (Vec (2 * n - 1) × ZMod 2) ≃ₗ[ZMod 2] Vec (2 * n))
    (he_Q : ∀ a c, Q_B f (e_lin (a, c)) = c)
    (hR3_L1 : (∑ y : Vec (2 * n - 1), |W (fun a => R3_B f (e_lin (a, 1))) y|) ≤
      (2 : ℤ) ^ (2 * n - 1 + r_q))
    (hrq_small : 8 * (2 : ℤ) ^ r_q < (2 : ℤ) ^ (n - 1) + 16) : False := by
  -- Extract a nonzero `β` from `e_lin`: `dotProduct ω β = (e_lin.symm ω).2`!
  let β : Vec (2 * n) := fun i => (e_lin.symm (Pi.single i 1)).2
  have hQlin : ∀ ω, Q_B f ω = dotProduct ω β := by
    intro ω
    have hω : ω = ∑ i : Fin (2 * n), ω i • Pi.single i (1 : ZMod 2) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have h1 : Q_B f ω = (e_lin.symm ω).2 := by
      have h := he_Q (e_lin.symm ω).1 (e_lin.symm ω).2
      rw [Prod.mk.eta, LinearEquiv.apply_symm_apply] at h
      exact h
    rw [h1]
    conv_lhs => rw [hω, map_sum]
    simp [Prod.snd_sum, dotProduct, β]
  have hβ : β ≠ 0 := by
    intro h0
    have h1 := he_Q 0 1
    rw [hQlin, h0, dotProduct_zero] at h1
    exact absurd h1 (by decide)
  have hkb := caseB_linearQ_k_bounds hn f hbal h8 hbd β hβ hQlin e_lin he_Q hR3_L1
  have hD0_lb := hkb.1
  have hD0_ub := hkb.2.1
  have hpow : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  have hpos : (0 : ℤ) < (2 : ℤ) ^ (2 * n) := by positivity
  nlinarith

/-- **Theorem 4b Non-Plateaued Upgrade (at `2n = 12` and all `n ≥ 4`)**:
    In Case B with linear `Q` and quadratic `R3|_{Q=1}` of half-rank `r_q`,
    if `W f|_{Q=0}` is NOT purely plateaued (`¬ ∀ a, 2^n ∣ W f (e_lin (a, 0))`),
    then `8 * 2^(r_q) < 3 * 2^(n - 2) + 17` is IMPOSSIBLE!
    In particular, at **`2n = 12` (`n = 6`), `r_q = 3` (`8 * 8 = 64 < 65`) IS IMPOSSIBLE**
    whenever `64 ∤ W f|_{Q=0}`! -/
theorem caseB_linearQ_nonplateaued_r3_12var_impossible {n r_q : ℕ} (hn : 4 ≤ n)
    (f : Vec (2 * n) → ZMod 2) (hbal : IsBalanced f)
    (h8 : ∀ ω, (8 : ℤ) ∣ W f ω) (hbd : ∀ ω, |W f ω| ≤ (2 : ℤ) ^ n + 8)
    (e_lin : (Vec (2 * n - 1) × ZMod 2) ≃ₗ[ZMod 2] Vec (2 * n))
    (he_Q : ∀ a c, Q_B f (e_lin (a, c)) = c)
    (hR3_L1 : (∑ y : Vec (2 * n - 1), |W (fun a => R3_B f (e_lin (a, 1))) y|) ≤
      (2 : ℤ) ^ (2 * n - 1 + r_q))
    (hnonplat : ¬ ∀ a : Vec (2 * n - 1), (2 : ℤ) ^ n ∣ W f (e_lin (a, 0)))
    (hrq_small : 8 * (2 : ℤ) ^ r_q < 3 * (2 : ℤ) ^ (n - 2) + 17) : False := by
  let β : Vec (2 * n) := fun i => (e_lin.symm (Pi.single i 1)).2
  have hQlin : ∀ ω, Q_B f ω = dotProduct ω β := by
    intro ω
    have hω : ω = ∑ i : Fin (2 * n), ω i • Pi.single i (1 : ZMod 2) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have h1 : Q_B f ω = (e_lin.symm ω).2 := by
      have h := he_Q (e_lin.symm ω).1 (e_lin.symm ω).2
      rw [Prod.mk.eta, LinearEquiv.apply_symm_apply] at h; exact h
    rw [h1]
    conv_lhs => rw [hω, map_sum]
    simp [Prod.snd_sum, dotProduct, β]
  have hβ : β ≠ 0 := by
    intro h0; have h1 := he_Q 0 1; rw [hQlin, h0, dotProduct_zero] at h1; exact absurd h1 (by decide)
  have hkb := caseB_linearQ_k_bounds hn f hbal h8 hbd β hβ hQlin e_lin he_Q hR3_L1
  have hD0_lb := hkb.2.2 hnonplat
  have hD0_ub := hkb.2.1
  have hpow : (2 : ℤ) ^ (n - 1) = 2 * (2 : ℤ) ^ (n - 2) := by rw [← pow_succ']; congr 1; omega
  have hpos : (0 : ℤ) < (2 : ℤ) ^ (2 * n) := by positivity
  -- `2^(2n) * (1 + 6 * 2^(n-2) + 32) ≤ 16 * 2^(2n) * 2^{r_q}` ⇒ `6 * 2^(n-2) + 33 ≤ 16 * 2^{r_q}`!
  -- Wait: `16 * 2^{r_q}` is EVEN while `6 * 2^(n-2) + 33` is ODD, so `6 * 2^(n-2) + 34 ≤ 16 * 2^{r_q}`,
  -- i.e. `3 * 2^(n-2) + 17 ≤ 8 * 2^{r_q}`!
  have h16 : 6 * (2 : ℤ) ^ (n - 2) + 33 ≤ 16 * (2 : ℤ) ^ r_q := by nlinarith
  omega

/-- **Theorem 4b Quadratic `R3|_{Q=0} ≠ 0` Upgrade (ALL `n ≥ 5`, covers all `deg(f) ≤ 2n - 4` with `32 ∤ W f|_{Q=0}`)**:
    If `n ≥ 5`, `Q_B f` is linear, `R3|_{Q=0}` is nonzero quadratic, and `R3|_{Q=1}` has
    half-rank `r_q ≤ n - 2`, then we obtain a contradiction! (Leaves ONLY maximal rank `r_q = n - 1`!) -/
theorem caseB_linearQ_nonzero_R3_0_impossible {n r_q : ℕ} (hn : 5 ≤ n) (hrq : r_q ≤ n - 2)
    (f : Vec (2 * n) → ZMod 2) (hbal : IsBalanced f)
    (h8 : ∀ ω, (8 : ℤ) ∣ W f ω) (hbd : ∀ ω, |W f ω| ≤ (2 : ℤ) ^ n + 8)
    (e_lin : (Vec (2 * n - 1) × ZMod 2) ≃ₗ[ZMod 2] Vec (2 * n))
    (he_Q : ∀ a c, Q_B f (e_lin (a, c)) = c)
    (hR3_0_quad : IsQuadratic (fun a => R3_B f (e_lin (a, 0))))
    (hR3_0_nz : ∃ a : Vec (2 * n - 1), R3_B f (e_lin (a, 0)) = 1)
    (hR3_L1 : (∑ y : Vec (2 * n - 1), |W (fun a => R3_B f (e_lin (a, 1))) y|) ≤
      (2 : ℤ) ^ (2 * n - 1 + r_q)) : False := by
  let m1 := 2 * n - 1
  let β : Vec (2 * n) := fun i => (e_lin.symm (Pi.single i 1)).2
  have hQlin : ∀ ω, Q_B f ω = dotProduct ω β := by
    intro ω
    have hω : ω = ∑ i : Fin (2 * n), ω i • Pi.single i (1 : ZMod 2) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have h1 : Q_B f ω = (e_lin.symm ω).2 := by
      have h := he_Q (e_lin.symm ω).1 (e_lin.symm ω).2
      rw [Prod.mk.eta, LinearEquiv.apply_symm_apply] at h; exact h
    rw [h1]
    conv_lhs => rw [hω, map_sum]
    simp [Prod.snd_sum, dotProduct, β]
  have hβ : β ≠ 0 := by
    intro h0; have h1 := he_Q 0 1; rw [hQlin, h0, dotProduct_zero] at h1; exact absurd h1 (by decide)
  have hkb := caseB_linearQ_k_bounds (by omega) f hbal h8 hbd β hβ hQlin e_lin he_Q hR3_L1
  have hD0_ub := hkb.2.1
  -- Lower bound `D0` using `0` (deficit `2^(2n)`) AND `S = {a : R3_B f (e_lin (a, 0)) = 1}` (`wt ≥ 2^(2n-3)`)!
  let h : Vec m1 → ZMod 2 := fun a => R3_B f (e_lin (a, 0))
  have hh0 : h 0 = 0 := by
    have hz : e_lin (0, 0) = 0 := map_zero e_lin
    simp [h, R3_B, Q_B, hz, show W f 0 = 0 from hbal]
  have hwt_h : 2 ^ (m1 - 2) ≤ wt h := quadratic_wt_ge (by omega) h hR3_0_quad hR3_0_nz
  -- For every `a` with `h a = 1`, `W f (e_lin (a, 0)) ≡ 16 (mod 32)`, so `|W f (e_lin (a, 0))| ≤ 2^n - 16`!
  have hbd_h1 : ∀ a : Vec m1, h a = 1 → |W f (e_lin (a, 0))| ≤ (2 : ℤ) ^ n - 16 := by
    intro a ha
    have hpt := (caseB_mod32_pointwise (by omega) f h8 hbd (e_lin (a, 0))).1 (he_Q a 0)
    have h32_2n : (32 : ℤ) ∣ (2 : ℤ) ^ n := by
      have : (2 : ℤ) ^ n = 32 * (2 : ℤ) ^ (n - 5) := by
        calc (2 : ℤ) ^ n = (2 : ℤ) ^ (5 + (n - 5)) := by rw [Nat.add_sub_of_le hn]
          _ = 32 * (2 : ℤ) ^ (n - 5) := by rw [pow_add]; norm_num
      exact ⟨(2 : ℤ) ^ (n - 5), this⟩
    rcases hpt.1 with ⟨k, hk⟩
    rcases h32_2n with ⟨q, hq⟩
    have hk_odd : ¬ (2 : ℤ) ∣ k := by
      intro h2k
      have h0 : h a = 0 := by
        simp only [h, R3_B, he_Q a 0, ZMod.val_zero, Nat.cast_zero, sub_zero, hk]
        have hdiv : (16 * k) / 8 / 2 = k := by omega
        rw [hdiv]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd k 2).mpr h2k
      rw [h0] at ha; exact absurd ha (by decide)
    have hle := hpt.2
    rw [hk, hq, abs_le] at hle ⊢
    rcases Int.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact absurd ⟨t, by omega⟩ hk_odd
    · omega
  let S := Finset.univ.filter (fun a : Vec m1 => h a = 1)
  have h0not : (0 : Vec m1) ∉ S := by simp [S, hh0]
  have hterm_nn : ∀ a : Vec m1, 0 ≤ (2 : ℤ) ^ (2 * n) - (W f (e_lin (a, 0))) ^ 2 := by
    intro a
    have hle := ((caseB_mod32_pointwise (by omega) f h8 hbd (e_lin (a, 0))).1 (he_Q a 0)).2
    have h2n : (2 : ℤ) ^ (2 * n) = ((2 : ℤ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
    have hsq : |W f (e_lin (a, 0))| ^ 2 ≤ ((2 : ℤ) ^ n) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hle 2
    rw [h2n, ← sq_abs (W f (e_lin (a, 0)))]; linarith
  have hD0_lb :
      (2 : ℤ) ^ (2 * n) + (wt h : ℤ) * (32 * (2 : ℤ) ^ n - 256) ≤
      ∑ a : Vec m1, ((2 : ℤ) ^ (2 * n) - (W f (e_lin (a, 0))) ^ 2) := by
    have hsub := Finset.sum_le_univ_sum_of_nonneg (s := insert 0 S) hterm_nn
    have hz : e_lin (0, 0) = 0 := map_zero e_lin
    rw [Finset.sum_insert h0not, hz, show W f 0 = 0 from hbal, zero_pow (by decide), sub_zero] at hsub
    have hS_lb : (wt h : ℤ) * (32 * (2 : ℤ) ^ n - 256) ≤
        ∑ a ∈ S, ((2 : ℤ) ^ (2 * n) - (W f (e_lin (a, 0))) ^ 2) := by
      calc (wt h : ℤ) * (32 * (2 : ℤ) ^ n - 256)
          = ∑ _a ∈ S, (32 * (2 : ℤ) ^ n - 256) := by rw [Finset.sum_const, nsmul_eq_mul, wt]
        _ ≤ ∑ a ∈ S, ((2 : ℤ) ^ (2 * n) - (W f (e_lin (a, 0))) ^ 2) := by
            refine Finset.sum_le_sum fun a ha => ?_
            have h1 := hbd_h1 a (Finset.mem_filter.mp ha).2
            have h2n_ge32 : (32 : ℤ) ≤ (2 : ℤ) ^ n := by
              calc (32 : ℤ) = (2 : ℤ) ^ 5 := by norm_num
                _ ≤ (2 : ℤ) ^ n := pow_le_pow_right₀ (by decide) hn
            have h2n : (2 : ℤ) ^ (2 * n) = ((2 : ℤ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
            rw [h2n, ← sq_abs (W f (e_lin (a, 0)))]
            have hsq : |W f (e_lin (a, 0))| ^ 2 ≤ ((2 : ℤ) ^ n - 16) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) h1 2
            have hexp : ((2 : ℤ) ^ n - 16) ^ 2 = ((2 : ℤ) ^ n) ^ 2 - 32 * (2 : ℤ) ^ n + 256 := by ring
            linarith
    linarith
  have hwth_int : (2 : ℤ) ^ (m1 - 2) ≤ (wt h : ℤ) := by exact_mod_cast hwt_h
  have h2n_ge32 : (32 : ℤ) ≤ (2 : ℤ) ^ n := by
    calc (32 : ℤ) = (2 : ℤ) ^ 5 := by norm_num
      _ ≤ (2 : ℤ) ^ n := pow_le_pow_right₀ (by decide) hn
  have hmul_wt : (2 : ℤ) ^ (m1 - 2) * (32 * (2 : ℤ) ^ n - 256) ≤
      (wt h : ℤ) * (32 * (2 : ℤ) ^ n - 256) :=
    mul_le_mul_of_nonneg_right hwth_int (by linarith)
  have hpow8 : 8 * (2 : ℤ) ^ (m1 - 2) = (2 : ℤ) ^ (2 * n) := by
    have h8eq : (8 : ℤ) = (2 : ℤ) ^ 3 := by norm_num
    rw [h8eq, ← pow_add]; congr 1; omega
  have hrq_pow : 16 * (2 : ℤ) ^ r_q ≤ 4 * (2 : ℤ) ^ n := by
    have h1 : (2 : ℤ) ^ r_q ≤ (2 : ℤ) ^ (n - 2) := pow_le_pow_right₀ (by decide) hrq
    have h2 : 4 * (2 : ℤ) ^ (n - 2) = (2 : ℤ) ^ n := by
      have h4eq : (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
      rw [h4eq, ← pow_add]; congr 1; omega
    linarith
  have hpos : (0 : ℤ) < (2 : ℤ) ^ (2 * n) := by positivity
  -- `D0 ≥ 2^(2n) * (4 * 2^n - 31)`, so `D0 + 32 * 2^(2n) ≥ 2^(2n) * (4 * 2^n + 1) > 4 * 2^n * 2^(2n) ≥ 16 * 2^(2n) * 2^{r_q}`!
  nlinarith

/-! ### Theorem 4c: General Case B with Affine `R3|_{Q=1}` and Low-Rank `Q` -/

/-- **Theorem 4c (General Case B with Affine `R3|_{Q=1}` and Low-Rank `Q`)**:
    For EVERY `n ≥ 4` and EVERY balanced `f : Vec (2*n) → ZMod 2` in Case B (`8 ∣ W f`,
    `|W f| ≤ 2^n + 8`) whose mod-32 bit `R3_B f` agrees with an affine function `ω ↦ α·ω + c`
    on `Q_B f ω = 1`:
    let `r` be the symplectic half-rank of `Q_B f`.
    - `r ≤ 1` (polar rank 0 or 2, all types) is IMPOSSIBLE for ALL `n ≥ 4`, AND
    - **`r = 2` (polar rank 4, all types) is IMPOSSIBLE for ALL `n ≥ 6` (`2n ≥ 12`)**! -/
theorem caseB_affineR3_low_rankQ_impossible {n r : ℕ} (hn : 4 ≤ n)
    (f : Vec (2 * n) → ZMod 2) (hbal : IsBalanced f)
    (h8 : ∀ ω, (8 : ℤ) ∣ W f ω) (hbd : ∀ ω, |W f ω| ≤ (2 : ℤ) ^ n + 8)
    (α : Vec (2 * n)) (c : ZMod 2)
    (hR3_aff : ∀ ω, Q_B f ω = 1 → R3_B f ω = dotProduct α ω + c)
    -- Normal form of `Q_B f` with half-rank `r`:
    (hr : 2 * r ≤ 2 * n)
    (e0 : (Vec r × Vec r × Vec (2 * n - 2 * r)) ≃ₗ[ZMod 2] Vec (2 * n))
    (αQ βQ : Vec r) (γQ : Vec (2 * n - 2 * r))
    (hQ_eq : ∀ x y z, Q_B f (e0 (x, y, z)) =
      dotProduct x y + dotProduct αQ x + dotProduct βQ y + dotProduct γQ z)
    (hr_regime : r ≤ 1 ∨ (r = 2 ∧ 6 ≤ n)) : False := by
  let Q := Q_B f
  have hQ_l1 : (∑ x : Vec (2 * n), |W Q x|) = (2 : ℤ) ^ (2 * n + r) := by
    have hq' : ∀ x y z, Q (e0 (x, y, z)) =
        dotProduct x y + dotProduct αQ x + dotProduct βQ y + dotProduct γQ z + 0 := fun x y z => by
      rw [add_zero]; exact hQ_eq x y z
    exact quadratic_l1_of_normal_form hr Q e0 αQ βQ γQ 0 hq'
  -- Compute exact `W Q 0` directly from `hQ_eq`:
  have hWQ0 : W Q 0 = (2 : ℤ) ^ r * sgn (dotProduct αQ βQ) *
      (if γQ = 0 then (2 : ℤ) ^ (2 * n - 2 * r) else 0) := by
    simp only [W, walsh, zero_dotProduct, sgn_zero, mul_one]
    rw [← Equiv.sum_comp e0.toEquiv, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hterm : ∀ x y z, sgn (Q (e0 (x, y, z))) =
        sgn (dotProduct x y + dotProduct αQ x + dotProduct βQ y) * sgn (dotProduct γQ z) := by
      intro x y z; simp only [Q, hQ_eq, sgn_add]
    simp only [LinearEquiv.coe_toEquiv]
    simp_rw [hterm]
    have hfac :
        (∑ x : Vec r, ∑ y : Vec r, ∑ z : Vec (2 * n - 2 * r),
          sgn (dotProduct x y + dotProduct αQ x + dotProduct βQ y) * sgn (dotProduct γQ z)) =
        (∑ x : Vec r, ∑ y : Vec r, sgn (dotProduct x y + dotProduct αQ x + dotProduct βQ y)) *
        (∑ z : Vec (2 * n - 2 * r), sgn (dotProduct γQ z)) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hfac, sum_sgn_hyperbolic, sum_sgn_dotProduct_right]
  -- Apply Theorem 3 and upper-bound the affine phase correlation!
  let D0 := ∑ ω ∈ Finset.univ.filter (fun ω : Vec (2 * n) => Q ω = 0),
      ((2 : ℤ) ^ (2 * n) - (W f ω) ^ 2)
  have hD0_ge_N : (2 : ℤ) ^ (2 * n) ≤ D0 := by
    have hterm_nn : ∀ ω ∈ Finset.univ.filter (fun ω : Vec (2 * n) => Q ω = 0),
        0 ≤ (2 : ℤ) ^ (2 * n) - (W f ω) ^ 2 := by
      intro ω hω
      have hle := ((caseB_mod32_pointwise hn f h8 hbd ω).1 (Finset.mem_filter.mp hω).2).2
      have h2n : (2 : ℤ) ^ (2 * n) = ((2 : ℤ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
      have hsq : |W f ω| ^ 2 ≤ ((2 : ℤ) ^ n) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
      rw [h2n, ← sq_abs (W f ω)]; linarith
    have h0mem : (0 : Vec (2 * n)) ∈ Finset.univ.filter (fun ω : Vec (2 * n) => Q ω = 0) := by
      simp [Q, Q_B, show W f 0 = 0 from hbal]
    have hle := Finset.single_le_sum hterm_nn h0mem
    rw [show W f 0 = 0 from hbal] at hle
    simpa [D0] using hle
  have hth3 := caseB_mod32_phase_correlation hn f h8 hbd
  -- Bound `2 * |∑_{Q=1} W f ω * sM n * sgn (R3_B f ω)| ≤ 2^(2n) * (1 + 2^r)`!
  have hcorr_ub :
      2 * (∑ ω ∈ Finset.univ.filter (fun ω : Vec (2 * n) => Q ω = 1),
        W f ω * sM n * sgn (R3_B f ω)) ≤ (2 : ℤ) ^ (2 * n) * (1 + (2 : ℤ) ^ r) := by
    have hind : ∀ ω : Vec (2 * n),
        2 * (if Q ω = 1 then W f ω * sgn (dotProduct α ω + c) else 0) =
        sgn c * ((1 - sgn (Q ω)) * (W f ω * sgn (dotProduct α ω))) := by
      intro ω
      rcases zmod2_cases (Q ω) with h | h
      · simp [h, sgn_zero]
      · simp [h, sgn_one, sgn_add]; ring
    have hsum_id :
        2 * (∑ ω ∈ Finset.univ.filter (fun ω : Vec (2 * n) => Q ω = 1),
          W f ω * sgn (dotProduct α ω + c)) =
        sgn c * (walsh (W f) α - ∑ ω : Vec (2 * n), W f ω * sgn (Q ω + dotProduct α ω)) := by
      have hfilt :
          ∑ ω ∈ Finset.univ.filter (fun ω : Vec (2 * n) => Q ω = 1),
            W f ω * sgn (dotProduct α ω + c) =
          ∑ ω : Vec (2 * n), if Q ω = 1 then W f ω * sgn (dotProduct α ω + c) else 0 := by
        rw [Finset.sum_filter]
      rw [hfilt, Finset.mul_sum]
      simp_rw [hind, ← Finset.mul_sum]
      congr 1
      have hterm : ∀ ω : Vec (2 * n),
          (1 - sgn (Q ω)) * (W f ω * sgn (dotProduct α ω)) =
          W f ω * sgn (dotProduct α ω) - W f ω * sgn (Q ω + dotProduct α ω) := fun ω => by
        rw [sgn_add]; ring
      simp_rw [hterm, Finset.sum_sub_distrib]
      rfl
    have hwalsh_eval : walsh (W f) α = (2 : ℤ) ^ (2 * n) * sgn (f α) := walsh_walsh _ α
    have hinner_Q :
        ∑ ω : Vec (2 * n), W f ω * sgn (Q ω + dotProduct α ω) =
        ∑ x : Vec (2 * n), sgn (f x) * W Q (x + α) := by
      have h1 :
          ∑ ω : Vec (2 * n), W f ω * sgn (Q ω + dotProduct α ω) =
          ∑ ω : Vec (2 * n), (sgn (Q ω) * sgn (dotProduct α ω)) * W f ω := by
        refine Finset.sum_congr rfl fun ω _ => by rw [sgn_add]; ring
      rw [h1]
      change ∑ ω : Vec (2 * n), (sgn (Q ω) * sgn (dotProduct α ω)) * walsh (fun x => sgn (f x)) ω = _
      rw [walsh_inner]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_comm]
      congr 1
      simp only [walsh, W]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [mul_assoc, ← sgn_add, dotProduct_comm_vec x ω, dotProduct_comm_vec α ω, ← dotProduct_add,
        add_comm α x, dotProduct_comm_vec ω (x + α)]
    have habs_inner : |∑ x : Vec (2 * n), sgn (f x) * W Q (x + α)| ≤ (2 : ℤ) ^ (2 * n + r) := by
      calc |∑ x : Vec (2 * n), sgn (f x) * W Q (x + α)|
          ≤ ∑ x : Vec (2 * n), |sgn (f x) * W Q (x + α)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x : Vec (2 * n), |W Q (x + α)| := by
            refine Finset.sum_congr rfl fun x _ => by rw [abs_mul, abs_sgn, one_mul]
        _ = ∑ x : Vec (2 * n), |W Q x| := Equiv.sum_comp (Equiv.addRight α) (fun y => |W Q y|)
        _ = (2 : ℤ) ^ (2 * n + r) := hQ_l1
    have hrew_R3 :
        ∑ ω ∈ Finset.univ.filter (fun ω : Vec (2 * n) => Q ω = 1),
          W f ω * sM n * sgn (R3_B f ω) =
        sM n * ∑ ω ∈ Finset.univ.filter (fun ω : Vec (2 * n) => Q ω = 1),
          W f ω * sgn (dotProduct α ω + c) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω hω => ?_
      rw [hR3_aff ω (Finset.mem_filter.mp hω).2]; ring
    rw [hrew_R3]
    have h1 : |2 * (sM n * ∑ ω ∈ Finset.univ.filter (fun ω : Vec (2 * n) => Q ω = 1),
        W f ω * sgn (dotProduct α ω + c))| ≤ (2 : ℤ) ^ (2 * n) * (1 + (2 : ℤ) ^ r) := by
      have hfac : 2 * (sM n * ∑ ω ∈ Finset.univ.filter (fun ω : Vec (2 * n) => Q ω = 1),
          W f ω * sgn (dotProduct α ω + c)) =
        sM n * (2 * ∑ ω ∈ Finset.univ.filter (fun ω : Vec (2 * n) => Q ω = 1),
          W f ω * sgn (dotProduct α ω + c)) := by ring
      rw [hfac, hsum_id, hwalsh_eval, hinner_Q, abs_mul, abs_sM, one_mul, abs_mul, abs_sgn, one_mul]
      calc |(2 : ℤ) ^ (2 * n) * sgn (f α) - ∑ x : Vec (2 * n), sgn (f x) * W Q (x + α)|
          ≤ |(2 : ℤ) ^ (2 * n) * sgn (f α)| + |∑ x : Vec (2 * n), sgn (f x) * W Q (x + α)| :=
            abs_sub _ _
        _ ≤ (2 : ℤ) ^ (2 * n) + (2 : ℤ) ^ (2 * n + r) := by
            rw [abs_mul, abs_sgn, mul_one, abs_of_nonneg (by positivity)]
            linarith [habs_inner]
        _ = (2 : ℤ) ^ (2 * n) * (1 + (2 : ℤ) ^ r) := by rw [pow_add]; ring
    exact le_trans (le_abs_self _) h1
  -- Master inequality: `D0 + 64 * wt Q ≤ 8 * 2^(2n) * (1 + 2^r)`!
  have hMaster : D0 + 64 * (wt Q : ℤ) ≤ 8 * (2 : ℤ) ^ (2 * n) * (1 + (2 : ℤ) ^ r) := by
    linarith [hth3, hcorr_ub]
  -- Helper: any injective linear map `L : Vec (2*n - s) →ₗ Vec (2*n)` (`1 ≤ s ≤ n`) into `Q^{-1}(0)`
  -- yields `2^(n - s + 1) * 2^(2n) ≤ D0` via Theorem 2B (`caseB_subspace_deficit`)!
  have hD0_of_iso : ∀ (s : ℕ), 1 ≤ s → s ≤ n →
      ∀ (L : Vec (2 * n - s) →ₗ[ZMod 2] Vec (2 * n)), Function.Injective L →
      (∀ u, Q (L u) = 0) → (2 : ℤ) ^ (n - s + 1) * (2 : ℤ) ^ (2 * n) ≤ D0 := by
    intro s hs1 hsn L hL hQL
    have hbdL : ∀ u, |W f (L u)| ≤ (2 : ℤ) ^ n := fun u =>
      ((caseB_mod32_pointwise hn f h8 hbd (L u)).1 (hQL u)).2
    have hdef := caseB_subspace_deficit (by omega) hs1 hsn f hbal L hL hbdL
    have hterm_nn : ∀ ω : Vec (2 * n), Q ω = 0 → 0 ≤ (2 : ℤ) ^ (2 * n) - (W f ω) ^ 2 := by
      intro ω hω
      have hle := ((caseB_mod32_pointwise hn f h8 hbd ω).1 hω).2
      have h2n : (2 : ℤ) ^ (2 * n) = ((2 : ℤ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
      have hsq : |W f ω| ^ 2 ≤ ((2 : ℤ) ^ n) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
      rw [h2n, ← sq_abs (W f ω)]; linarith
    have hsum_img :
        ∑ u : Vec (2 * n - s), ((2 : ℤ) ^ (2 * n) - (W f (L u)) ^ 2) ≤ D0 := by
      have himg :
          ∑ ω ∈ Finset.univ.image L, ((2 : ℤ) ^ (2 * n) - (W f ω) ^ 2) =
          ∑ u : Vec (2 * n - s), ((2 : ℤ) ^ (2 * n) - (W f (L u)) ^ 2) :=
        Finset.sum_image (f := fun ω => (2 : ℤ) ^ (2 * n) - (W f ω) ^ 2) (g := L)
          (fun _ _ _ _ h => hL h)
      rw [← himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ω hω _ => hterm_nn ω (Finset.mem_filter.mp hω).2)
      intro ω hω
      rcases Finset.mem_image.mp hω with ⟨u, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQL u⟩
    linarith
  have hwt_rel : 2 * (wt Q : ℤ) = (2 : ℤ) ^ (2 * n) - W Q 0 := by
    have := W_zero_eq Q; linarith
  have hposN : (0 : ℤ) < (2 : ℤ) ^ (2 * n) := by positivity
  -- Split into `r = 0`, `r = 1`, `r = 2 (n ≥ 6)`!
  rcases hr_regime with hr1 | ⟨hr2, hn6⟩
  · have hr01 : r = 0 ∨ r = 1 := by omega
    rcases hr01 with rfl | rfl
    · -- `r = 0`: `γQ ≠ 0` (else `Q ≡ 0`, impossible by Theorem 4a), so `wt Q = 2^(2n-1)`!
      by_cases hγ : γQ = 0
      · apply caseB_Q_zero_impossible hn f hbal ?_ hbd
        intro ω
        have hq0 : Q ω = 0 := by
          rcases e0.surjective ω with ⟨⟨x, y, z⟩, rfl⟩
          have hx : x = 0 := by ext i; exact Fin.elim0 i
          have hy : y = 0 := by ext i; exact Fin.elim0 i
          simp [Q, hQ_eq, hx, hy, hγ]
        exact ((caseB_mod32_pointwise hn f h8 hbd ω).1 hq0).1
      · rw [if_neg hγ, mul_zero] at hWQ0
        norm_num at hMaster
        nlinarith
    · -- `r = 1`: split on `γQ` and `αQ · βQ`!
      by_cases hγ : γQ = 0
      · rw [if_pos hγ] at hWQ0
        have hpow : (2 : ℤ) ^ 1 * (2 : ℤ) ^ (2 * n - 2 * 1) = (2 : ℤ) ^ (2 * n - 1) := by
          rw [← pow_add]; congr 1; omega
        have h2pow : 2 * (2 : ℤ) ^ (2 * n - 1) = (2 : ℤ) ^ (2 * n) := by
          rw [← pow_succ']; congr 1; omega
        rcases zmod2_cases (dotProduct αQ βQ) with hab | hab
        · -- Type `0+`: `αQ 0 * βQ 0 = 0`, so `αQ 0 = 0` or `βQ 0 = 0` → codim-1 isotropic subspace!
          rw [hab, sgn_zero, mul_one] at hWQ0
          have hwtQ : 4 * (wt Q : ℤ) = (2 : ℤ) ^ (2 * n) := by nlinarith
          have hab_mul : αQ 0 * βQ 0 = 0 := by
            simpa [dotProduct, Fin.sum_univ_one] using hab
          have hD0_lb : (2 : ℤ) ^ n * (2 : ℤ) ^ (2 * n) ≤ D0 := by
            have hcast : 2 * n - 1 = 1 + (2 * n - 2 * 1) := by omega
            let eSplit : Vec (2 * n - 1) ≃ₗ[ZMod 2] (Vec 1 × Vec (2 * n - 2 * 1)) :=
              (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hcast.symm)).trans
                { toFun := fun v => (fun _ => v ⟨0, by omega⟩, fun j => v ⟨1 + j.1, by omega⟩)
                  invFun := fun p i => if h : i.1 = 0 then p.1 0 else p.2 ⟨i.1 - 1, by omega⟩
                  left_inv := fun v => by
                    ext i; dsimp only; by_cases h : i.1 = 0
                    · rw [dif_pos h]; congr 1; ext; dsimp; omega
                    · rw [dif_neg h]; congr 1; ext; dsimp; omega
                  right_inv := fun p => by
                    rcases p with ⟨a, b⟩
                    apply Prod.ext
                    · ext i; simp [Fin.eq_zero i]
                    · ext j; dsimp only; rw [dif_neg (by omega)]; congr 1; ext; dsimp; omega
                  map_add' := fun _ _ => by ext <;> simp
                  map_smul' := fun _ _ => by ext <;> simp }
            rcases zmod2_cases (αQ 0) with hα0 | hα1
            · -- `αQ = 0`: take `y = 0`!
              let L : Vec (2 * n - 1) →ₗ[ZMod 2] Vec (2 * n) :=
                { toFun := fun u => e0 ((eSplit u).1, 0, (eSplit u).2)
                  map_add' := fun u v => by rw [← map_add]; congr 1
                  map_smul' := fun c u => by rw [← map_smul]; congr 1 }
              have hL : Function.Injective L := by
                intro u v huv
                have h1 := e0.injective huv
                apply eSplit.injective
                ext i
                · exact congrFun (congrArg Prod.fst h1) i
                · exact congrFun (congrArg (fun p => p.2.2) h1) i
              have hQL : ∀ u, Q (L u) = 0 := by
                intro u; simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Q, hQ_eq, hγ,
                  dotProduct_zero, zero_dotProduct, add_zero]
                simp [dotProduct, hα0]
              have h := hD0_of_iso 1 (by decide) (by omega) L hL hQL
              simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using h
            · have hβ0 : βQ 0 = 0 := by
                rw [hα1, one_mul] at hab_mul; exact hab_mul
              let L : Vec (2 * n - 1) →ₗ[ZMod 2] Vec (2 * n) :=
                { toFun := fun u => e0 (0, (eSplit u).1, (eSplit u).2)
                  map_add' := fun u v => by rw [← map_add]; congr 1
                  map_smul' := fun c u => by rw [← map_smul]; congr 1 }
              have hL : Function.Injective L := by
                intro u v huv
                have h1 := e0.injective huv
                apply eSplit.injective
                ext i
                · exact congrFun (congrArg (fun p => p.2.1) h1) i
                · exact congrFun (congrArg (fun p => p.2.2) h1) i
              have hQL : ∀ u, Q (L u) = 0 := by
                intro u; simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Q, hQ_eq, hγ,
                  zero_dotProduct, dotProduct_zero, zero_add, add_zero]
                simp [dotProduct, hβ0]
              have h := hD0_of_iso 1 (by decide) (by omega) L hL hQL
              simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using h
          have h2n_ge16 : (16 : ℤ) ≤ (2 : ℤ) ^ n := by
            calc (16 : ℤ) = (2 : ℤ) ^ 4 := by norm_num
              _ ≤ (2 : ℤ) ^ n := pow_le_pow_right₀ (by decide) hn
          norm_num at hMaster
          nlinarith
        · -- Type `0-`: `wt Q = 3 * 2^(2n-2) ⇒ 64 * wt Q = 48 * 2^(2n) > 24 * 2^(2n)`!
          rw [hab, sgn_one] at hWQ0
          norm_num at hMaster
          nlinarith
      · -- Type `1` (`γQ ≠ 0`): `W Q 0 = 0 ⇒ wt Q = 2^(2n-1) ⇒ 64 * wt Q = 32 * 2^(2n) > 24 * 2^(2n)`!
        rw [if_neg hγ, mul_zero] at hWQ0
        norm_num at hMaster
        nlinarith
  · -- `r = 2`, `n ≥ 6` (`2^n ≥ 64`)!
    subst hr2
    have h2n_ge64 : (64 : ℤ) ≤ (2 : ℤ) ^ n := by
      calc (64 : ℤ) = (2 : ℤ) ^ 6 := by norm_num
        _ ≤ (2 : ℤ) ^ n := pow_le_pow_right₀ (by decide) hn6
    by_cases hγ : γQ = 0
    · rw [if_pos hγ] at hWQ0
      have hpow : (2 : ℤ) ^ 2 * (2 : ℤ) ^ (2 * n - 2 * 2) = (2 : ℤ) ^ (2 * n - 2) := by
        rw [← pow_add]; congr 1; omega
      have h4pow : 4 * (2 : ℤ) ^ (2 * n - 2) = (2 : ℤ) ^ (2 * n) := by
        have h4 : (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
        rw [h4, ← pow_add]; congr 1; omega
      rcases zmod2_cases (dotProduct αQ βQ) with hab | hab
      · -- Type `0+` (`αQ · βQ = 0`): construct explicit codim-2 isotropic subspace `V ⊆ Q^{-1}(0)`!
        rw [hab, sgn_zero, mul_one] at hWQ0
        have hwtQ : 8 * (wt Q : ℤ) = 3 * (2 : ℤ) ^ (2 * n) := by nlinarith
        -- Build a 2-dim isotropic subspace `W ⊆ Vec 2 × Vec 2` via linear map `ι : Vec 2 →ₗ (Vec 2 × Vec 2)`!
        have hex_W : ∃ ι : Vec 2 →ₗ[ZMod 2] (Vec 2 × Vec 2), Function.Injective ι ∧
            ∀ t : Vec 2, dotProduct (ι t).1 (ι t).2 + dotProduct αQ (ι t).1 + dotProduct βQ (ι t).2 = 0 := by
          by_cases hα : αQ = 0
          · refine ⟨{ toFun := fun t => (t, 0), map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by simp },
              fun t₁ t₂ h => congrArg Prod.fst h, fun t => by simp [hα]⟩
          · by_cases hβ : βQ = 0
            · refine ⟨{ toFun := fun t => (0, t), map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by simp },
                fun t₁ t₂ h => congrArg Prod.snd h, fun t => by simp [hβ]⟩
            · -- Both `αQ ≠ 0`, `βQ ≠ 0`, and `αQ · βQ = 0`: `ι(t) = (t 0 • βQ, t 1 • αQ)`!
              refine ⟨{ toFun := fun t => (t 0 • βQ, t 1 • αQ)
                        map_add' := fun t₁ t₂ => by
                          apply Prod.ext <;> ext i <;>
                            simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply,
                              smul_eq_mul] <;> ring
                        map_smul' := fun c t => by
                          apply Prod.ext <;> ext i <;>
                            simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply,
                              Pi.smul_apply, smul_eq_mul] <;> ring }, ?_, ?_⟩
              · rw [injective_iff_map_eq_zero]
                intro t ht
                have h0 : t 0 • βQ = 0 := congrArg Prod.fst ht
                have h1 : t 1 • αQ = 0 := congrArg Prod.snd ht
                ext i; fin_cases i
                · rcases zmod2_cases (t 0) with ht0 | ht0
                  · exact ht0
                  · rw [ht0, one_smul] at h0; exact absurd h0 hβ
                · rcases zmod2_cases (t 1) with ht1 | ht1
                  · exact ht1
                  · rw [ht1, one_smul] at h1; exact absurd h1 hα
              · intro t
                simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_dotProduct, dotProduct_smul, smul_eq_mul]
                rw [dotProduct_comm_vec βQ αQ, hab]; ring
        rcases hex_W with ⟨ι, hι_inj, hι_iso⟩
        have hcast : 2 * n - 2 = 2 + (2 * n - 2 * 2) := by omega
        let eSplit : Vec (2 * n - 2) ≃ₗ[ZMod 2] (Vec 2 × Vec (2 * n - 2 * 2)) :=
          (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hcast.symm)).trans
            { toFun := fun v => (fun i => v ⟨i.1, by omega⟩, fun j => v ⟨2 + j.1, by omega⟩)
              invFun := fun p i => if h : i.1 < 2 then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - 2, by omega⟩
              left_inv := fun v => by
                ext i; dsimp only; by_cases h : i.1 < 2
                · rw [dif_pos h]
                · rw [dif_neg h]; congr 1; ext; dsimp; omega
              right_inv := fun p => by
                rcases p with ⟨a, b⟩
                apply Prod.ext
                · ext i; simp [i.2]
                · ext j; dsimp only; rw [dif_neg (by omega)]; congr 1; ext; dsimp; omega
              map_add' := fun _ _ => by ext <;> simp
              map_smul' := fun _ _ => by ext <;> simp }
        let L : Vec (2 * n - 2) →ₗ[ZMod 2] Vec (2 * n) :=
          { toFun := fun u => e0 ((ι (eSplit u).1).1, (ι (eSplit u).1).2, (eSplit u).2)
            map_add' := fun u v => by rw [← map_add]; congr 1; simp [map_add]
            map_smul' := fun c u => by rw [← map_smul]; congr 1; simp [map_smul] }
        have hL : Function.Injective L := by
          intro u v huv
          have h1 := e0.injective huv
          have hιeq : ι (eSplit u).1 = ι (eSplit v).1 := by
            ext i
            · exact congrFun (congrArg Prod.fst h1) i
            · exact congrFun (congrArg (fun p => p.2.1) h1) i
          apply eSplit.injective
          ext i
          · exact congrFun (hι_inj hιeq) i
          · exact congrFun (congrArg (fun p => p.2.2) h1) i
        have hQL : ∀ u, Q (L u) = 0 := by
          intro u
          simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Q, hQ_eq, hγ, zero_dotProduct, add_zero]
          exact hι_iso (eSplit u).1
        have hD0_lb := hD0_of_iso 2 (by decide) (by omega) L hL hQL
        have hpow_lb : (2 : ℤ) ^ (n - 2 + 1) = (2 : ℤ) ^ (n - 1) := by congr 1; omega
        have h2n_eq : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
        rw [hpow_lb] at hD0_lb
        norm_num at hMaster
        nlinarith
      · -- Type `0-` (`αQ · βQ = 1`): `wt Q = 5 * 2^(2n-3) ⇒ 64 * wt Q = 40 * 2^(2n)`, plus `D0 ≥ 2^(2n)`!
        rw [hab, sgn_one] at hWQ0
        norm_num at hMaster
        nlinarith
    · -- Type `1` (`γQ ≠ 0`): `W Q 0 = 0 ⇒ wt Q = 2^(2n-1)`, AND `{(x, 0, z) : αQ·x + γQ·z = 0}` has codim 3!
      rw [if_neg hγ, mul_zero] at hWQ0
      have hwtQ : 2 * (wt Q : ℤ) = (2 : ℤ) ^ (2 * n) := by linarith
      -- Pick index `i₀` where `γQ i₀ = 1`, parameterize `{(x, z) : αQ·x + γQ·z = 0}` by `Vec (2*n - 3)`!
      have hex_i : ∃ i : Fin (2 * n - 2 * 2), γQ i = 1 := by
        by_contra hall; push Not at hall; apply hγ; ext i
        rcases zmod2_cases (γQ i) with h | h
        · exact h
        · exact absurd h (hall i)
      rcases hex_i with ⟨i₀, hi₀⟩
      have hcard_ne : Fintype.card {j : Fin (2 * n - 2 * 2) // j ≠ i₀} = 2 * n - 5 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]; omega
      let eIdx : Fin (2 * n - 5) ≃ {j : Fin (2 * n - 2 * 2) // j ≠ i₀} :=
        (Fintype.equivFinOfCardEq hcard_ne).symm
      have hcast : 2 * n - 3 = 2 + (2 * n - 5) := by omega
      let eSplit : Vec (2 * n - 3) ≃ₗ[ZMod 2] (Vec 2 × Vec (2 * n - 5)) :=
        (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hcast.symm)).trans
          { toFun := fun v => (fun i => v ⟨i.1, by omega⟩, fun j => v ⟨2 + j.1, by omega⟩)
            invFun := fun p i => if h : i.1 < 2 then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - 2, by omega⟩
            left_inv := fun v => by
              ext i; dsimp only; by_cases h : i.1 < 2
              · rw [dif_pos h]
              · rw [dif_neg h]; congr 1; ext; dsimp; omega
            right_inv := fun p => by
              rcases p with ⟨a, b⟩
              apply Prod.ext
              · ext i; simp [i.2]
              · ext j; dsimp only; rw [dif_neg (by omega)]; congr 1; ext; dsimp; omega
            map_add' := fun _ _ => by ext <;> simp
            map_smul' := fun _ _ => by ext <;> simp }
      let zOf : (Vec 2 × Vec (2 * n - 5)) →ₗ[ZMod 2] Vec (2 * n - 2 * 2) :=
        { toFun := fun p j =>
            if hj : j = i₀ then dotProduct αQ p.1 + ∑ k : Fin (2 * n - 5), γQ (eIdx k).1 * p.2 k
            else p.2 (eIdx.symm ⟨j, hj⟩)
          map_add' := fun p q => by
            ext j; by_cases hj : j = i₀
            · simp only [hj, ↓reduceDIte, Pi.add_apply, Prod.fst_add, Prod.snd_add, dotProduct_add,
                mul_add, Finset.sum_add_distrib]; ring
            · simp [hj]
          map_smul' := fun c p => by
            ext j; by_cases hj : j = i₀
            · simp only [hj, ↓reduceDIte, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
                dotProduct_smul, smul_eq_mul, RingHom.id_apply]
              rw [mul_add, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun k _ => by ring
            · simp [hj] }
      have hzOf_dot : ∀ p : Vec 2 × Vec (2 * n - 5), dotProduct γQ (zOf p) = dotProduct αQ p.1 := by
        intro p
        simp only [dotProduct]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        have h0 : γQ i₀ * zOf p i₀ = dotProduct αQ p.1 + ∑ k : Fin (2 * n - 5), γQ (eIdx k).1 * p.2 k := by
          simp [zOf, hi₀]
        have hrest : ∑ j ∈ Finset.univ.erase i₀, γQ j * zOf p j =
            ∑ k : Fin (2 * n - 5), γQ (eIdx k).1 * p.2 k := by
          have hsub : ∑ j ∈ Finset.univ.erase i₀, γQ j * zOf p j =
              ∑ j : {j : Fin (2 * n - 2 * 2) // j ≠ i₀}, γQ j.1 * zOf p j.1 := by
            exact Finset.sum_subtype (Finset.univ.erase i₀)
              (p := fun j => j ≠ i₀) (fun j => by simp) (fun j => γQ j * zOf p j)
          rw [hsub, ← Equiv.sum_comp eIdx]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hne : (eIdx k).1 ≠ i₀ := (eIdx k).2
          simp [zOf, hne]
        rw [h0, hrest]
        calc dotProduct αQ p.1 + (∑ k : Fin (2 * n - 5), γQ (eIdx k).1 * p.2 k) +
              ∑ k : Fin (2 * n - 5), γQ (eIdx k).1 * p.2 k
            = dotProduct αQ p.1 + ((∑ k : Fin (2 * n - 5), γQ (eIdx k).1 * p.2 k) +
                ∑ k : Fin (2 * n - 5), γQ (eIdx k).1 * p.2 k) := by ring
          _ = dotProduct αQ p.1 := by rw [zmod2_add_self, add_zero]
      let L : Vec (2 * n - 3) →ₗ[ZMod 2] Vec (2 * n) :=
        { toFun := fun u => e0 ((eSplit u).1, 0, zOf (eSplit u))
          map_add' := fun u v => by rw [← map_add]; congr 1; simp [map_add]
          map_smul' := fun c u => by rw [← map_smul]; congr 1; simp [map_smul] }
      have hL : Function.Injective L := by
        intro u v huv
        have h1 := e0.injective huv
        have hx : (eSplit u).1 = (eSplit v).1 := (Prod.mk.inj h1).1
        have hz : zOf (eSplit u) = zOf (eSplit v) := (Prod.mk.inj (Prod.mk.inj h1).2).2
        have hy : (eSplit u).2 = (eSplit v).2 := by
          ext k
          have hk := congrFun hz (eIdx k).1
          have hne : (eIdx k).1 ≠ i₀ := (eIdx k).2
          simpa [zOf, hne] using hk
        apply eSplit.injective
        ext i
        · exact congrFun hx i
        · exact congrFun hy i
      have hQL : ∀ u, Q (L u) = 0 := by
        intro u
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Q, hQ_eq, dotProduct_zero, zero_add, add_zero,
          hzOf_dot, zmod2_add_self]
      have hD0_lb := hD0_of_iso 3 (by decide) (by omega) L hL hQL
      have hpow_lb : (2 : ℤ) ^ (n - 3 + 1) = (2 : ℤ) ^ (n - 2) := by congr 1; omega
      have h4pow : 4 * (2 : ℤ) ^ (n - 2) = (2 : ℤ) ^ n := by
        have h4 : (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
        rw [h4, ← pow_add]; congr 1; omega
      rw [hpow_lb] at hD0_lb
      norm_num at hMaster
      nlinarith

end NLB12Unrestricted
