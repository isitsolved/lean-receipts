import Mathlib
import ATGBreakthroughs.ATGInputs
import ATGBreakthroughs.Path1_SquarefreeValues
import ATGBreakthroughs.Path1_GeneralRange3
import ATGBreakthroughs.Path1_LocalRoots

/-!
# Path 1 (Part 4): End-to-End Power-Saving Squarefree Values Asymptotic

Eliminates ALL abstract sieve hypotheses (`count`, `mainTerm`, `hsieve`) from Path 1 and proves
the literal, zero-caveat headline theorem **`sqfree_values_power_saving_asymptotic`**:

Conditional **ONLY** on `ATGTheoremB_Affine`, for **every** `ℚ`-squarefree polynomial
`f ∈ ℤ[X]` of degree `d ≥ 2` (irreducible or reducible), letting
`γ = range3Exponent hB d = 1 / (4 d (2 + C(2d, 1/8))) > 0`, there exist `X₀ : ℕ` and `K > 0`
such that for all `X ≥ X₀`:
$$\left|\#\{1 \le n \le X : \operatorname{Squarefree}(|f(n)|)\} - c_f \cdot X\right| \le K \cdot X^{1 - \gamma / 2},$$
where $c_f = \sum_{m=1}^{\infty} \frac{\mu(m)\,\rho_f(m^2)}{m^2}$ is the exact singular series.
-/

open scoped BigOperators
open Polynomial

namespace ATGBreakthroughs.Path1

/-- Exact count of integers `1 ≤ n ≤ X` for which `|f(n)|` is squarefree. -/
noncomputable def sqfreeCount (f : Polynomial ℤ) (X : ℕ) : ℕ :=
  letI := Classical.propDecidable
  ((Finset.Icc 1 X).filter fun n : ℕ => Squarefree (f.eval (n : ℤ)).natAbs).card

/-- Term `μ(m) · ρ_f(m²) / m²` (and `0` at `m = 0`) of the squarefree singular series. -/
noncomputable def sqfreeDensityTerm (f : Polynomial ℤ) (m : ℕ) : ℝ :=
  if m = 0 then 0
  else (ArithmeticFunction.moebius m : ℝ) * (rho f (m ^ 2) : ℝ) / ((m : ℝ) ^ 2)

/-- Exact squarefree density constant `c_f = ∑_{m=1}^∞ μ(m) · ρ_f(m²) / m²`. -/
noncomputable def sqfreeDensity (f : Polynomial ℤ) : ℝ :=
  ∑' m : ℕ, sqfreeDensityTerm f m

/-! ## Step 1: Elementary `m^{-3/2}` Telescoping Tail Bound & Summability of `c_f` -/

/-- For every `m ≥ 2`, `1 / m^(3/2) ≤ 2 / √(m - 1) - 2 / √m`. -/
lemma inv_rpow_three_halves_le_sub_sqrt {m : ℕ} (hm : 2 ≤ m) :
    (1 : ℝ) / (m : ℝ) ^ (3 / 2 : ℝ) ≤
      2 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 2 / Real.sqrt (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  set a := Real.sqrt ((m - 1 : ℕ) : ℝ)
  set b := Real.sqrt (m : ℝ)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hm1_pos
  have hb_pos : 0 < b := Real.sqrt_pos.mpr hm_pos
  have ha_sq : a ^ 2 = ((m - 1 : ℕ) : ℝ) := Real.sq_sqrt hm1_pos.le
  have hb_sq : b ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
  have hdiff_sq : b ^ 2 - a ^ 2 = 1 := by
    rw [hb_sq, ha_sq, Nat.cast_sub (by omega : 1 ≤ m)]; push_cast; ring
  have hab : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast (show m - 1 ≤ m by omega))
  have hm32 : (m : ℝ) ^ (3 / 2 : ℝ) = b ^ 3 := by
    have h1 : (m : ℝ) ^ (3 / 2 : ℝ) = ((m : ℝ) ^ (1 / 2 : ℝ)) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
    rw [h1, ← Real.sqrt_eq_rpow]
  rw [hm32]
  have hsub_eq : 2 / a - 2 / b = 2 / (a * b * (a + b)) := by
    have hprod : (b - a) * (a + b) = 1 := by linarith
    have h1 : 2 / a - 2 / b = 2 * (b - a) / (a * b) := by field_simp
    rw [h1]
    have ha_b_pos : 0 < a + b := by linarith
    field_simp
    linarith
  rw [hsub_eq]
  have hden_le : a * b * (a + b) ≤ 2 * b ^ 3 := by nlinarith
  have h1 : (1 : ℝ) / b ^ 3 = 2 / (2 * b ^ 3) := by field_simp
  rw [h1]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_le

/-- Finite telescoping sum: `∑_{m ∈ Ioc Y₁ N} 1 / m^(3/2) ≤ 2 / √Y₁` for all `1 ≤ Y₁`. -/
lemma sum_Ioc_inv_rpow_three_halves_le {Y₁ N : ℕ} (hY₁ : 1 ≤ Y₁) :
    ∑ m ∈ Finset.Ioc Y₁ N, (1 : ℝ) / (m : ℝ) ^ (3 / 2 : ℝ) ≤ 2 / Real.sqrt (Y₁ : ℝ) := by
  by_cases hle : Y₁ ≤ N
  · have htele : ∀ k : ℕ,
        ∑ m ∈ Finset.Ioc Y₁ (Y₁ + k), (1 : ℝ) / (m : ℝ) ^ (3 / 2 : ℝ) ≤
          2 / Real.sqrt (Y₁ : ℝ) - 2 / Real.sqrt ((Y₁ + k : ℕ) : ℝ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hsplit : Finset.Ioc Y₁ (Y₁ + (k + 1)) =
            insert (Y₁ + k + 1) (Finset.Ioc Y₁ (Y₁ + k)) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hnotmem : Y₁ + k + 1 ∉ Finset.Ioc Y₁ (Y₁ + k) := by
          simp only [Finset.mem_Ioc]; omega
        rw [hsplit, Finset.sum_insert hnotmem]
        have hstep := inv_rpow_three_halves_le_sub_sqrt (m := Y₁ + k + 1) (by omega)
        have hsub : Y₁ + k + 1 - 1 = Y₁ + k := by omega
        rw [hsub] at hstep
        have hadd_eq : Y₁ + (k + 1) = Y₁ + k + 1 := by omega
        rw [hadd_eq]
        linarith
    have heq : Y₁ + (N - Y₁) = N := Nat.add_sub_of_le hle
    have h1 := heq ▸ htele (N - Y₁)
    have hnonneg : 0 ≤ 2 / Real.sqrt (N : ℝ) := by positivity
    linarith
  · have hemp : Finset.Ioc Y₁ N = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity

/-- **Lemma B1 (Absolute Convergence & Power-Saving Tail of `sqfreeDensity f`)**:
For any `ℚ`-squarefree `f ∈ ℤ[X]`, `sqfreeDensityTerm f` is summable and there exists
`C_tail > 0` such that for every `Y₁ ≥ 1`,
`|sqfreeDensity f - ∑ m ∈ Icc 1 Y₁, sqfreeDensityTerm f m| ≤ C_tail / √Y₁`. -/
theorem sqfreeDensity_summable_and_tail {f : Polynomial ℤ}
    (hsqf : Squarefree (f.map (Int.castRingHom ℚ))) :
    Summable (sqfreeDensityTerm f) ∧
    ∃ C_tail : ℝ, 0 < C_tail ∧ ∀ Y₁ : ℕ, 1 ≤ Y₁ →
      |sqfreeDensity f - ∑ m ∈ Finset.Icc 1 Y₁, sqfreeDensityTerm f m| ≤
        C_tail / Real.sqrt (Y₁ : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ := rho_sq_le_rpow hsqf (show (0 : ℝ) < 1 / 2 by norm_num)
  have hterm_le : ∀ m : ℕ, |sqfreeDensityTerm f m| ≤ C * ((1 : ℝ) / (m : ℝ) ^ (3 / 2 : ℝ)) := by
    intro m
    by_cases hm0 : m = 0
    · subst hm0
      simp [sqfreeDensityTerm]
    · have hm1 : 1 ≤ m := by omega
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      unfold sqfreeDensityTerm
      simp only [hm0, ↓reduceIte]
      have hrho_abs : |(rho f (m ^ 2) : ℝ)| = (rho f (m ^ 2) : ℝ) :=
        abs_of_nonneg (Nat.cast_nonneg _)
      have hm2_abs : |(m : ℝ) ^ 2| = (m : ℝ) ^ 2 :=
        abs_of_nonneg (pow_nonneg hm_pos.le 2)
      rw [abs_div, abs_mul, hrho_abs, hm2_abs]
      have hmu := abs_moebius_le_one m
      have hrho := hC m hm1
      have hnum : |(ArithmeticFunction.moebius m : ℝ)| * (rho f (m ^ 2) : ℝ) ≤
          C * (m : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 : |(ArithmeticFunction.moebius m : ℝ)| * (rho f (m ^ 2) : ℝ) ≤
            1 * (rho f (m ^ 2) : ℝ) := mul_le_mul_of_nonneg_right hmu (Nat.cast_nonneg _)
        linarith
      have hdiv : |(ArithmeticFunction.moebius m : ℝ)| * (rho f (m ^ 2) : ℝ) / (m : ℝ) ^ 2 ≤
          C * (m : ℝ) ^ (1 / 2 : ℝ) / (m : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hnum (pow_nonneg hm_pos.le 2)
      have hrpow_eq : C * (m : ℝ) ^ (1 / 2 : ℝ) / (m : ℝ) ^ 2 =
          C * ((1 : ℝ) / (m : ℝ) ^ (3 / 2 : ℝ)) := by
        have hsplit : (m : ℝ) ^ (2 : ℕ) = (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_add hm_pos, ← Real.rpow_natCast]; norm_num
        rw [hsplit]
        have hne1 : (m : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
        have hne2 : (m : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
        field_simp
      rwa [hrpow_eq] at hdiv
  have hsum_p : Summable (fun m : ℕ => C * ((1 : ℝ) / (m : ℝ) ^ (3 / 2 : ℝ))) :=
    (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left C
  have hsummable : Summable (sqfreeDensityTerm f) :=
    Summable.of_norm_bounded hsum_p (fun m => by simpa [Real.norm_eq_abs] using hterm_le m)
  refine ⟨hsummable, 2 * C, by positivity, fun Y₁ hY₁ => ?_⟩
  have hsum_range : ∑ m ∈ Finset.Icc 1 Y₁, sqfreeDensityTerm f m =
      ∑ m ∈ Finset.range (Y₁ + 1), sqfreeDensityTerm f m := by
    have hsplit : Finset.range (Y₁ + 1) = insert 0 (Finset.Icc 1 Y₁) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h0not : 0 ∉ Finset.Icc 1 Y₁ := by simp
    rw [hsplit, Finset.sum_insert h0not]
    simp [sqfreeDensityTerm]
  rw [hsum_range]
  have hhas : Filter.Tendsto (fun N => ∑ m ∈ Finset.range N, sqfreeDensityTerm f m)
      Filter.atTop (nhds (sqfreeDensity f)) := hsummable.hasSum.tendsto_sum_nat
  have hdiff_tendsto :
      Filter.Tendsto
        (fun N => |(∑ m ∈ Finset.range N, sqfreeDensityTerm f m) -
          ∑ m ∈ Finset.range (Y₁ + 1), sqfreeDensityTerm f m|)
        Filter.atTop
        (nhds |sqfreeDensity f - ∑ m ∈ Finset.range (Y₁ + 1), sqfreeDensityTerm f m|) :=
    (hhas.sub tendsto_const_nhds).abs
  refine le_of_tendsto hdiff_tendsto ?_
  filter_upwards [Filter.eventually_ge_atTop (Y₁ + 1)] with N hN
  have hsub : ∑ m ∈ Finset.range N, sqfreeDensityTerm f m -
      ∑ m ∈ Finset.range (Y₁ + 1), sqfreeDensityTerm f m =
      ∑ m ∈ Finset.Ioc Y₁ (N - 1), sqfreeDensityTerm f m := by
    have hunion : Finset.range N = Finset.range (Y₁ + 1) ∪ Finset.Ioc Y₁ (N - 1) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.range (Y₁ + 1)) (Finset.Ioc Y₁ (N - 1)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_range] at hx1; rw [Finset.mem_Ioc] at hx2; omega
    rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
  rw [hsub]
  calc
    |∑ m ∈ Finset.Ioc Y₁ (N - 1), sqfreeDensityTerm f m|
        ≤ ∑ m ∈ Finset.Ioc Y₁ (N - 1), |sqfreeDensityTerm f m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.Ioc Y₁ (N - 1), C * ((1 : ℝ) / (m : ℝ) ^ (3 / 2 : ℝ)) :=
          Finset.sum_le_sum fun m _ => hterm_le m
    _ = C * ∑ m ∈ Finset.Ioc Y₁ (N - 1), (1 : ℝ) / (m : ℝ) ^ (3 / 2 : ℝ) :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ C * (2 / Real.sqrt (Y₁ : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_Ioc_inv_rpow_three_halves_le hY₁) hC_pos.le
    _ = 2 * C / Real.sqrt (Y₁ : ℝ) := by ring

/-! ## Step 2: Exact Lattice-Point Count in Residue Classes & Range-1 Möbius Sum -/

/-- Exact residue-class count error: `|#{1 ≤ n ≤ X : n ≡ a (mod m)} - X / m| ≤ 1`. -/
lemma card_filter_mod_approx (X : ℕ) {m a : ℕ} (hm : 1 ≤ m) (ha : a < m) :
    |(((Finset.Icc 1 X).filter fun n : ℕ => n % m = a).card : ℝ) - (X : ℝ) / (m : ℝ)| ≤ 1 := by
  set N := ((Finset.Icc 1 X).filter fun n : ℕ => n % m = a).card
  have hupper : N ≤ X / m + 1 := by
    have h1 := card_filter_modEq_le X m a
    have hmod : a % m = a := Nat.mod_eq_of_lt ha
    simpa [N, hmod] using h1
  have hlower : X / m ≤ N := by
    by_cases ha0 : a = 0
    · subst ha0
      have hmaps : ∀ k ∈ Finset.Icc 1 (X / m),
          k * m ∈ (Finset.Icc 1 X).filter (fun n : ℕ => n % m = 0) := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨Nat.mul_pos hk.1 hm, ?_⟩, Nat.mul_mod_left k m⟩
        exact le_trans (Nat.mul_le_mul_right m hk.2) (Nat.div_mul_le_self X m)
      have hinj : Set.InjOn (fun k => k * m) (Finset.Icc 1 (X / m) : Set ℕ) := by
        intro x _ y _ heq
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) heq
      have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
      simpa [N, Nat.card_Icc] using hcard
    · have ha1 : 1 ≤ a := by omega
      have hmaps : ∀ k ∈ Finset.range (X / m),
          k * m + a ∈ (Finset.Icc 1 X).filter (fun n : ℕ => n % m = a) := by
        intro k hk
        rw [Finset.mem_range] at hk
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, ?_⟩, ?_⟩
        · have hk1 : (k + 1) * m ≤ (X / m) * m := Nat.mul_le_mul_right m hk
          have hxm : (X / m) * m ≤ X := Nat.div_mul_le_self X m
          rw [add_mul, one_mul] at hk1
          omega
        · rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt ha]
      have hinj : Set.InjOn (fun k => k * m + a) (Finset.range (X / m) : Set ℕ) := by
        intro x _ y _ heq
        dsimp only at heq
        have h1 : x * m = y * m := by omega
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) h1
      have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
      simpa [N, Finset.card_range] using hcard
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv_ge : ((X / m : ℕ) : ℝ) ≤ (X : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]
    exact_mod_cast Nat.div_mul_le_self X m
  have hdiv_lt : (X : ℝ) / (m : ℝ) < ((X / m : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hm_pos]
    have hnat : X < (X / m + 1) * m := by
      have h1 := Nat.div_add_mod X m
      have h2 := Nat.mod_lt X (by omega : 0 < m)
      rw [add_mul, one_mul, mul_comm]
      omega
    have hR : (X : ℝ) < (((X / m + 1) * m : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR
    linarith
  have hN_ge : ((X / m : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hlower
  have hN_le : (N : ℝ) ≤ ((X / m : ℕ) : ℝ) + 1 := by exact_mod_cast hupper
  rw [abs_le]
  constructor <;> linarith

/-- Splitting `#{1 ≤ n ≤ X : m ∣ f(n)}` across local roots `a ∈ localRoots f m`. -/
lemma card_filter_dvd_eq_sum_localRoots (f : Polynomial ℤ) (X : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ((Finset.Icc 1 X).filter fun n : ℕ => (m : ℤ) ∣ f.eval (n : ℤ)).card =
      ∑ a ∈ localRoots f m, ((Finset.Icc 1 X).filter fun n : ℕ => n % m = a).card := by
  have hcongr_iff : ∀ n : ℕ, (m : ℤ) ∣ f.eval (n : ℤ) ↔ (m : ℤ) ∣ f.eval ((n % m : ℕ) : ℤ) := by
    intro n
    have hdiv_step : (m : ℤ) ∣ ((n : ℤ) - ((n % m : ℕ) : ℤ)) := by
      refine ⟨(n / m : ℕ), ?_⟩
      have h := Nat.div_add_mod n m
      have hZ : (m : ℤ) * ((n / m : ℕ) : ℤ) + ((n % m : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast h
      linarith
    have hsub : (m : ℤ) ∣ f.eval (n : ℤ) - f.eval ((n % m : ℕ) : ℤ) :=
      dvd_trans hdiv_step (eval_sub_dvd f (n : ℤ) ((n % m : ℕ) : ℤ))
    constructor
    · intro h; simpa using dvd_sub h hsub
    · intro h; simpa using dvd_add h hsub
  rw [← Finset.card_biUnion]
  · congr 1
    ext n
    simp only [Finset.mem_filter, Finset.mem_biUnion, localRoots, Finset.mem_range]
    constructor
    · rintro ⟨hnI, hdvd⟩
      refine ⟨n % m, ⟨Nat.mod_lt n (by omega), (hcongr_iff n).mp hdvd⟩, hnI, rfl⟩
    · rintro ⟨a, ⟨_, ha_dvd⟩, hnI, rfl⟩
      exact ⟨hnI, (hcongr_iff n).mpr ha_dvd⟩
  · intro a _ b _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_filter]
    intro n _ h1 h2
    exact hne (h1.symm.trans h2)

/-- Counting bound for a fixed modulus `m ≥ 1`:
`#{1 ≤ n ≤ X : m ∣ f(n)} ≤ rho f m * (X / m + 1)`. -/
lemma card_filter_dvd_le (f : Polynomial ℤ) (X : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (((Finset.Icc 1 X).filter fun n : ℕ => (m : ℤ) ∣ f.eval (n : ℤ)).card : ℝ) ≤
      (rho f m : ℝ) * ((X : ℝ) / (m : ℝ) + 1) := by
  rw [card_filter_dvd_eq_sum_localRoots f X hm]
  push_cast
  calc
    ∑ a ∈ localRoots f m, (((Finset.Icc 1 X).filter fun n : ℕ => n % m = a).card : ℝ)
        ≤ ∑ _a ∈ localRoots f m, ((X : ℝ) / (m : ℝ) + 1) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have ha_lt : a < m := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
          have h := (abs_le.mp (card_filter_mod_approx X hm ha_lt)).2
          linarith
    _ = (rho f m : ℝ) * ((X : ℝ) / (m : ℝ) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]; rfl

/-- Exact approximation for `#{1 ≤ n ≤ X : m² ∣ f(n)}`:
`|#{n : m² ∣ f(n)} - (ρ_f(m²) / m²) X| ≤ ρ_f(m²)`. -/
lemma card_filter_sq_dvd_approx (f : Polynomial ℤ) (X : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    |(((Finset.Icc 1 X).filter fun n : ℕ => ((m ^ 2 : ℕ) : ℤ) ∣ f.eval (n : ℤ)).card : ℝ) -
      (rho f (m ^ 2) : ℝ) / ((m : ℝ) ^ 2) * (X : ℝ)| ≤ (rho f (m ^ 2) : ℝ) := by
  have hm2 : 1 ≤ m ^ 2 := by nlinarith
  rw [card_filter_dvd_eq_sum_localRoots f X hm2]
  have hrhs : (rho f (m ^ 2) : ℝ) / ((m : ℝ) ^ 2) * (X : ℝ) =
      ∑ _a ∈ localRoots f (m ^ 2), (X : ℝ) / ((m ^ 2 : ℕ) : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    push_cast
    unfold rho
    ring
  rw [Nat.cast_sum, hrhs, ← Finset.sum_sub_distrib]
  calc
    |∑ a ∈ localRoots f (m ^ 2),
        ((((Finset.Icc 1 X).filter fun n : ℕ => n % m ^ 2 = a).card : ℝ) -
          (X : ℝ) / ((m ^ 2 : ℕ) : ℝ))|
        ≤ ∑ a ∈ localRoots f (m ^ 2),
            |(((Finset.Icc 1 X).filter fun n : ℕ => n % m ^ 2 = a).card : ℝ) -
              (X : ℝ) / ((m ^ 2 : ℕ) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ localRoots f (m ^ 2), (1 : ℝ) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have ha_lt : a < m ^ 2 := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
          exact card_filter_mod_approx X hm2 ha_lt
    _ = (rho f (m ^ 2) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]; rfl

/-! ## Step 3: Maximal Square-Root Divisor `maxSqRoot` & Smooth Mid-Divisor Extraction -/

/-- Maximal square-root divisor `s = ∏ p ∈ k.primeFactors, p^(v_p(k)/2)` of `k : ℕ`. -/
def maxSqRoot (k : ℕ) : ℕ :=
  ∏ p ∈ k.primeFactors, p ^ (k.factorization p / 2)

lemma maxSqRoot_pos (k : ℕ) : 0 < maxSqRoot k := by
  unfold maxSqRoot
  exact Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

lemma maxSqRoot_factorization (k p : ℕ) :
    (maxSqRoot k).factorization p = k.factorization p / 2 := by
  unfold maxSqRoot
  have hprod_ne : ∀ q ∈ k.primeFactors, q ^ (k.factorization q / 2) ≠ 0 := fun q hq =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero
  rw [Nat.factorization_prod hprod_ne]
  simp only [Finsupp.finsetSum_apply]
  have hterm : ∀ q ∈ k.primeFactors,
      (q ^ (k.factorization q / 2)).factorization p = if q = p then k.factorization p / 2 else 0 := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    rw [Nat.factorization_pow, Finsupp.smul_apply, hq_prime.factorization, Finsupp.single_apply]
    split_ifs with hqp
    · subst hqp; simp
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' k.primeFactors p]
  by_cases hp : p ∈ k.primeFactors
  · simp [hp]
  · simp only [hp, ↓reduceIte]
    have h0 : k.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hp
    simp [h0]

lemma maxSqRoot_sq_dvd {k : ℕ} (hk : 1 ≤ k) : (maxSqRoot k) ^ 2 ∣ k := by
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 (maxSqRoot_pos k).ne') (by omega)]
  intro p
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, maxSqRoot_factorization k p]
  omega

lemma sq_dvd_iff_dvd_maxSqRoot {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    m ^ 2 ∣ k ↔ m ∣ maxSqRoot k := by
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 (by omega)) (by omega),
    ← Nat.factorization_le_iff_dvd (by omega) (maxSqRoot_pos k).ne']
  constructor <;> intro h p
  · have hp := h p
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hp
    rw [maxSqRoot_factorization k p]
    omega
  · have hp := h p
    rw [maxSqRoot_factorization k p] at hp
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    omega

lemma squarefree_iff_maxSqRoot_eq_one {k : ℕ} (hk : 1 ≤ k) :
    Squarefree k ↔ maxSqRoot k = 1 := by
  constructor
  · intro hsqf
    exact Nat.isUnit_iff.mp (hsqf (maxSqRoot k) (by simpa [sq] using maxSqRoot_sq_dvd hk))
  · intro h1 r hr
    have hr_pos : 1 ≤ r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      rw [hr0, zero_mul, zero_dvd_iff] at hr
      omega
    have hr_dvd : r ∣ maxSqRoot k := (sq_dvd_iff_dvd_maxSqRoot hk hr_pos).mp (by simpa [sq] using hr)
    rw [h1] at hr_dvd
    exact isUnit_of_dvd_one hr_dvd

/-- Exact Möbius divisor sum: `∑ m ∈ s.divisors, μ(m) = if s = 1 then 1 else 0` for `s : ℕ`. -/
lemma sum_moebius_divisors_real (s : ℕ) :
    ∑ m ∈ s.divisors, (ArithmeticFunction.moebius m : ℝ) = if s = 1 then 1 else 0 := by
  have hZ : ∑ m ∈ s.divisors, (ArithmeticFunction.moebius m : ℤ) = if s = 1 then 1 else 0 := by
    have h := congrArg (fun g : ArithmeticFunction ℤ => g s) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply] at h
    simpa [ArithmeticFunction.one_apply] using h
  have hcast : ((∑ m ∈ s.divisors, (ArithmeticFunction.moebius m : ℤ) : ℤ) : ℝ) =
      ((if s = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) := by exact_mod_cast hZ
  push_cast at hcast
  split_ifs at hcast ⊢ <;> simpa using hcast

/-- If `s > Y₁` (`1 ≤ Y₁`) and every prime divisor of `s` is `≤ Y₁`, then `s` has a divisor
`m` in the medium range `Y₁ < m ≤ Y₁²`. -/
lemma exists_mid_divisor_of_smooth {Y₁ : ℕ} (hY₁ : 1 ≤ Y₁) :
    ∀ s : ℕ, Y₁ < s → (∀ p : ℕ, p.Prime → p ∣ s → p ≤ Y₁) →
      ∃ m : ℕ, m ∣ s ∧ Y₁ < m ∧ m ≤ Y₁ ^ 2 := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hs_gt hsmooth
    by_cases hle : s ≤ Y₁ ^ 2
    · exact ⟨s, dvd_refl s, hs_gt, hle⟩
    · have hs_ne1 : s ≠ 1 := by omega
      obtain ⟨p, hp, hps⟩ := Nat.exists_prime_and_dvd hs_ne1
      have hp_le : p ≤ Y₁ := hsmooth p hp hps
      set s' := s / p
      have hs'_mul : p * s' = s := Nat.mul_div_cancel' hps
      have hs'_lt : s' < s := Nat.div_lt_self (by omega) hp.one_lt
      have hs'_gt : Y₁ < s' := by
        by_contra hle'
        push Not at hle'
        have h1 : p * s' ≤ Y₁ * Y₁ := Nat.mul_le_mul hp_le hle'
        rw [hs'_mul, ← sq] at h1
        omega
      have hs'_smooth : ∀ q : ℕ, q.Prime → q ∣ s' → q ≤ Y₁ := fun q hq hqs' =>
        hsmooth q hq (dvd_trans hqs' ⟨p, by rw [mul_comm, hs'_mul]⟩)
      obtain ⟨m, hm_dvd, hm_gt, hm_le⟩ := ih s' hs'_lt hs'_gt hs'_smooth
      exact ⟨m, dvd_trans hm_dvd ⟨p, by rw [mul_comm, hs'_mul]⟩, hm_gt, hm_le⟩

/-! ## Step 4: Modular Sieve-Range Lemmas -/

/-- Truncated Möbius indicator `M_{Y₁}(f, n) = ∑_{1 ≤ m ≤ Y₁, m² ∣ f(n)} μ(m)`. -/
noncomputable def mobiusTrunc (f : Polynomial ℤ) (Y₁ n : ℕ) : ℝ :=
  ∑ m ∈ (Finset.Icc 1 Y₁).filter (fun m : ℕ => ((m ^ 2 : ℕ) : ℤ) ∣ f.eval (n : ℤ)),
    (ArithmeticFunction.moebius m : ℝ)

lemma sum_mobiusTrunc_swap (f : Polynomial ℤ) (X Y₁ : ℕ) :
    ∑ n ∈ Finset.Icc 1 X, mobiusTrunc f Y₁ n =
      ∑ m ∈ Finset.Icc 1 Y₁,
        (ArithmeticFunction.moebius m : ℝ) *
          (((Finset.Icc 1 X).filter fun n : ℕ => ((m ^ 2 : ℕ) : ℤ) ∣ f.eval (n : ℤ)).card : ℝ) := by
  unfold mobiusTrunc
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Polynomial `f ≠ 0` has at most `f.natDegree` integer roots in `Icc 1 X`. -/
lemma card_roots_Icc_le {f : Polynomial ℤ} (hf : f ≠ 0) (X : ℕ) :
    ((Finset.Icc 1 X).filter fun n : ℕ => f.eval (n : ℤ) = 0).card ≤ f.natDegree := by
  have hmaps : ∀ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => f.eval (n : ℤ) = 0),
      (n : ℤ) ∈ f.roots.toFinset := by
    intro n hn
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf, Polynomial.IsRoot.def]
    exact (Finset.mem_filter.mp hn).2
  have hinj : Set.InjOn (fun n : ℕ => (n : ℤ))
      (((Finset.Icc 1 X).filter fun n : ℕ => f.eval (n : ℤ) = 0) : Set ℕ) :=
    fun _ _ _ _ h => Int.ofNat.inj h
  exact le_trans (Finset.card_le_card_of_injOn _ hmaps hinj)
    (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' f))

/-- Modular Range-1 lattice error lemma. -/
lemma range1_mobius_lattice_error (f : Polynomial ℤ) {C_ρ : ℝ} (hCρ_pos : 0 < C_ρ)
    (hCρ : ∀ m : ℕ, 1 ≤ m → (rho f (m ^ 2) : ℝ) ≤ C_ρ * (m : ℝ) ^ (1 / 2 : ℝ))
    {X Y₁ : ℕ} (hX_pos : (0 : ℝ) < (X : ℝ)) (hY₁_le : (Y₁ : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ)) :
    |(∑ n ∈ Finset.Icc 1 X, mobiusTrunc f Y₁ n) -
      (∑ m ∈ Finset.Icc 1 Y₁, sqfreeDensityTerm f m) * (X : ℝ)| ≤
      C_ρ * (X : ℝ) ^ (3 / 8 : ℝ) := by
  rw [sum_mobiusTrunc_swap f X Y₁]
  have hpart_mul : (∑ m ∈ Finset.Icc 1 Y₁, sqfreeDensityTerm f m) * (X : ℝ) =
      ∑ m ∈ Finset.Icc 1 Y₁,
        (ArithmeticFunction.moebius m : ℝ) * ((rho f (m ^ 2) : ℝ) / ((m : ℝ) ^ 2) * (X : ℝ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
    unfold sqfreeDensityTerm
    simp only [hm0, ↓reduceIte]; ring
  rw [hpart_mul, ← Finset.sum_sub_distrib]
  calc
    |∑ m ∈ Finset.Icc 1 Y₁,
        ((ArithmeticFunction.moebius m : ℝ) *
            (((Finset.Icc 1 X).filter fun n : ℕ => ((m ^ 2 : ℕ) : ℤ) ∣ f.eval (n : ℤ)).card : ℝ) -
          (ArithmeticFunction.moebius m : ℝ) *
            ((rho f (m ^ 2) : ℝ) / ((m : ℝ) ^ 2) * (X : ℝ)))|
        ≤ ∑ m ∈ Finset.Icc 1 Y₁,
            |(ArithmeticFunction.moebius m : ℝ) *
              ((((Finset.Icc 1 X).filter fun n : ℕ => ((m ^ 2 : ℕ) : ℤ) ∣ f.eval (n : ℤ)).card : ℝ) -
                (rho f (m ^ 2) : ℝ) / ((m : ℝ) ^ 2) * (X : ℝ))| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m _ => ?_)
          rw [← mul_sub]
    _ ≤ ∑ m ∈ Finset.Icc 1 Y₁, (rho f (m ^ 2) : ℝ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          rw [abs_mul]
          exact le_trans (mul_le_mul (abs_moebius_le_one m)
            (card_filter_sq_dvd_approx f X hm1) (abs_nonneg _) (by norm_num)) (by linarith)
    _ ≤ ∑ _m ∈ Finset.Icc 1 Y₁, (C_ρ * (Y₁ : ℝ) ^ (1 / 2 : ℝ)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hmY : (m : ℝ) ≤ (Y₁ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2
          exact le_trans (hCρ m hm1)
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hmY (by norm_num)) hCρ_pos.le)
    _ = C_ρ * ((Y₁ : ℝ) * (Y₁ : ℝ) ^ (1 / 2 : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
    _ ≤ C_ρ * (X : ℝ) ^ (3 / 8 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ hCρ_pos.le
          have h1 : (Y₁ : ℝ) ^ (1 / 2 : ℝ) ≤ (X : ℝ) ^ (1 / 8 : ℝ) := by
            calc (Y₁ : ℝ) ^ (1 / 2 : ℝ) ≤ ((X : ℝ) ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) :=
                  Real.rpow_le_rpow (Nat.cast_nonneg _) hY₁_le (by norm_num)
              _ = (X : ℝ) ^ (1 / 8 : ℝ) := by rw [← Real.rpow_mul hX_pos.le]; norm_num
          have h2 := mul_le_mul hY₁_le h1 (by positivity) (by positivity)
          have h3 : (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ) = (X : ℝ) ^ (3 / 8 : ℝ) := by
            rw [← Real.rpow_add hX_pos]; norm_num
          rwa [h3] at h2

/-- Modular Subcase-C bound: integers `1 ≤ n ≤ X` with `m² ∣ f(n)` for some `Y₁ < m ≤ Y₁²`. -/
lemma smooth_mid_divisors_card_bound (f : Polynomial ℤ) {C_ρ : ℝ} (hCρ_pos : 0 < C_ρ)
    (hCρ : ∀ m : ℕ, 1 ≤ m → (rho f (m ^ 2) : ℝ) ≤ C_ρ * (m : ℝ) ^ (1 / 2 : ℝ))
    {X Y₁ : ℕ} (hX1 : 1 ≤ X) (hY₁ : 1 ≤ Y₁)
    (hY₁_le : (Y₁ : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ))
    (hX_div_sqrtY₁ : (X : ℝ) / Real.sqrt (Y₁ : ℝ) ≤ 2 * (X : ℝ) ^ (7 / 8 : ℝ)) :
    (((Finset.Icc 1 X).filter fun n : ℕ =>
        f.eval (n : ℤ) ≠ 0 ∧
        ∃ m ∈ Finset.Ioc Y₁ (Y₁ ^ 2), ((m ^ 2 : ℕ) : ℤ) ∣ f.eval (n : ℤ)).card : ℝ) ≤
      5 * C_ρ * (X : ℝ) ^ (7 / 8 : ℝ) := by
  classical
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hY₁_pos : (0 : ℝ) < (Y₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  set S_C := (Finset.Icc 1 X).filter fun n : ℕ =>
    f.eval (n : ℤ) ≠ 0 ∧ ∃ m ∈ Finset.Ioc Y₁ (Y₁ ^ 2), ((m ^ 2 : ℕ) : ℤ) ∣ f.eval (n : ℤ)
  have hsub : S_C ⊆ (Finset.Ioc Y₁ (Y₁ ^ 2)).biUnion
      (fun m => (Finset.Icc 1 X).filter fun n : ℕ => ((m ^ 2 : ℕ) : ℤ) ∣ f.eval (n : ℤ)) := by
    intro n hn
    rcases (Finset.mem_filter.mp hn) with ⟨hnI, _, m, hm, hdvd⟩
    exact Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_filter.mpr ⟨hnI, hdvd⟩⟩
  have hcard_nat : S_C.card ≤ ∑ m ∈ Finset.Ioc Y₁ (Y₁ ^ 2),
      ((Finset.Icc 1 X).filter fun n : ℕ => ((m ^ 2 : ℕ) : ℤ) ∣ f.eval (n : ℤ)).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hcard_R : (S_C.card : ℝ) ≤ ∑ m ∈ Finset.Ioc Y₁ (Y₁ ^ 2),
      (C_ρ * (X : ℝ) * ((1 : ℝ) / (m : ℝ) ^ (3 / 2 : ℝ)) + C_ρ * (Y₁ : ℝ)) := by
    have hcast : (S_C.card : ℝ) ≤ ∑ m ∈ Finset.Ioc Y₁ (Y₁ ^ 2),
        (((Finset.Icc 1 X).filter fun n : ℕ => ((m ^ 2 : ℕ) : ℤ) ∣ f.eval (n : ℤ)).card : ℝ) := by
      exact_mod_cast hcard_nat
    refine le_trans hcast (Finset.sum_le_sum fun m hm => ?_)
    have hm_gt : Y₁ < m := (Finset.mem_Ioc.mp hm).1
    have hm_le : m ≤ Y₁ ^ 2 := (Finset.mem_Ioc.mp hm).2
    have hm1 : 1 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 := card_filter_dvd_le f X (show 1 ≤ m ^ 2 by nlinarith)
    have h2 := hCρ m hm1
    have h3 : (rho f (m ^ 2) : ℝ) * ((X : ℝ) / ((m ^ 2 : ℕ) : ℝ) + 1) ≤
        (C_ρ * (m : ℝ) ^ (1 / 2 : ℝ)) * ((X : ℝ) / (m : ℝ) ^ 2 + 1) := by
      push_cast at h1 ⊢
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    have hm12 : (m : ℝ) ^ (1 / 2 : ℝ) ≤ (Y₁ : ℝ) := by
      have hmR : (m : ℝ) ≤ (Y₁ : ℝ) ^ (2 : ℕ) := by exact_mod_cast hm_le
      calc (m : ℝ) ^ (1 / 2 : ℝ) ≤ ((Y₁ : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hm_pos.le hmR (by norm_num)
        _ = (Y₁ : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hY₁_pos.le]; norm_num
    have hsplit_pow : (m : ℝ) ^ (1 / 2 : ℝ) * ((X : ℝ) / (m : ℝ) ^ 2) =
        (X : ℝ) * ((1 : ℝ) / (m : ℝ) ^ (3 / 2 : ℝ)) := by
      have hsp : (m : ℝ) ^ (2 : ℕ) = (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_add hm_pos, ← Real.rpow_natCast]; norm_num
      rw [hsp]
      have hne1 : (m : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
      have hne2 : (m : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
      field_simp
    have hexp : (C_ρ * (m : ℝ) ^ (1 / 2 : ℝ)) * ((X : ℝ) / (m : ℝ) ^ 2 + 1) =
        C_ρ * (X : ℝ) * ((1 : ℝ) / (m : ℝ) ^ (3 / 2 : ℝ)) + C_ρ * (m : ℝ) ^ (1 / 2 : ℝ) := by
      calc (C_ρ * (m : ℝ) ^ (1 / 2 : ℝ)) * ((X : ℝ) / (m : ℝ) ^ 2 + 1)
          = C_ρ * ((m : ℝ) ^ (1 / 2 : ℝ) * ((X : ℝ) / (m : ℝ) ^ 2)) + C_ρ * (m : ℝ) ^ (1 / 2 : ℝ) := by ring
        _ = C_ρ * ((X : ℝ) * ((1 : ℝ) / (m : ℝ) ^ (3 / 2 : ℝ))) + C_ρ * (m : ℝ) ^ (1 / 2 : ℝ) := by rw [hsplit_pow]
        _ = C_ρ * (X : ℝ) * ((1 : ℝ) / (m : ℝ) ^ (3 / 2 : ℝ)) + C_ρ * (m : ℝ) ^ (1 / 2 : ℝ) := by ring
    have h4 : C_ρ * (m : ℝ) ^ (1 / 2 : ℝ) ≤ C_ρ * (Y₁ : ℝ) :=
      mul_le_mul_of_nonneg_left hm12 hCρ_pos.le
    linarith only [h1, h3, hexp, h4]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul] at hcard_R
  have hsum1 := sum_Ioc_inv_rpow_three_halves_le (Y₁ := Y₁) (N := Y₁ ^ 2) hY₁
  have hterm1 : C_ρ * (X : ℝ) * ∑ m ∈ Finset.Ioc Y₁ (Y₁ ^ 2), (1 : ℝ) / (m : ℝ) ^ (3 / 2 : ℝ) ≤
      4 * C_ρ * (X : ℝ) ^ (7 / 8 : ℝ) := by
    calc C_ρ * (X : ℝ) * ∑ m ∈ Finset.Ioc Y₁ (Y₁ ^ 2), (1 : ℝ) / (m : ℝ) ^ (3 / 2 : ℝ)
        ≤ C_ρ * (X : ℝ) * (2 / Real.sqrt (Y₁ : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum1 (by positivity)
      _ = 2 * C_ρ * ((X : ℝ) / Real.sqrt (Y₁ : ℝ)) := by ring
      _ ≤ 2 * C_ρ * (2 * (X : ℝ) ^ (7 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_left hX_div_sqrtY₁ (by positivity)
      _ = 4 * C_ρ * (X : ℝ) ^ (7 / 8 : ℝ) := by ring
  have hterm2 : ((Y₁ ^ 2 - Y₁ : ℕ) : ℝ) * (C_ρ * (Y₁ : ℝ)) ≤ C_ρ * (X : ℝ) ^ (7 / 8 : ℝ) := by
    have hcard_le : ((Y₁ ^ 2 - Y₁ : ℕ) : ℝ) ≤ (Y₁ : ℝ) ^ 2 := by
      exact_mod_cast Nat.sub_le (Y₁ ^ 2) Y₁
    have hY3 : (Y₁ : ℝ) ^ 2 * (Y₁ : ℝ) ≤ (X : ℝ) ^ (7 / 8 : ℝ) := by
      have h1 : (Y₁ : ℝ) ^ 3 ≤ ((X : ℝ) ^ (1 / 4 : ℝ)) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hY₁_le 3
      have h2 : ((X : ℝ) ^ (1 / 4 : ℝ)) ^ (3 : ℕ) = (X : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
      have h3 : (X : ℝ) ^ (3 / 4 : ℝ) ≤ (X : ℝ) ^ (7 / 8 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
      nlinarith only [h1, h2, h3]
    calc ((Y₁ ^ 2 - Y₁ : ℕ) : ℝ) * (C_ρ * (Y₁ : ℝ))
        ≤ (Y₁ : ℝ) ^ 2 * (C_ρ * (Y₁ : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = C_ρ * ((Y₁ : ℝ) ^ 2 * (Y₁ : ℝ)) := by ring
      _ ≤ C_ρ * (X : ℝ) ^ (7 / 8 : ℝ) := mul_le_mul_of_nonneg_left hY3 hCρ_pos.le
  linarith only [hcard_R, hterm1, hterm2]

/-- Modular Subcase-B bound: integers `1 ≤ n ≤ X` with `q² ∣ f(n)` for a prime `Y₁ < q ≤ Y₂`. -/
lemma medium_primes_card_bound {f A B : Polynomial ℤ} {R : ℕ}
    (hf_ne : f ≠ 0) (hRpos : 1 ≤ R) (hbez : A * f + B * derivative f = C (R : ℤ))
    {X Y₁ Y₂ : ℕ} (hX1 : 1 ≤ X) (hY₁ : 1 ≤ Y₁)
    (hY₁_gt_bad : R * f.leadingCoeff.natAbs < Y₁)
    (hY₁_ge_half : (X : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ (Y₁ : ℝ))
    (hY₂_le : (Y₂ : ℝ) ≤ (X : ℝ) ^ (7 / 8 : ℝ)) :
    (((Finset.Icc 1 X).filter fun n : ℕ =>
        f.eval (n : ℤ) ≠ 0 ∧
        ∃ q ∈ (Finset.Ioc Y₁ Y₂).filter Nat.Prime, ((q ^ 2 : ℕ) : ℤ) ∣ f.eval (n : ℤ)).card : ℝ) ≤
      5 * (f.natDegree : ℝ) * (X : ℝ) ^ (7 / 8 : ℝ) := by
  classical
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hY₁_pos : (0 : ℝ) < (Y₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  set S_B := (Finset.Icc 1 X).filter fun n : ℕ =>
    f.eval (n : ℤ) ≠ 0 ∧
      ∃ q ∈ (Finset.Ioc Y₁ Y₂).filter Nat.Prime, ((q ^ 2 : ℕ) : ℤ) ∣ f.eval (n : ℤ)
  have hsub : S_B ⊆ ((Finset.Ioc Y₁ Y₂).filter Nat.Prime).biUnion
      (fun q => (Finset.Icc 1 X).filter fun n : ℕ => ((q ^ 2 : ℕ) : ℤ) ∣ f.eval (n : ℤ)) := by
    intro n hn
    rcases (Finset.mem_filter.mp hn) with ⟨hnI, _, q, hq, hdvd⟩
    exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr ⟨hnI, hdvd⟩⟩
  have hcard_nat : S_B.card ≤ ∑ q ∈ (Finset.Ioc Y₁ Y₂).filter Nat.Prime,
      ((Finset.Icc 1 X).filter fun n : ℕ => ((q ^ 2 : ℕ) : ℤ) ∣ f.eval (n : ℤ)).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hcard_R : (S_B.card : ℝ) ≤ ∑ q ∈ (Finset.Ioc Y₁ Y₂).filter Nat.Prime,
      (f.natDegree : ℝ) * ((X : ℝ) / ((q : ℝ) ^ 2) + 1) := by
    have hcast : (S_B.card : ℝ) ≤ ∑ q ∈ (Finset.Ioc Y₁ Y₂).filter Nat.Prime,
        (((Finset.Icc 1 X).filter fun n : ℕ => ((q ^ 2 : ℕ) : ℤ) ∣ f.eval (n : ℤ)).card : ℝ) := by
      exact_mod_cast hcard_nat
    refine le_trans hcast (Finset.sum_le_sum fun q hq => ?_)
    have hq_prime : q.Prime := (Finset.mem_filter.mp hq).2
    have hq_gt : Y₁ < q := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
    have hnot_bad : ¬ q ∣ R * f.leadingCoeff.natAbs := fun hdvd => by
      have hpos_prod : 0 < R * f.leadingCoeff.natAbs :=
        Nat.mul_pos hRpos (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hf_ne))
      have hle := Nat.le_of_dvd hpos_prod hdvd
      omega
    have hrho_le_d : (rho f (q ^ 2) : ℝ) ≤ (f.natDegree : ℝ) := by
      exact_mod_cast rho_prime_pow_le_good hbez hq_prime
        (fun h => hnot_bad (dvd_mul_of_dvd_left h _))
        (fun h => hnot_bad (dvd_mul_of_dvd_right h _)) (by norm_num)
    have h1 := card_filter_dvd_le f X (show 1 ≤ q ^ 2 by nlinarith [hq_prime.pos])
    push_cast at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right hrho_le_d (by positivity))
  have hmed := range2_medium_primes_bound X Y₁ Y₂ f.natDegree hY₁
  have h2X_Y1 : 2 * (X : ℝ) / (Y₁ : ℝ) ≤ 4 * (X : ℝ) ^ (7 / 8 : ℝ) := by
    rw [div_le_iff₀ hY₁_pos]
    have hsplit : (X : ℝ) = (X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hX_pos]; norm_num
    have h34_78 : (X : ℝ) ^ (3 / 4 : ℝ) ≤ (X : ℝ) ^ (7 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
    have h1 : 2 * (X : ℝ) ≤ 4 * (X : ℝ) ^ (3 / 4 : ℝ) * (Y₁ : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hY₁_ge_half (by positivity : (0 : ℝ) ≤ 4 * (X : ℝ) ^ (3 / 4 : ℝ))
      have hlhs : 4 * (X : ℝ) ^ (3 / 4 : ℝ) * ((X : ℝ) ^ (1 / 4 : ℝ) / 2) = 2 * (X : ℝ) := by
        calc 4 * (X : ℝ) ^ (3 / 4 : ℝ) * ((X : ℝ) ^ (1 / 4 : ℝ) / 2)
            = 2 * ((X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)) := by ring
          _ = 2 * (X : ℝ) := by rw [← hsplit]
      linarith only [hmul, hlhs]
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h34_78 (by norm_num : (0 : ℝ) ≤ 4)) hY₁_pos.le
    linarith only [h1, h2]
  have hsum_med : (f.natDegree : ℝ) * (2 * (X : ℝ) / (Y₁ : ℝ) + (Y₂ : ℝ)) ≤
      5 * (f.natDegree : ℝ) * (X : ℝ) ^ (7 / 8 : ℝ) := by
    have h1 : 2 * (X : ℝ) / (Y₁ : ℝ) + (Y₂ : ℝ) ≤ 5 * (X : ℝ) ^ (7 / 8 : ℝ) := by
      linarith only [h2X_Y1, hY₂_le]
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg f.natDegree)
    linarith only [h2]
  linarith only [hcard_R, hmed, hsum_med]

/-! ## Step 5: Headline Zero-Caveat Power-Saving Squarefree Asymptotic -/

/-- **Headline Theorem (Path 1 — Zero-Caveat Power-Saving Squarefree Values Asymptotic)**:
Conditional **ONLY** on `ATGTheoremB_Affine`, for **every** `ℚ`-squarefree polynomial
`f ∈ ℤ[X]` of degree `d ≥ 2` (irreducible or reducible), letting
`γ = range3Exponent hB d = 1 / (4 d (2 + C(2d, 1/8))) > 0`, there exist `X₀ : ℕ` and
`K > 0` such that for all `X ≥ X₀`:
$$\left|\#\{1 \le n \le X : \operatorname{Squarefree}(|f(n)|)\} - c_f \cdot X\right| \le K \cdot X^{1 - \gamma / 2}.$$ -/
theorem sqfree_values_power_saving_asymptotic (hB : ATGTheoremB_Affine)
    {f : Polynomial ℤ}
    (hsqf : Squarefree (f.map (Int.castRingHom ℚ)))
    (hd : 2 ≤ f.natDegree) :
    ∃ (X₀ : ℕ) (K : ℝ), 0 < K ∧ ∀ X : ℕ, X₀ ≤ X →
      |(sqfreeCount f X : ℝ) - sqfreeDensity f * (X : ℝ)| ≤
        K * (X : ℝ) ^ (1 - range3Exponent hB f.natDegree / 2) := by
  classical
  set d := f.natDegree
  set γ := range3Exponent hB d
  have hγ_pos : 0 < γ := range3Exponent_pos hB hd
  have hγ_lt18 : γ < 1 / 8 := by
    unfold γ range3Exponent
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hCpos : 0 < hB.C (2 * d) (1 / 8) := hB.C_pos (2 * d) (1 / 8) (by norm_num)
    have hden : (8 : ℝ) < 4 * (d : ℝ) * (2 + hB.C (2 * d) (1 / 8)) := by nlinarith
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hf_ne : f ≠ 0 := fun h0 => hsqf.ne_zero (by simp [h0])
  obtain ⟨R, A_bez, B_bez, hRpos, hbez⟩ := exists_bezout_deriv hsqf
  obtain ⟨_, C_tail, hCtail_pos, htail⟩ := sqfreeDensity_summable_and_tail hsqf
  obtain ⟨C_ρ, hCρ_pos, hCρ⟩ := rho_sq_le_rpow hsqf (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨X₃, C₃, hC₃_pos, hRange3⟩ := largeSqDivSetNonzero_power_saving hB hsqf hd
  set δ : ℝ := γ / (2 * (d : ℝ))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨C_τ, hCτ_pos, hCτ⟩ := divisor_count_le_rpow hδ_pos
  set B_f : ℝ := ((d + 1) * (1 + polyMaxCoeff f) : ℝ)
  have hBf_ge1 : 1 ≤ B_f := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have hp1 : (1 : ℝ) ≤ 1 + (polyMaxCoeff f : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) (polyMaxCoeff f)]
    unfold B_f; nlinarith only [hd1, hp1]
  have hBf_pos : 0 < B_f := by linarith only [hBf_ge1]
  set M_good : ℕ := max 2 (R * f.leadingCoeff.natAbs + 1)
  set X₀ : ℕ := max (max 16 X₃) (M_good ^ 4)
  set C_div : ℝ := C_τ * B_f ^ δ
  have hCdiv_pos : 0 < C_div := mul_pos hCτ_pos (Real.rpow_pos_of_pos hBf_pos _)
  set K_tot : ℝ :=
    2 * C_tail + C_ρ + (d : ℝ) + C_div * (5 * C_ρ + 5 * (d : ℝ) + C₃) + 1
  refine ⟨X₀, K_tot, by positivity, fun X hX => ?_⟩
  have hX16 : 16 ≤ X := le_trans (le_trans (le_max_left 16 X₃) (le_max_left _ _)) hX
  have hXX₃ : X₃ ≤ X := le_trans (le_trans (le_max_right 16 X₃) (le_max_left _ _)) hX
  have hXM4 : M_good ^ 4 ≤ X := le_trans (le_max_right _ _) hX
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith only [hX_ge1]
  set Y₁ : ℕ := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
  set Y₂ : ℕ := ⌊(X : ℝ) ^ (7 / 8 : ℝ)⌋₊
  have hY₁_ge_M : M_good ≤ Y₁ := by
    refine Nat.le_floor ?_
    have hM4 : ((M_good : ℝ) ^ (4 : ℕ)) ≤ (X : ℝ) := by exact_mod_cast hXM4
    calc (M_good : ℝ) = ((M_good : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      _ ≤ (X : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hM4 (by norm_num)
  have hY₁_ge2 : 2 ≤ Y₁ := le_trans (le_max_left _ _) hY₁_ge_M
  have hY₁_gt_bad : R * f.leadingCoeff.natAbs < Y₁ :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hY₁_ge_M)
  have hY₁_le : (Y₁ : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hY₂_le : (Y₂ : ℝ) ≤ (X : ℝ) ^ (7 / 8 : ℝ) := Nat.floor_le (by positivity)
  have hY₁_ge_half : (X : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ (Y₁ : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 4 : ℝ))
    have h2 : (2 : ℝ) ≤ (Y₁ : ℝ) := by exact_mod_cast hY₁_ge2
    linarith only [hlt, h2]
  have hY₁_pos : (0 : ℝ) < (Y₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtY₁_ge : (X : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ Real.sqrt (Y₁ : ℝ) := by
    have h1 : (X : ℝ) ^ (1 / 4 : ℝ) / 4 ≤ (Y₁ : ℝ) := by
      have : (0 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by positivity
      linarith only [hY₁_ge_half, this]
    have hsq := Real.sqrt_le_sqrt h1
    have hsqrt_lhs : Real.sqrt ((X : ℝ) ^ (1 / 4 : ℝ) / 4) = (X : ℝ) ^ (1 / 8 : ℝ) / 2 := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul hX_pos.le]
      have h4 : Real.sqrt 4 = 2 := by norm_num
      rw [h4]; norm_num
    rwa [hsqrt_lhs] at hsq
  have hX_div_sqrtY₁ : (X : ℝ) / Real.sqrt (Y₁ : ℝ) ≤ 2 * (X : ℝ) ^ (7 / 8 : ℝ) := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hY₁_pos)]
    have hsplit : (X : ℝ) = (X : ℝ) ^ (7 / 8 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_add hX_pos]; norm_num
    have hmul := mul_le_mul_of_nonneg_left hsqrtY₁_ge (by positivity : (0 : ℝ) ≤ 2 * (X : ℝ) ^ (7 / 8 : ℝ))
    have hlhs : 2 * (X : ℝ) ^ (7 / 8 : ℝ) * ((X : ℝ) ^ (1 / 8 : ℝ) / 2) = (X : ℝ) := by
      calc 2 * (X : ℝ) ^ (7 / 8 : ℝ) * ((X : ℝ) ^ (1 / 8 : ℝ) / 2)
          = (X : ℝ) ^ (7 / 8 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ) := by ring
        _ = (X : ℝ) := hsplit.symm
    linarith only [hmul, hlhs]
  -- 1. Singular series tail bound
  set partialSum := ∑ m ∈ Finset.Icc 1 Y₁, sqfreeDensityTerm f m
  have hE1 : |sqfreeDensity f * (X : ℝ) - partialSum * (X : ℝ)| ≤ 2 * C_tail * (X : ℝ) ^ (7 / 8 : ℝ) := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hX_pos.le]
    have h1 := htail Y₁ (by omega)
    calc
      |sqfreeDensity f - partialSum| * (X : ℝ)
          ≤ (C_tail / Real.sqrt (Y₁ : ℝ)) * (X : ℝ) := mul_le_mul_of_nonneg_right h1 hX_pos.le
      _ = C_tail * ((X : ℝ) / Real.sqrt (Y₁ : ℝ)) := by ring
      _ ≤ C_tail * (2 * (X : ℝ) ^ (7 / 8 : ℝ)) := mul_le_mul_of_nonneg_left hX_div_sqrtY₁ hCtail_pos.le
      _ = 2 * C_tail * (X : ℝ) ^ (7 / 8 : ℝ) := by ring
  -- 2. Range-1 lattice error bound
  set M_sum := ∑ n ∈ Finset.Icc 1 X, mobiusTrunc f Y₁ n
  have hE2 : |M_sum - partialSum * (X : ℝ)| ≤ C_ρ * (X : ℝ) ^ (3 / 8 : ℝ) :=
    range1_mobius_lattice_error f hCρ_pos hCρ hX_pos hY₁_le
  -- 3. Pointwise comparison between sqfreeCount f X and M_sum
  have hsqf_sum : (sqfreeCount f X : ℝ) =
      ∑ n ∈ Finset.Icc 1 X, if Squarefree (f.eval (n : ℤ)).natAbs then (1 : ℝ) else 0 := by
    unfold sqfreeCount
    rw [Finset.sum_boole]
    congr 1
    congr 1
    ext n
    simp
  set S_zero := (Finset.Icc 1 X).filter fun n : ℕ => f.eval (n : ℤ) = 0
  set S_C := (Finset.Icc 1 X).filter fun n : ℕ =>
    f.eval (n : ℤ) ≠ 0 ∧ ∃ m ∈ Finset.Ioc Y₁ (Y₁ ^ 2), ((m ^ 2 : ℕ) : ℤ) ∣ f.eval (n : ℤ)
  set S_B := (Finset.Icc 1 X).filter fun n : ℕ =>
    f.eval (n : ℤ) ≠ 0 ∧ ∃ q ∈ (Finset.Ioc Y₁ Y₂).filter Nat.Prime, ((q ^ 2 : ℕ) : ℤ) ∣ f.eval (n : ℤ)
  set S_A := largeSqDivSetNonzero f X (1 / 8)
  have hpointwise : ∀ n ∈ Finset.Icc 1 X,
      |(if Squarefree (f.eval (n : ℤ)).natAbs then (1 : ℝ) else 0) - mobiusTrunc f Y₁ n| ≤
        (if n ∈ S_zero then (Y₁ : ℝ) else 0) +
        (if n ∈ S_C ∪ S_B ∪ S_A then C_div * (X : ℝ) ^ (γ / 2) else 0) := by
    intro n hn
    by_cases hfn0 : f.eval (n : ℤ) = 0
    · have hnZ : n ∈ S_zero := Finset.mem_filter.mpr ⟨hn, hfn0⟩
      simp only [hnZ, ↓reduceIte, hfn0, Int.natAbs_zero, not_squarefree_zero, zero_sub, abs_neg]
      have hM_le : |mobiusTrunc f Y₁ n| ≤ (Y₁ : ℝ) := by
        unfold mobiusTrunc
        calc
          |∑ m ∈ (Finset.Icc 1 Y₁).filter (fun m : ℕ => ((m ^ 2 : ℕ) : ℤ) ∣ f.eval (n : ℤ)),
              (ArithmeticFunction.moebius m : ℝ)|
              ≤ ∑ m ∈ (Finset.Icc 1 Y₁).filter (fun m : ℕ => ((m ^ 2 : ℕ) : ℤ) ∣ f.eval (n : ℤ)),
                  |(ArithmeticFunction.moebius m : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _m ∈ (Finset.Icc 1 Y₁).filter (fun m : ℕ => ((m ^ 2 : ℕ) : ℤ) ∣ f.eval (n : ℤ)), (1 : ℝ) :=
                Finset.sum_le_sum fun m _ => abs_moebius_le_one m
          _ ≤ ∑ _m ∈ Finset.Icc 1 Y₁, (1 : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by norm_num)
          _ = (Y₁ : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      have hnonneg2 : (0 : ℝ) ≤ if n ∈ S_C ∪ S_B ∪ S_A then C_div * (X : ℝ) ^ (γ / 2) else 0 := by
        split_ifs <;> positivity
      linarith only [hM_le, hnonneg2]
    · set k := (f.eval (n : ℤ)).natAbs
      have hk1 : 1 ≤ k := Int.natAbs_pos.mpr hfn0
      set s := maxSqRoot k
      have hs1 : 1 ≤ s := maxSqRoot_pos k
      have hfilt_eq : (Finset.Icc 1 Y₁).filter (fun m : ℕ => ((m ^ 2 : ℕ) : ℤ) ∣ f.eval (n : ℤ)) =
          s.divisors.filter (fun m => m ≤ Y₁) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨hm1, hmY⟩, hdvdZ⟩
          have hdvdN : m ^ 2 ∣ k := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvdZ)
          exact ⟨⟨(sq_dvd_iff_dvd_maxSqRoot hk1 hm1).mp hdvdN, by omega⟩, hmY⟩
        · rintro ⟨⟨hmdvd, _⟩, hmY⟩
          have hm1 : 1 ≤ m := Nat.pos_of_dvd_of_pos hmdvd hs1
          have hdvdN : m ^ 2 ∣ k := (sq_dvd_iff_dvd_maxSqRoot hk1 hm1).mpr hmdvd
          exact ⟨⟨hm1, hmY⟩, Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hdvdN)⟩
      by_cases hsY : s ≤ Y₁
      · have hfilt_full : s.divisors.filter (fun m => m ≤ Y₁) = s.divisors := by
          ext m; simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro hm; exact le_trans (Nat.le_of_dvd hs1 (Nat.mem_divisors.mp hm).1) hsY
        have hM_eq : mobiusTrunc f Y₁ n = if s = 1 then 1 else 0 := by
          unfold mobiusTrunc
          rw [hfilt_eq, hfilt_full]
          exact sum_moebius_divisors_real s
        have hsqf_eq : (if Squarefree k then (1 : ℝ) else 0) = if s = 1 then 1 else 0 := by
          simp [squarefree_iff_maxSqRoot_eq_one hk1, s]
        rw [hsqf_eq, hM_eq, sub_self, abs_zero]
        have h1 : (0 : ℝ) ≤ if n ∈ S_zero then (Y₁ : ℝ) else 0 := by split_ifs <;> positivity
        have h2 : (0 : ℝ) ≤ if n ∈ S_C ∪ S_B ∪ S_A then C_div * (X : ℝ) ^ (γ / 2) else 0 := by
          split_ifs <;> positivity
        linarith only [h1, h2]
      · have hs_gt : Y₁ < s := by omega
        have hnot_sqf : ¬ Squarefree k := by
          rw [squarefree_iff_maxSqRoot_eq_one hk1]; omega
        have hn_mem : n ∈ S_C ∪ S_B ∪ S_A := by
          by_cases hbig : ∃ q : ℕ, q.Prime ∧ q ∣ s ∧ Y₁ < q
          · obtain ⟨q, hq_prime, hqs, hqY1⟩ := hbig
            have hq2_k : q ^ 2 ∣ k := (sq_dvd_iff_dvd_maxSqRoot hk1 hq_prime.pos).mpr hqs
            by_cases hqY2 : q ≤ Y₂
            · apply Finset.mem_union_left
              apply Finset.mem_union_right
              exact Finset.mem_filter.mpr ⟨hn, hfn0, q,
                Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hqY1, hqY2⟩, hq_prime⟩,
                Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hq2_k)⟩
            · apply Finset.mem_union_right
              unfold S_A largeSqDivSetNonzero
              refine Finset.mem_filter.mpr ⟨hn, hfn0, q, hq_prime, ?_, hq2_k⟩
              have hlt : (X : ℝ) ^ (7 / 8 : ℝ) < (Y₂ : ℝ) + 1 := Nat.lt_floor_add_one _
              have hq_ge : (Y₂ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (by omega : Y₂ + 1 ≤ q)
              have h78 : (1 : ℝ) - 1 / 8 = 7 / 8 := by norm_num
              rw [h78]; linarith only [hlt, hq_ge]
          · push Not at hbig
            obtain ⟨m, hms, hm_gt, hm_le⟩ := exists_mid_divisor_of_smooth (by omega : 1 ≤ Y₁) s hs_gt hbig
            have hm2_k : m ^ 2 ∣ k := (sq_dvd_iff_dvd_maxSqRoot hk1 (by omega)).mpr hms
            apply Finset.mem_union_left
            apply Finset.mem_union_left
            exact Finset.mem_filter.mpr ⟨hn, hfn0, m, Finset.mem_Ioc.mpr ⟨hm_gt, hm_le⟩,
              Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hm2_k)⟩
        simp only [hnot_sqf, ↓reduceIte, zero_sub, abs_neg, hn_mem]
        have hM_le_tau : |mobiusTrunc f Y₁ n| ≤ (s.divisors.card : ℝ) := by
          unfold mobiusTrunc
          rw [hfilt_eq]
          calc
            |∑ m ∈ s.divisors.filter (fun m => m ≤ Y₁), (ArithmeticFunction.moebius m : ℝ)|
                ≤ ∑ m ∈ s.divisors.filter (fun m => m ≤ Y₁), |(ArithmeticFunction.moebius m : ℝ)| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _m ∈ s.divisors.filter (fun m => m ≤ Y₁), (1 : ℝ) :=
                  Finset.sum_le_sum fun m _ => abs_moebius_le_one m
            _ ≤ ∑ _m ∈ s.divisors, (1 : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by norm_num)
            _ = (s.divisors.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        have hs_le_k : (s : ℝ) ≤ (k : ℝ) := by
          have hs2 : s ≤ s ^ 2 := Nat.le_self_pow (by norm_num) s
          exact_mod_cast le_trans hs2 (Nat.le_of_dvd hk1 (maxSqRoot_sq_dvd hk1))
        have hk_le : (k : ℝ) ≤ B_f * (X : ℝ) ^ d := by
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hnX : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
          exact le_trans (eval_natAbs_le f hn1)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) hnX d) hBf_pos.le)
        have htau_le : (s.divisors.card : ℝ) ≤ C_div * (X : ℝ) ^ (γ / 2) := by
          have h1 := hCτ s hs1
          have h2 : (s : ℝ) ^ δ ≤ (B_f * (X : ℝ) ^ d) ^ δ :=
            Real.rpow_le_rpow (Nat.cast_nonneg s) (le_trans hs_le_k hk_le) hδ_pos.le
          have h3 : (B_f * (X : ℝ) ^ d) ^ δ = B_f ^ δ * (X : ℝ) ^ (γ / 2) := by
            rw [Real.mul_rpow hBf_pos.le (pow_nonneg hX_pos.le d), ← Real.rpow_natCast,
              ← Real.rpow_mul hX_pos.le]
            congr 2
            unfold δ
            have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp
          rw [h3] at h2
          have h4 := le_trans h1 (mul_le_mul_of_nonneg_left h2 hCτ_pos.le)
          simpa [C_div, mul_assoc] using h4
        have hnonneg1 : (0 : ℝ) ≤ if n ∈ S_zero then (Y₁ : ℝ) else 0 := by split_ifs <;> positivity
        linarith only [hM_le_tau, htau_le, hnonneg1]
  -- 4. Combine modular cardinality bounds on S_zero, S_C, S_B, S_A
  have hSzero_card : (S_zero.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast card_roots_Icc_le hf_ne X
  have hSC_card : (S_C.card : ℝ) ≤ 5 * C_ρ * (X : ℝ) ^ (7 / 8 : ℝ) :=
    smooth_mid_divisors_card_bound f hCρ_pos hCρ (by omega) (by omega) hY₁_le hX_div_sqrtY₁
  have hSB_card : (S_B.card : ℝ) ≤ 5 * (d : ℝ) * (X : ℝ) ^ (7 / 8 : ℝ) :=
    medium_primes_card_bound hf_ne hRpos hbez (by omega) (by omega) hY₁_gt_bad hY₁_ge_half hY₂_le
  have hSA_card : (S_A.card : ℝ) ≤ C₃ * (X : ℝ) ^ (1 - γ) := hRange3 X hXX₃
  -- 5. Combine pointwise error over Icc 1 X
  have hE3 : |(sqfreeCount f X : ℝ) - M_sum| ≤
      (d : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) +
        C_div * (5 * C_ρ + 5 * (d : ℝ) + C₃) * (X : ℝ) ^ (1 - γ / 2) := by
    rw [hsqf_sum]
    unfold M_sum
    rw [← Finset.sum_sub_distrib]
    have hsum_le :
        |∑ n ∈ Finset.Icc 1 X, ((if Squarefree (f.eval (n : ℤ)).natAbs then (1 : ℝ) else 0) - mobiusTrunc f Y₁ n)| ≤
        ∑ n ∈ Finset.Icc 1 X, (if n ∈ S_zero then (Y₁ : ℝ) else 0) +
        ∑ n ∈ Finset.Icc 1 X, (if n ∈ S_C ∪ S_B ∪ S_A then C_div * (X : ℝ) ^ (γ / 2) else 0) := by
      rw [← Finset.sum_add_distrib]
      exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hpointwise)
    have hpart_zero : ∑ n ∈ Finset.Icc 1 X, (if n ∈ S_zero then (Y₁ : ℝ) else 0) ≤
        (d : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hsub : (Finset.Icc 1 X).filter (· ∈ S_zero) ⊆ S_zero := fun n hn => (Finset.mem_filter.mp hn).2
      have hcard_le : (((Finset.Icc 1 X).filter (· ∈ S_zero)).card : ℝ) ≤ (d : ℝ) :=
        le_trans (by exact_mod_cast Finset.card_le_card hsub) hSzero_card
      exact mul_le_mul hcard_le hY₁_le (Nat.cast_nonneg Y₁) (Nat.cast_nonneg d)
    have hpart_big : ∑ n ∈ Finset.Icc 1 X, (if n ∈ S_C ∪ S_B ∪ S_A then C_div * (X : ℝ) ^ (γ / 2) else 0) ≤
        C_div * (5 * C_ρ + 5 * (d : ℝ) + C₃) * (X : ℝ) ^ (1 - γ / 2) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hsub : (Finset.Icc 1 X).filter (· ∈ S_C ∪ S_B ∪ S_A) ⊆ S_C ∪ S_B ∪ S_A :=
        fun n hn => (Finset.mem_filter.mp hn).2
      have hunion_card : ((S_C ∪ S_B ∪ S_A).card : ℝ) ≤ (S_C.card : ℝ) + (S_B.card : ℝ) + (S_A.card : ℝ) := by
        have hnat : (S_C ∪ S_B ∪ S_A).card ≤ S_C.card + S_B.card + S_A.card :=
          le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        have hcast : ((S_C ∪ S_B ∪ S_A).card : ℝ) ≤ ((S_C.card + S_B.card + S_A.card : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at hcast; exact hcast
      have h78_le_1mγ : (X : ℝ) ^ (7 / 8 : ℝ) ≤ (X : ℝ) ^ (1 - γ) :=
        Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith only [hγ_lt18])
      have htot_card : (((Finset.Icc 1 X).filter (· ∈ S_C ∪ S_B ∪ S_A)).card : ℝ) ≤
          (5 * C_ρ + 5 * (d : ℝ) + C₃) * (X : ℝ) ^ (1 - γ) := by
        have h1 : (((Finset.Icc 1 X).filter (· ∈ S_C ∪ S_B ∪ S_A)).card : ℝ) ≤
            (S_C.card : ℝ) + (S_B.card : ℝ) + (S_A.card : ℝ) :=
          le_trans (by exact_mod_cast Finset.card_le_card hsub) hunion_card
        have h2 : 5 * C_ρ * (X : ℝ) ^ (7 / 8 : ℝ) ≤ 5 * C_ρ * (X : ℝ) ^ (1 - γ) :=
          mul_le_mul_of_nonneg_left h78_le_1mγ (by positivity)
        have h3 : 5 * (d : ℝ) * (X : ℝ) ^ (7 / 8 : ℝ) ≤ 5 * (d : ℝ) * (X : ℝ) ^ (1 - γ) :=
          mul_le_mul_of_nonneg_left h78_le_1mγ (by positivity)
        linarith only [h1, hSC_card, hSB_card, hSA_card, h2, h3]
      have hmul := mul_le_mul_of_nonneg_right htot_card (by positivity : 0 ≤ C_div * (X : ℝ) ^ (γ / 2))
      have hexp_add : (X : ℝ) ^ (1 - γ) * (X : ℝ) ^ (γ / 2) = (X : ℝ) ^ (1 - γ / 2) := by
        rw [← Real.rpow_add hX_pos]; congr 1; ring
      calc (((Finset.Icc 1 X).filter (· ∈ S_C ∪ S_B ∪ S_A)).card : ℝ) * (C_div * (X : ℝ) ^ (γ / 2))
          ≤ ((5 * C_ρ + 5 * (d : ℝ) + C₃) * (X : ℝ) ^ (1 - γ)) * (C_div * (X : ℝ) ^ (γ / 2)) := hmul
        _ = C_div * (5 * C_ρ + 5 * (d : ℝ) + C₃) * ((X : ℝ) ^ (1 - γ) * (X : ℝ) ^ (γ / 2)) := by ring
        _ = C_div * (5 * C_ρ + 5 * (d : ℝ) + C₃) * (X : ℝ) ^ (1 - γ / 2) := by rw [hexp_add]
    linarith only [hsum_le, hpart_zero, hpart_big]
  -- 6. Final triangle inequality combining E1, E2, E3 with exponent 1 - γ/2
  have htri : |(sqfreeCount f X : ℝ) - sqfreeDensity f * (X : ℝ)| ≤
      |(sqfreeCount f X : ℝ) - M_sum| +
      |M_sum - partialSum * (X : ℝ)| +
      |sqfreeDensity f * (X : ℝ) - partialSum * (X : ℝ)| := by
    have h1 := abs_sub_le ((sqfreeCount f X : ℝ)) M_sum (sqfreeDensity f * (X : ℝ))
    have h2 := abs_sub_le M_sum (partialSum * (X : ℝ)) (sqfreeDensity f * (X : ℝ))
    rw [abs_sub_comm (partialSum * (X : ℝ)) (sqfreeDensity f * (X : ℝ))] at h2
    linarith only [h1, h2]
  have h14_le : (X : ℝ) ^ (1 / 4 : ℝ) ≤ (X : ℝ) ^ (1 - γ / 2) :=
    Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith only [hγ_lt18])
  have h38_le : (X : ℝ) ^ (3 / 8 : ℝ) ≤ (X : ℝ) ^ (1 - γ / 2) :=
    Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith only [hγ_lt18])
  have h78_le : (X : ℝ) ^ (7 / 8 : ℝ) ≤ (X : ℝ) ^ (1 - γ / 2) :=
    Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith only [hγ_lt18])
  have hA1 : 2 * C_tail * (X : ℝ) ^ (7 / 8 : ℝ) ≤ 2 * C_tail * (X : ℝ) ^ (1 - γ / 2) :=
    mul_le_mul_of_nonneg_left h78_le (by positivity)
  have hA2 : C_ρ * (X : ℝ) ^ (3 / 8 : ℝ) ≤ C_ρ * (X : ℝ) ^ (1 - γ / 2) :=
    mul_le_mul_of_nonneg_left h38_le hCρ_pos.le
  have hA3 : (d : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) ≤ (d : ℝ) * (X : ℝ) ^ (1 - γ / 2) :=
    mul_le_mul_of_nonneg_left h14_le (Nat.cast_nonneg d)
  have hXpos_pow : (0 : ℝ) ≤ (X : ℝ) ^ (1 - γ / 2) := by positivity
  unfold K_tot
  linarith only [htri, hE1, hE2, hE3, hA1, hA2, hA3, hXpos_pow]

end ATGBreakthroughs.Path1
