import Mathlib

/-!
# Posed5837 — Unramified Local Extensions of `ℚ_[p]` and Local Infrastructure

Self-contained local infrastructure over `PadicAlgCl p` for Sections 2–4:

1. Ultrametric norm helpers and `p ∣ Nat.choose (p^a) j` for `1 ≤ j < p^a`.
2. Formal binomial series `binomNegInv p M hM : PowerSeries ℤ_[p]` (when `¬ p ∣ M`), constructed via
   polynomial truncations without denominators `n!`, satisfying `(1 - X) * B^M = 1`.
3. Purely algebraic ultrametric root estimate for `y^M * (1 - β) = 1` in `PadicAlgCl p`.
4. Norm–degree formula `‖x‖^(minpoly K x).natDegree = ‖(minpoly K x).coeff 0‖` for any finite
   intermediate field `K : IntermediateField ℚ_[p] (PadicAlgCl p)`, plus divisibility
   corollaries for unramified extensions and purely ramified extensions `K(π)` (`π^{d₀} = p`).
5. Explicit unramified extension `K = ℚ_[p](α) ⊂ PadicAlgCl p` of any degree `r ≥ 1`,
   with sup-norm formula, value group `p^ℤ`, complete local ring of integers `𝒪_K`
   (`IsLocalRing`, `IsAdicComplete`), Hensel lifting, Teichmüller roots of unity, and
   Frobenius automorphism `σ : K ≃ₐ[ℚ_[p]] K` satisfying `σ(ζ) = ζ^p`.
-/

open Polynomial

namespace Posed5837

/-! ### Part 0: Self-Contained Polynomial & Prime-Power Helpers -/

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]

private lemma eval₂_finset_sum {R S ι : Type*} [Semiring R] [Semiring S]
    (g : R →+* S) (x : S) (s : Finset ι) (f : ι → R[X]) :
    (∑ i ∈ s, f i).eval₂ g x = ∑ i ∈ s, (f i).eval₂ g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, eval₂_add, ih]

private lemma exists_prime_zpow_neg_lt (p : ℕ) [hp : Fact p.Prime] {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, (p : ℝ) ^ (-(n : ℤ)) < ε := by
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hinv_lt1
  refine ⟨n, ?_⟩
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact hn

private lemma poly_eval_sub_eq_mul_sub {R : Type*} [CommRing R] (P : R[X]) (a b : R) :
    ∃ r : R, P.eval a - P.eval b = r * (a - b) := by
  rcases Polynomial.sub_dvd_eval_sub a b P with ⟨r, hr⟩
  exact ⟨r, by rw [hr, mul_comm]⟩

private lemma poly_taylor_second_order {R : Type*} [CommRing R] (P : R[X]) (x δ : R) :
    ∃ Q : R, P.eval (x + δ) = P.eval x + P.derivative.eval x * δ + Q * δ ^ 2 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rcases hp with ⟨Qp, hQp⟩
    rcases hq with ⟨Qq, hQq⟩
    refine ⟨Qp + Qq, ?_⟩
    simp only [eval_add, derivative_add, hQp, hQq]
    ring
  | monomial n a =>
    cases n with
    | zero =>
      refine ⟨0, ?_⟩
      simp
    | succ m =>
      cases m with
      | zero =>
        refine ⟨0, ?_⟩
        simp
        ring
      | succ k =>
        let Q : R := a * ∑ j ∈ Finset.Icc 2 (k + 2),
          δ ^ (j - 2) * x ^ (k + 2 - j) * ↑((k + 2).choose j)
        refine ⟨Q, ?_⟩
        rw [eval_monomial, eval_monomial, derivative_monomial, eval_monomial]
        have hadd : (x + δ) ^ (k + 2) =
            x ^ (k + 2) + ((k + 2 : ℕ) : R) * x ^ (k + 1) * δ +
            (∑ j ∈ Finset.Icc 2 (k + 2), δ ^ (j - 2) * x ^ (k + 2 - j) * ↑((k + 2).choose j)) * δ ^ 2 := by
          rw [add_comm x δ, add_pow]
          have h0 : 0 ∈ Finset.range (k + 3) := Finset.mem_range.mpr (by omega)
          have h1 : 1 ∈ (Finset.range (k + 3)).erase 0 := by
            simp only [Finset.mem_erase, Finset.mem_range]; omega
          rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1]
          have herase : ((Finset.range (k + 3)).erase 0).erase 1 = Finset.Icc 2 (k + 2) := by
            ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega
          rw [herase]
          simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
            pow_one, Nat.choose_one_right, show k + 2 - 1 = k + 1 by omega]
          have hsum_eq : ∑ j ∈ Finset.Icc 2 (k + 2), δ ^ j * x ^ (k + 2 - j) * ↑((k + 2).choose j) =
              (∑ j ∈ Finset.Icc 2 (k + 2), δ ^ (j - 2) * x ^ (k + 2 - j) * ↑((k + 2).choose j)) * δ ^ 2 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
            have hpow : δ ^ (j - 2) * δ ^ 2 = δ ^ j := by rw [← pow_add, Nat.sub_add_cancel hj2]
            calc δ ^ j * x ^ (k + 2 - j) * ↑((k + 2).choose j)
                = (δ ^ (j - 2) * δ ^ 2) * x ^ (k + 2 - j) * ↑((k + 2).choose j) := by rw [hpow]
              _ = δ ^ (j - 2) * x ^ (k + 2 - j) * ↑((k + 2).choose j) * δ ^ 2 := by ring
          rw [hsum_eq]; ring
        rw [hadd]
        dsimp only [Q]
        push_cast
        ring

/-! ### Part 1: Ultrametric Helpers and Prime-Power Binomial Divisibility -/

lemma norm_add_eq_left_of_lt {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
    {x y : E} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  have hne : ‖x‖ ≠ ‖y‖ := ne_of_gt h
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, max_eq_left h.le]

lemma norm_sub_eq_left_of_lt {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
    {x y : E} (h : ‖y‖ < ‖x‖) : ‖x - y‖ = ‖x‖ := by
  rw [sub_eq_add_neg]
  exact norm_add_eq_left_of_lt (by rwa [norm_neg])

lemma norm_finset_sum_le_of_forall {ι E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
    (s : Finset ι) (f : ι → E) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hC]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := IsUltrametricDist.norm_add_le_max (f a) (∑ i ∈ s, f i)
    have h2 : ‖f a‖ ≤ C := h a (Finset.mem_insert_self a s)
    have h3 : ‖∑ i ∈ s, f i‖ ≤ C := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact h1.trans (max_le h2 h3)

lemma norm_multiset_prod_field {E : Type*} [NormedField E] (s : Multiset E) :
    ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a l ih => simp [norm_mul, ih]

/-- Helper for bounding the degree of a finite sum of polynomials strictly below `r`. -/
lemma degree_finset_sum_lt {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    {r : ℕ} (h : ∀ i ∈ s, (f i).degree < (r : WithBot ℕ)) :
    (∑ i ∈ s, f i).degree < (r : WithBot ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, degree_zero]
    exact WithBot.bot_lt_coe r
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (degree_add_le _ _).trans_lt
      (max_lt (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- For any prime `p`, `a`, and `1 ≤ j < p^a`, we have `p ∣ Nat.choose (p^a) j`. -/
theorem prime_dvd_choose_prime_pow {p a j : ℕ} (hp : Nat.Prime p)
    (hj1 : 1 ≤ j) (hj2 : j < p ^ a) : p ∣ Nat.choose (p ^ a) j := by
  have hrec : j * Nat.choose (p ^ a) j = p ^ a * Nat.choose (p ^ a - 1) (j - 1) := by
    have h1 := Nat.add_one_mul_choose_eq (p ^ a - 1) (j - 1)
    have hpa : 1 ≤ p ^ a := Nat.one_le_pow a p hp.one_lt.le
    rw [Nat.sub_add_cancel hpa, Nat.sub_add_cancel hj1] at h1
    linarith
  by_contra hnot
  have h1 : p ^ a ∣ j * Nat.choose (p ^ a) j := ⟨Nat.choose (p ^ a - 1) (j - 1), hrec⟩
  have hcop : Nat.Coprime (p ^ a) (Nat.choose (p ^ a) j) :=
    (hp.coprime_iff_not_dvd.mpr hnot).pow_left a
  have hdvd_j : p ^ a ∣ j := hcop.dvd_of_dvd_mul_right h1
  have hle : p ^ a ≤ j := Nat.le_of_dvd (by omega) hdvd_j
  omega

/-- For any prime `p`, `a`, and `x, y` in a commutative ring `R`,
`(x + y)^(p^a) = x^(p^a) + y^(p^a) + p * r` for some `r : R`. -/
lemma add_pow_prime_pow_sub {R : Type*} [CommRing R] {p a : ℕ} (hp : Nat.Prime p) (x y : R) :
    ∃ r : R, (x + y) ^ (p ^ a) = x ^ (p ^ a) + y ^ (p ^ a) + (p : R) * r := by
  have hpa_pos : 0 < p ^ a := pow_pos hp.pos a
  rw [add_pow]
  have hsplit : ∑ m ∈ Finset.range (p ^ a + 1), x ^ m * y ^ (p ^ a - m) * ↑((p ^ a).choose m) =
      x ^ (p ^ a) + y ^ (p ^ a) +
      ∑ m ∈ Finset.Ioo 0 (p ^ a), x ^ m * y ^ (p ^ a - m) * ↑((p ^ a).choose m) := by
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one]
    have h0 : 0 ∈ Finset.range (p ^ a) := Finset.mem_range.mpr hpa_pos
    rw [← Finset.add_sum_erase _ _ h0]
    simp only [pow_zero, Nat.sub_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one]
    have herase : (Finset.range (p ^ a)).erase 0 = Finset.Ioo 0 (p ^ a) := by
      ext m; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ioo]; omega
    rw [herase]
    ring
  rw [hsplit]
  have hdvd_each : ∀ m ∈ Finset.Ioo 0 (p ^ a),
      (p : R) ∣ x ^ m * y ^ (p ^ a - m) * ↑((p ^ a).choose m) := by
    intro m hm
    rw [Finset.mem_Ioo] at hm
    rcases prime_dvd_choose_prime_pow hp hm.1 hm.2 with ⟨c, hc⟩
    refine ⟨x ^ m * y ^ (p ^ a - m) * (c : R), ?_⟩
    rw [hc, Nat.cast_mul]
    ring
  rcases Finset.dvd_sum hdvd_each with ⟨r, hr⟩
  exact ⟨r, by rw [hr]⟩

/-! ### Part 2: Formal Binomial Series `B_M(X) = (1 - X)^{-1/M} ∈ PowerSeries ℤ_[p]` -/

section BinomialSeries

variable (p M : ℕ) [hp : Fact p.Prime]

lemma isUnit_natCast_padicInt (hM : ¬ p ∣ M) : IsUnit (M : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff]
  by_contra hne
  have hlt : ‖(M : ℤ_[p])‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _) hne
  rw [PadicInt.norm_lt_one_iff_dvd] at hlt
  have h0 : PadicInt.toZMod (M : ℤ_[p]) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton]
    exact hlt
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at h0
  exact hM h0

/-- Inverse of `M : ℤ_[p]` when `¬ p ∣ M`. -/
noncomputable def invNatPadicInt (hM : ¬ p ∣ M) : ℤ_[p] :=
  ((isUnit_natCast_padicInt p M hM).unit⁻¹ : ℤ_[p]ˣ)

lemma mul_invNatPadicInt (hM : ¬ p ∣ M) : (M : ℤ_[p]) * invNatPadicInt p M hM = 1 :=
  (isUnit_natCast_padicInt p M hM).mul_val_inv

/-- Polynomial truncation `P_N` of degree `≤ N` satisfying `P_N^M ≡ ∑_{k ≤ N} X^k (mod X^{N+1})`. -/
noncomputable def truncBinomNegInv (hM : ¬ p ∣ M) : ℕ → ℤ_[p][X]
  | 0 => 1
  | N + 1 =>
    let P := truncBinomNegInv hM N
    let c := invNatPadicInt p M hM * (1 - (P ^ M).coeff (N + 1))
    P + C c * X ^ (N + 1)

lemma truncBinomNegInv_coeff_le (hM : ¬ p ∣ M) (N k : ℕ) (hk : k ≤ N) :
    (truncBinomNegInv p M hM (N + 1)).coeff k = (truncBinomNegInv p M hM N).coeff k := by
  dsimp only [truncBinomNegInv]
  rw [coeff_add, coeff_C_mul_X_pow, if_neg (by omega : k ≠ N + 1), add_zero]

lemma truncBinomNegInv_coeff_stable (hM : ¬ p ∣ M) {m n k : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    (truncBinomNegInv p M hM n).coeff k = (truncBinomNegInv p M hM m).coeff k := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ r hmr ih =>
    rw [truncBinomNegInv_coeff_le p M hM r k (hkm.trans hmr), ih]

lemma truncBinomNegInv_coeff_zero (hM : ¬ p ∣ M) (N : ℕ) :
    (truncBinomNegInv p M hM N).coeff 0 = 1 := by
  rw [truncBinomNegInv_coeff_stable p M hM (Nat.zero_le 0) (Nat.zero_le N)]
  simp [truncBinomNegInv]

lemma truncBinomNegInv_pow_coeff (hM : ¬ p ∣ M) (N : ℕ) :
    ∀ k ≤ N, ((truncBinomNegInv p M hM N) ^ M).coeff k = 1 := by
  have hM_ne : M ≠ 0 := fun h0 => hM (h0 ▸ dvd_zero p)
  induction N with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [truncBinomNegInv]
  | succ N ih =>
    intro k hk
    set P := truncBinomNegInv p M hM N
    set c := invNatPadicInt p M hM * (1 - (P ^ M).coeff (N + 1))
    set Q : ℤ_[p][X] := C c * X ^ (N + 1)
    change ((P + Q) ^ M).coeff k = 1
    rw [add_comm P Q, add_pow]
    have h0 : 0 ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
    have h1 : 1 ∈ (Finset.range (M + 1)).erase 0 := by
      simp only [Finset.mem_erase, Finset.mem_range]; omega
    rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      pow_one, Nat.choose_one_right, coeff_add]
    have hrest0 : (∑ j ∈ ((Finset.range (M + 1)).erase 0).erase 1,
        Q ^ j * P ^ (M - j) * ((M.choose j : ℕ) : ℤ_[p][X])).coeff k = 0 := by
      rw [coeff_finset_sum]
      apply Finset.sum_eq_zero
      intro j hj
      simp only [Finset.mem_erase, Finset.mem_range] at hj
      have hj2 : 2 ≤ j := by omega
      have hQpow : Q ^ j = C (c ^ j) * X ^ (j * (N + 1)) := by
        dsimp only [Q]
        rw [mul_pow, ← C_pow, ← pow_mul, mul_comm (N + 1) j]
      have hterm : Q ^ j * P ^ (M - j) * ((M.choose j : ℕ) : ℤ_[p][X]) =
          (C (c ^ j) * P ^ (M - j) * ((M.choose j : ℕ) : ℤ_[p][X])) * X ^ (j * (N + 1)) := by
        rw [hQpow]; ring
      rw [hterm, coeff_mul_X_pow']
      have hlt : k < j * (N + 1) := by nlinarith
      simp [not_le.mpr hlt]
    rw [hrest0, add_zero]
    have hlin : (Q * P ^ (M - 1) * (M : ℤ_[p][X])).coeff k =
        if k = N + 1 then (M : ℤ_[p]) * c else 0 := by
      have hrew : Q * P ^ (M - 1) * (M : ℤ_[p][X]) =
          (C ((M : ℤ_[p]) * c) * P ^ (M - 1)) * X ^ (N + 1) := by
        dsimp only [Q]
        rw [show C ((M : ℤ_[p]) * c) = (M : ℤ_[p][X]) * C c by rw [map_mul, map_natCast]]
        ring
      rw [hrew, coeff_mul_X_pow']
      by_cases hkeq : k = N + 1
      · subst hkeq
        simp only [le_refl, ↓reduceIte, Nat.sub_self, mul_coeff_zero, coeff_C_zero]
        have hP0 : (P ^ (M - 1)).coeff 0 = 1 := by
          rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero,
            truncBinomNegInv_coeff_zero, one_pow]
        rw [hP0, mul_one]
      · have hlt : k < N + 1 := by omega
        simp [hkeq, not_le.mpr hlt]
    rw [hlin]
    by_cases hkeq : k = N + 1
    · subst hkeq
      simp only [↓reduceIte]
      dsimp only [c]
      rw [← mul_assoc, mul_invNatPadicInt p M hM, one_mul]
      ring
    · simp only [hkeq, ↓reduceIte, add_zero]
      exact ih k (by omega)

/-- Formal power series `B_M(X) = (1 - X)^{-1/M} ∈ PowerSeries ℤ_[p]` when `¬ p ∣ M`. -/
noncomputable def binomNegInv (hM : ¬ p ∣ M) : PowerSeries ℤ_[p] :=
  PowerSeries.mk fun n => (truncBinomNegInv p M hM n).coeff n

lemma coeff_binomNegInv (hM : ¬ p ∣ M) (n : ℕ) :
    PowerSeries.coeff n (binomNegInv p M hM) = (truncBinomNegInv p M hM n).coeff n :=
  PowerSeries.coeff_mk n _

lemma binomNegInv_coeff_zero (hM : ¬ p ∣ M) :
    PowerSeries.coeff 0 (binomNegInv p M hM) = 1 := by
  rw [coeff_binomNegInv, truncBinomNegInv_coeff_zero]

lemma binomNegInv_coeff_one (hM : ¬ p ∣ M) :
    PowerSeries.coeff 1 (binomNegInv p M hM) = invNatPadicInt p M hM := by
  rw [coeff_binomNegInv]
  dsimp only [truncBinomNegInv]
  rw [coeff_add, coeff_C_mul_X_pow, if_pos rfl, one_pow, coeff_one]
  simp

/-- Core identity: `(1 - X) * B_M(X)^M = 1` in `PowerSeries ℤ_[p]`. -/
theorem one_sub_X_mul_binomNegInv_pow (hM : ¬ p ∣ M) :
    (1 - PowerSeries.X) * (binomNegInv p M hM) ^ M = 1 := by
  have hpow_coeff : ∀ n : ℕ, PowerSeries.coeff n ((binomNegInv p M hM) ^ M) = 1 := by
    intro n
    let P : ℤ_[p][X] := truncBinomNegInv p M hM n
    have hagree : ∀ k ≤ n, PowerSeries.coeff k (binomNegInv p M hM) =
        PowerSeries.coeff k (P : PowerSeries ℤ_[p]) := by
      intro k hk
      rw [coeff_binomNegInv, Polynomial.coeff_coe]
      exact (truncBinomNegInv_coeff_stable p M hM le_rfl hk).symm
    have hpow_agree : ∀ (r : ℕ), ∀ k ≤ n,
        PowerSeries.coeff k ((binomNegInv p M hM) ^ r) =
        PowerSeries.coeff k ((P : PowerSeries ℤ_[p]) ^ r) := by
      intro r
      induction r with
      | zero => intro k _; simp
      | succ r ih =>
        intro k hk
        rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun ab hab => ?_
        have hsum : ab.1 + ab.2 = k := by simpa using hab
        rw [ih ab.1 (by omega), hagree ab.2 (by omega)]
    rw [hpow_agree M n le_rfl, ← Polynomial.coe_pow, Polynomial.coeff_coe]
    exact truncBinomNegInv_pow_coeff p M hM n n le_rfl
  ext n
  rw [sub_mul, one_mul, map_sub]
  cases n with
  | zero =>
    rw [hpow_coeff 0, PowerSeries.coeff_zero_X_mul, sub_zero, PowerSeries.coeff_zero_one]
  | succ n =>
    rw [hpow_coeff (n + 1), PowerSeries.coeff_succ_X_mul, hpow_coeff n, sub_self,
      PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n)]

end BinomialSeries

/-! ### Part 3: Purely Algebraic Ultrametric Root Estimate in `PadicAlgCl p` -/

section AlgebraicBinomialRoot

variable {p : ℕ} [hp : Fact p.Prime]

lemma norm_natCast_eq_one_of_not_dvd {M : ℕ} (hM : ¬ p ∣ M) :
    ‖(M : PadicAlgCl p)‖ = 1 := by
  have h1 : (M : PadicAlgCl p) = ((M : ℚ_[p]) : PadicAlgCl p) := by simp
  rw [h1, PadicAlgCl.norm_extends]
  have h2 : (M : ℚ_[p]) = ((M : ℤ_[p]) : ℚ_[p]) := by simp
  rw [h2]
  exact PadicInt.isUnit_iff.mp (isUnit_natCast_padicInt p M hM)

/-- In `PadicAlgCl p`, for `‖β‖ < 1` and `¬ p ∣ M`, there exists a unique `y` with
`y^M * (1 - β) = 1` and `‖y - 1‖ < 1`. -/
theorem exists_unique_binom_root {M : ℕ} (hM : ¬ p ∣ M) {β : PadicAlgCl p} (hβ : ‖β‖ < 1) :
    ∃! y : PadicAlgCl p, y ^ M * (1 - β) = 1 ∧ ‖y - 1‖ < 1 := by
  have hM_ne : M ≠ 0 := fun h0 => hM (h0 ▸ dvd_zero p)
  have hM_norm : ‖(M : PadicAlgCl p)‖ = 1 := norm_natCast_eq_one_of_not_dvd hM
  have h1mβ_norm : ‖(1 : PadicAlgCl p) - β‖ = 1 := by
    rw [norm_sub_eq_left_of_lt (by simpa using hβ), norm_one]
  have h1mβ_ne : (1 : PadicAlgCl p) - β ≠ 0 := norm_ne_zero_iff.mp (by rw [h1mβ_norm]; norm_num)
  have hex : ∃ y : PadicAlgCl p, y ^ M * (1 - β) = 1 ∧ ‖y - 1‖ < 1 := by
    let F : (PadicAlgCl p)[X] := X ^ M - C ((1 - β)⁻¹)
    have hFm : F.Monic := monic_X_pow_sub_C _ hM_ne
    have hFs : F.Splits := IsAlgClosed.splits F
    have hev1 : F.eval 1 = (F.roots.map fun r => (1 : PadicAlgCl p) - r).prod :=
      hFs.eval_eq_prod_roots_of_monic hFm 1
    have hF1_norm : ‖F.eval 1‖ = ‖β‖ := by
      have heq : F.eval 1 = -β * (1 - β)⁻¹ := by
        simp only [F, eval_sub, eval_pow, eval_X, eval_C, one_pow]
        field_simp [h1mβ_ne]
        ring
      rw [heq, norm_mul, norm_neg, norm_inv, h1mβ_norm, inv_one, mul_one]
    by_contra hnone
    push Not at hnone
    have hge1 : ∀ r ∈ F.roots, 1 ≤ ‖(1 : PadicAlgCl p) - r‖ := by
      intro r hr
      have hroot : r ^ M * (1 - β) = 1 := by
        have h0 := (mem_roots hFm.ne_zero).mp hr
        simp only [IsRoot.def, F, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at h0
        rw [h0, inv_mul_cancel₀ h1mβ_ne]
      have hnotlt := hnone r hroot
      rw [norm_sub_rev]
      linarith
    have hprod_ge1 : 1 ≤ ‖F.eval 1‖ := by
      rw [hev1, norm_multiset_prod_field]
      have hms : ∀ s : Multiset ℝ, (∀ x ∈ s, (1 : ℝ) ≤ x) → 1 ≤ s.prod := by
        intro s hs
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a l ih =>
          rw [Multiset.prod_cons]
          have ha := hs a (Multiset.mem_cons_self a l)
          have hl := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
          nlinarith
      apply hms
      intro x hx
      rcases Multiset.mem_map.mp hx with ⟨u, hu, rfl⟩
      rcases Multiset.mem_map.mp hu with ⟨r, hr, rfl⟩
      exact hge1 r hr
    linarith
  rcases hex with ⟨y, hy⟩
  refine ⟨y, hy, fun y' hy' => ?_⟩
  by_contra hne
  have hpow_eq : y' ^ M = y ^ M := by
    apply mul_right_cancel₀ h1mβ_ne
    rw [hy'.1, hy.1]
  have hgeom : (y' - y) * ∑ j ∈ Finset.range M, y' ^ j * y ^ (M - 1 - j) = 0 := by
    have h1 := geom_sum₂_mul y' y M
    rw [hpow_eq, sub_self] at h1
    rw [mul_comm, h1]
  have hsum0 : ∑ j ∈ Finset.range M, y' ^ j * y ^ (M - 1 - j) = 0 :=
    (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hne)
  have hdiff_lt1 : ‖(∑ j ∈ Finset.range M, y' ^ j * y ^ (M - 1 - j)) - (M : PadicAlgCl p)‖ < 1 := by
    have hrew : (∑ j ∈ Finset.range M, y' ^ j * y ^ (M - 1 - j)) - (M : PadicAlgCl p) =
        ∑ j ∈ Finset.range M, (y' ^ j * y ^ (M - 1 - j) - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hrew]
    have hpow_close : ∀ (z : PadicAlgCl p) (k : ℕ), ‖z - 1‖ < 1 → ‖z ^ k - 1‖ < 1 := by
      intro z k hz
      have hz_le1 : ‖z‖ ≤ 1 := by
        have := IsUltrametricDist.norm_add_le_max (z - 1) 1
        simpa [sub_add_cancel] using this.trans (max_le hz.le norm_one.le)
      induction k with
      | zero => simp
      | succ k ih =>
        have : z ^ (k + 1) - 1 = z ^ k * (z - 1) + (z ^ k - 1) := by rw [pow_succ]; ring
        rw [this]
        have h1 : ‖z ^ k * (z - 1)‖ < 1 := by
          rw [norm_mul, norm_pow]
          have hzk : ‖z‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg z) hz_le1
          nlinarith [norm_nonneg (z - 1)]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 ih)
    have hterm_lt : ∀ j ∈ Finset.range M, ‖y' ^ j * y ^ (M - 1 - j) - 1‖ < 1 := by
      intro j _
      have ha := hpow_close y' j hy'.2
      have hb := hpow_close y (M - 1 - j) hy.2
      have hy'_le1 : ‖y' ^ j‖ ≤ 1 := by
        have := IsUltrametricDist.norm_add_le_max (y' ^ j - 1) 1
        simpa [sub_add_cancel] using this.trans (max_le ha.le norm_one.le)
      have heq : y' ^ j * y ^ (M - 1 - j) - 1 = y' ^ j * (y ^ (M - 1 - j) - 1) + (y' ^ j - 1) := by ring
      rw [heq]
      have h1 : ‖y' ^ j * (y ^ (M - 1 - j) - 1)‖ < 1 := by
        rw [norm_mul]; nlinarith [norm_nonneg (y ^ (M - 1 - j) - 1)]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 ha)
    have hne_r : (Finset.range M).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hM_ne)⟩
    obtain ⟨j0, hj0, hj0_max⟩ := Finset.exists_max_image (Finset.range M)
      (fun j => ‖y' ^ j * y ^ (M - 1 - j) - 1‖) hne_r
    exact (norm_finset_sum_le_of_forall _ _ (norm_nonneg _) hj0_max).trans_lt (hterm_lt j0 hj0)
  rw [hsum0, zero_sub, norm_neg, hM_norm] at hdiff_lt1
  linarith

/-- Sharp ultrametric estimate for the root `y` of `y^M * (1 - β) = 1` with `‖y - 1‖ < 1`:
`‖y - 1 - (M : PadicAlgCl p)⁻¹ * β‖ ≤ ‖β‖ ^ 2`, and hence `‖y - 1‖ = ‖β‖`. -/
theorem norm_binom_root_linear_approx {M : ℕ} (hM : ¬ p ∣ M) {β y : PadicAlgCl p}
    (hβ : ‖β‖ < 1) (heq : y ^ M * (1 - β) = 1) (hy : ‖y - 1‖ < 1) :
    ‖y - 1 - (M : PadicAlgCl p)⁻¹ * β‖ ≤ ‖β‖ ^ 2 ∧ ‖y - 1‖ = ‖β‖ := by
  have hM_ne : M ≠ 0 := fun h0 => hM (h0 ▸ dvd_zero p)
  have hM_norm : ‖(M : PadicAlgCl p)‖ = 1 := norm_natCast_eq_one_of_not_dvd hM
  have hM_cast_ne : (M : PadicAlgCl p) ≠ 0 := norm_ne_zero_iff.mp (by rw [hM_norm]; norm_num)
  set t : PadicAlgCl p := y - 1
  have hy_eq : y = 1 + t := by simp [t]
  have hexp : ∃ S : PadicAlgCl p, ‖S‖ ≤ 1 ∧ (1 + t) ^ M = 1 + (M : PadicAlgCl p) * t + t ^ 2 * S := by
    let S : PadicAlgCl p := ∑ j ∈ Finset.Icc 2 M, t ^ (j - 2) * ↑(M.choose j)
    refine ⟨S, ?_, ?_⟩
    · refine norm_finset_sum_le_of_forall _ _ zero_le_one fun j _ => ?_
      rw [norm_mul, norm_pow]
      have ht1 : ‖t‖ ^ (j - 2) ≤ 1 := pow_le_one₀ (norm_nonneg t) hy.le
      have hch : ‖((M.choose j : ℕ) : PadicAlgCl p)‖ ≤ 1 := by
        rw [show ((M.choose j : ℕ) : PadicAlgCl p) = ((((M.choose j : ℕ) : ℤ_[p]) : ℚ_[p]) : PadicAlgCl p) by simp,
          PadicAlgCl.norm_extends]
        exact PadicInt.norm_le_one _
      exact mul_le_one₀ ht1 (norm_nonneg _) hch
    · rw [add_comm (1 : PadicAlgCl p) t, add_pow]
      have h0 : 0 ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
      have h1 : 1 ∈ (Finset.range (M + 1)).erase 0 := by
        simp only [Finset.mem_erase, Finset.mem_range]; omega
      rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1]
      have herase : ((Finset.range (M + 1)).erase 0).erase 1 = Finset.Icc 2 M := by
        ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega
      rw [herase]
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
        pow_one, Nat.choose_one_right]
      have hsum_eq : ∑ j ∈ Finset.Icc 2 M, t ^ j * ↑(M.choose j) = t ^ 2 * S := by
        dsimp only [S]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hj2]
      rw [hsum_eq]; ring
  rcases hexp with ⟨S, hS, hpowM⟩
  have hrel : (M : PadicAlgCl p) * t - β = β * ((M : PadicAlgCl p) * t) - (1 - β) * t ^ 2 * S := by
    rw [hy_eq, hpowM] at heq
    linear_combination heq
  have h1mβ_le1 : ‖(1 : PadicAlgCl p) - β‖ ≤ 1 := by
    rw [norm_sub_eq_left_of_lt (by simpa using hβ), norm_one]
  have ht_le_β : ‖t‖ ≤ ‖β‖ := by
    by_contra hgt
    push Not at hgt
    have ht_pos : 0 < ‖t‖ := lt_of_le_of_lt (norm_nonneg β) hgt
    have hlhs : ‖(M : PadicAlgCl p) * t - β‖ = ‖t‖ := by
      have hMt : ‖(M : PadicAlgCl p) * t‖ = ‖t‖ := by rw [norm_mul, hM_norm, one_mul]
      rw [norm_sub_eq_left_of_lt (by rw [hMt]; exact hgt), hMt]
    have hrhs1 : ‖β * ((M : PadicAlgCl p) * t)‖ < ‖t‖ := by
      rw [norm_mul, norm_mul, hM_norm, one_mul]
      nlinarith
    have hrhs2 : ‖(1 - β) * t ^ 2 * S‖ < ‖t‖ := by
      rw [norm_mul, norm_mul, norm_pow]
      have h1 : ‖1 - β‖ * ‖t‖ ^ 2 * ‖S‖ ≤ 1 * ‖t‖ ^ 2 * 1 := by
        have ht2 : 0 ≤ ‖t‖ ^ 2 := sq_nonneg _
        have h12 : ‖1 - β‖ * ‖t‖ ^ 2 ≤ 1 * ‖t‖ ^ 2 := mul_le_mul_of_nonneg_right h1mβ_le1 ht2
        exact mul_le_mul h12 hS (norm_nonneg S) (by positivity)
      nlinarith
    have hrhs_lt : ‖β * ((M : PadicAlgCl p) * t) - (1 - β) * t ^ 2 * S‖ < ‖t‖ := by
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hrhs1 (by rwa [norm_neg]))
    rw [← hrel, hlhs] at hrhs_lt
    exact lt_irrefl _ hrhs_lt
  have hmain : ‖(M : PadicAlgCl p) * t - β‖ ≤ ‖β‖ ^ 2 := by
    rw [hrel, sub_eq_add_neg]
    have h1 : ‖β * ((M : PadicAlgCl p) * t)‖ ≤ ‖β‖ ^ 2 := by
      rw [norm_mul, norm_mul, hM_norm, one_mul, sq]
      exact mul_le_mul_of_nonneg_left ht_le_β (norm_nonneg β)
    have h2 : ‖-((1 - β) * t ^ 2 * S)‖ ≤ ‖β‖ ^ 2 := by
      rw [norm_neg, norm_mul, norm_mul, norm_pow]
      have ht2 : ‖t‖ ^ 2 ≤ ‖β‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg t) ht_le_β 2
      have h12 : ‖1 - β‖ * ‖t‖ ^ 2 ≤ 1 * ‖β‖ ^ 2 := mul_le_mul h1mβ_le1 ht2 (sq_nonneg _) zero_le_one
      have := mul_le_mul h12 hS (norm_nonneg S) (by positivity)
      linarith
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)
  have hlin : ‖t - (M : PadicAlgCl p)⁻¹ * β‖ ≤ ‖β‖ ^ 2 := by
    have hrew : t - (M : PadicAlgCl p)⁻¹ * β = (M : PadicAlgCl p)⁻¹ * ((M : PadicAlgCl p) * t - β) := by
      field_simp [hM_cast_ne]
    rw [hrew, norm_mul, norm_inv, hM_norm, inv_one, one_mul]
    exact hmain
  refine ⟨hlin, ?_⟩
  by_cases hβ0 : β = 0
  · subst hβ0; simpa using hlin
  · have hβ_pos : 0 < ‖β‖ := norm_pos_iff.mpr hβ0
    have hinvβ : ‖(M : PadicAlgCl p)⁻¹ * β‖ = ‖β‖ := by
      rw [norm_mul, norm_inv, hM_norm, inv_one, one_mul]
    have hsq_lt : ‖t - (M : PadicAlgCl p)⁻¹ * β‖ < ‖(M : PadicAlgCl p)⁻¹ * β‖ := by
      rw [hinvβ]; exact hlin.trans_lt (by nlinarith)
    have : t = (M : PadicAlgCl p)⁻¹ * β + (t - (M : PadicAlgCl p)⁻¹ * β) := by ring
    rw [this, norm_add_eq_left_of_lt hsq_lt, hinvβ]

end AlgebraicBinomialRoot

/-! ### Part 4: Norm–Minimal Polynomial Degree Formula over Finite Subfields of `PadicAlgCl p` -/

section DegreeFormula

variable {p : ℕ} [hp : Fact p.Prime]

/-- For any finite intermediate field `K ⊂ PadicAlgCl p` and any `x : PadicAlgCl p`,
`‖x‖ ^ (minpoly K x).natDegree = ‖((minpoly K x).coeff 0 : PadicAlgCl p)‖`. -/
theorem norm_pow_minpoly_natDegree_eq_norm_coeff_zero
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]
    (x : PadicAlgCl p) :
    ‖x‖ ^ (minpoly K x).natDegree = ‖((minpoly K x).coeff 0 : PadicAlgCl p)‖ := by
  let _ : NormedField K :=
    { (inferInstance : Field K), (inferInstance : MetricSpace K) with
      norm := fun y => ‖(y : PadicAlgCl p)‖
      dist_eq := fun y z => by
        change dist (y : PadicAlgCl p) (z : PadicAlgCl p) = ‖-(y : PadicAlgCl p) + (z : PadicAlgCl p)‖
        rw [dist_eq_norm, ← norm_neg ((y : PadicAlgCl p) - (z : PadicAlgCl p))]
        congr 1; ring
      norm_mul := fun y z => norm_mul (y : PadicAlgCl p) (z : PadicAlgCl p) }
  let _ : NontriviallyNormedField K :=
    { (inferInstance : NormedField K) with
      non_trivial := by
        obtain ⟨c, hc⟩ := NontriviallyNormedField.non_trivial (α := ℚ_[p])
        exact ⟨algebraMap ℚ_[p] K c, by
          change ‖(c : PadicAlgCl p)‖ > 1
          rwa [PadicAlgCl.norm_extends]⟩ }
  let _ : NormedSpace ℚ_[p] K :=
    { norm_smul_le := fun c y => by
        change ‖c • (y : PadicAlgCl p)‖ ≤ ‖c‖ * ‖(y : PadicAlgCl p)‖
        exact norm_smul_le c (y : PadicAlgCl p) }
  have _ : CompleteSpace K := FiniteDimensional.complete ℚ_[p] K
  let _ : NormedAlgebra K (PadicAlgCl p) :=
    { norm_smul_le := fun c y => by
        change ‖(c : PadicAlgCl p) * y‖ ≤ ‖(c : PadicAlgCl p)‖ * ‖y‖
        rw [norm_mul] }
  have _ : IsUltrametricDist K :=
    ⟨fun y z w => IsUltrametricDist.dist_triangle_max (y : PadicAlgCl p) (z : PadicAlgCl p) (w : PadicAlgCl p)⟩
  have _ : Algebra.IsAlgebraic K (PadicAlgCl p) :=
    Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) K
  have hnx : ‖x‖ = spectralNorm K (PadicAlgCl p) x :=
    NormedAlgebra.norm_eq_spectralNorm K x
  have hspec := spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow
    (K := K) (L := PadicAlgCl p) x
  have hdeg_pos : 0 < (minpoly K x).natDegree :=
    minpoly.natDegree_pos (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hc_nn : 0 ≤ ‖((minpoly K x).coeff 0 : PadicAlgCl p)‖ := norm_nonneg _
  have hspec' : ‖x‖ = ‖((minpoly K x).coeff 0 : PadicAlgCl p)‖ ^ (1 / ((minpoly K x).natDegree : ℝ)) := by
    rw [hnx, hspec]; rfl
  rw [hspec', ← Real.rpow_natCast, ← Real.rpow_mul hc_nn, one_div,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hdeg_pos.ne'), Real.rpow_one]

/-- **Valuation-denominator divisibility**: Suppose every nonzero element `y : K` has norm
`(p : ℝ) ^ (z / d₀)` for some `z : ℤ`. If `x : PadicAlgCl p` satisfies
`‖x‖ = (p : ℝ) ^ (-(a : ℝ) / (d₀ * D))` with `Nat.Coprime a D`, then `D ∣ (minpoly K x).natDegree`. -/
theorem dvd_minpoly_natDegree_of_norm_rpow
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]
    {d₀ D a : ℕ} (hd₀ : 1 ≤ d₀) (hD : 1 ≤ D) (hcop : Nat.Coprime a D)
    (hK_vals : ∀ y : K, y ≠ 0 → ∃ z : ℤ, ‖(y : PadicAlgCl p)‖ = (p : ℝ) ^ ((z : ℝ) / (d₀ : ℝ)))
    {x : PadicAlgCl p} (hx_norm : ‖x‖ = (p : ℝ) ^ (-(a : ℝ) / ((d₀ * D : ℕ) : ℝ))) :
    D ∣ (minpoly K x).natDegree := by
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp_pos : (0 : ℝ) < p := by linarith
  have hx_ne : x ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hx_norm
    exact (Real.rpow_pos_of_pos hp_pos _).ne hx_norm
  have hc0_ne : (minpoly K x).coeff 0 ≠ 0 :=
    minpoly.coeff_zero_ne_zero (Algebra.IsAlgebraic.isAlgebraic x).isIntegral hx_ne
  rcases hK_vals ((minpoly K x).coeff 0) hc0_ne with ⟨z, hz⟩
  have hpow := norm_pow_minpoly_natDegree_eq_norm_coeff_zero K x
  rw [hx_norm, hz, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le] at hpow
  have hexp_eq : (-(a : ℝ) / ((d₀ * D : ℕ) : ℝ)) * ((minpoly K x).natDegree : ℝ) =
      (z : ℝ) / (d₀ : ℝ) :=
    (Real.rpow_right_inj hp_pos hp_gt1.ne').mp hpow
  have hd₀_ne : (d₀ : ℝ) ≠ 0 := by positivity
  have hD_ne : (D : ℝ) ≠ 0 := by positivity
  have hmul : (-(a : ℝ)) * ((minpoly K x).natDegree : ℝ) = (z : ℝ) * (D : ℝ) := by
    push_cast at hexp_eq
    field_simp [hd₀_ne, hD_ne] at hexp_eq
    linarith
  have hmul_int : (-(a : ℤ)) * ((minpoly K x).natDegree : ℤ) = z * (D : ℤ) := by
    exact_mod_cast hmul
  have hdvd_nat : D ∣ a * (minpoly K x).natDegree := by
    refine ⟨z.natAbs, ?_⟩
    have := congrArg Int.natAbs hmul_int
    simp only [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast] at this
    linarith
  exact hcop.symm.dvd_of_dvd_mul_left hdvd_nat

/-- If `K ⊂ PadicAlgCl p` has value group `p^ℤ` and `π : PadicAlgCl p` satisfies `π ^ d₀ = p`,
then every nonzero element of `K' = K(π)` has norm `(p : ℝ) ^ (z / d₀)` for some `z : ℤ`. -/
theorem norm_eisenstein_adjoin_mem
    (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    (hK_vals : ∀ y : K, y ≠ 0 → ∃ z : ℤ, ‖(y : PadicAlgCl p)‖ = (p : ℝ) ^ (z : ℝ))
    {d₀ : ℕ} (hd₀ : 1 ≤ d₀) {π : PadicAlgCl p} (hπ : π ^ d₀ = (p : PadicAlgCl p)) :
    ∀ y : IntermediateField.adjoin K ({π} : Set (PadicAlgCl p)), y ≠ 0 →
      ∃ z : ℤ, ‖(y : PadicAlgCl p)‖ = (p : ℝ) ^ ((z : ℝ) / (d₀ : ℝ)) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hπ_norm : ‖π‖ = (p : ℝ) ^ (-(1 : ℝ) / (d₀ : ℝ)) := by
    have hn := congrArg norm hπ
    rw [norm_pow, show (p : PadicAlgCl p) = ((p : ℚ_[p]) : PadicAlgCl p) by simp,
      PadicAlgCl.norm_extends, Padic.norm_p] at hn
    have hpow : ‖π‖ ^ d₀ = ((p : ℝ) ^ (-(1 : ℝ) / (d₀ : ℝ))) ^ d₀ := by
      rw [hn, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
      have hd₀_ne : (d₀ : ℝ) ≠ 0 := by positivity
      rw [div_mul_cancel₀ _ hd₀_ne, Real.rpow_neg_one]
    exact (pow_left_inj₀ (norm_nonneg π) (Real.rpow_nonneg hp_pos.le _) (by omega)).mp hpow
  have hspan : ∀ y : IntermediateField.adjoin K ({π} : Set (PadicAlgCl p)),
      ∃ c : Fin d₀ → K, (y : PadicAlgCl p) = ∑ i : Fin d₀, (c i : PadicAlgCl p) * π ^ (i : ℕ) := by
    intro y
    have hπ_int : IsIntegral K π :=
      ⟨X ^ d₀ - C (p : K), monic_X_pow_sub_C _ (by omega), by simp [hπ]⟩
    let pb := IntermediateField.adjoin.powerBasis hπ_int
    have hpb_dim_le : pb.dim ≤ d₀ := by
      rw [IntermediateField.adjoin.powerBasis_dim hπ_int]
      have hdvd : minpoly K π ∣ X ^ d₀ - C (p : K) := minpoly.dvd K π (by simp [hπ])
      have h1 := natDegree_le_of_dvd hdvd (monic_X_pow_sub_C (p : K) (by omega)).ne_zero
      rwa [natDegree_X_pow_sub_C] at h1
    have hpb_gen : ((pb.gen : IntermediateField.adjoin K ({π} : Set (PadicAlgCl p))) : PadicAlgCl p) = π := by
      rw [IntermediateField.adjoin.powerBasis_gen hπ_int]
      rfl
    let c : Fin d₀ → K := fun i =>
      if h : (i : ℕ) < pb.dim then pb.basis.repr y ⟨i, h⟩ else 0
    let f : ℕ → PadicAlgCl p := fun k =>
      if h : k < pb.dim then ((pb.basis.repr y ⟨k, h⟩ : K) : PadicAlgCl p) * π ^ k else 0
    refine ⟨c, ?_⟩
    have hsum := pb.basis.sum_repr y
    have hval := congrArg (fun z : IntermediateField.adjoin K ({π} : Set (PadicAlgCl p)) => (z : PadicAlgCl p)) hsum
    rw [AddSubmonoidClass.coe_finsetSum] at hval
    have hval_f : (y : PadicAlgCl p) = ∑ k ∈ Finset.range pb.dim, f k := by
      rw [← hval, ← Fin.sum_univ_eq_sum_range f pb.dim]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [f]
      rw [dif_pos i.isLt, Fin.eta, PowerBasis.coe_basis]
      change ((pb.basis.repr y i : K) : PadicAlgCl p) * ((pb.gen : _) : PadicAlgCl p) ^ (i : ℕ) = _
      rw [hpb_gen]
    have hrhs_f : ∑ i : Fin d₀, (c i : PadicAlgCl p) * π ^ (i : ℕ) = ∑ k ∈ Finset.range d₀, f k := by
      rw [← Fin.sum_univ_eq_sum_range f d₀]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [c, f]
      split_ifs <;> simp
    rw [hval_f, hrhs_f]
    refine Finset.sum_subset (Finset.range_mono hpb_dim_le) fun k _ hnot => ?_
    have hge : ¬ k < pb.dim := by simpa [Finset.mem_range] using hnot
    simp [f, hge]
  intro y hy_ne
  rcases hspan y with ⟨c, hc⟩
  let term : Fin d₀ → PadicAlgCl p := fun i => (c i : PadicAlgCl p) * π ^ (i : ℕ)
  have hterm_val : ∀ i : Fin d₀, c i ≠ 0 →
      ∃ z : ℤ, ‖term i‖ = (p : ℝ) ^ (((d₀ : ℤ) * z - (i : ℤ) : ℤ) / (d₀ : ℝ)) := by
    intro i hci
    rcases hK_vals (c i) hci with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    dsimp only [term]
    rw [norm_mul, norm_pow, hz, hπ_norm, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
      ← Real.rpow_add hp_pos]
    congr 1
    have hd₀_ne : (d₀ : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hd₀_ne]
    ring
  have hterm_inj : ∀ i j : Fin d₀, c i ≠ 0 → c j ≠ 0 → ‖term i‖ = ‖term j‖ → i = j := by
    intro i j hci hcj hnorm_eq
    rcases hterm_val i hci with ⟨zi, hzi⟩
    rcases hterm_val j hcj with ⟨zj, hzj⟩
    rw [hzi, hzj] at hnorm_eq
    have hexp := (Real.rpow_right_inj hp_pos hp_gt1.ne').mp hnorm_eq
    have hd₀_ne : (d₀ : ℝ) ≠ 0 := by positivity
    have hmul : (((d₀ : ℤ) * zi - (i : ℤ) : ℤ) : ℝ) = (((d₀ : ℤ) * zj - (j : ℤ) : ℤ) : ℝ) := by
      field_simp [hd₀_ne] at hexp; exact hexp
    have hint : (d₀ : ℤ) * zi - (i : ℤ) = (d₀ : ℤ) * zj - (j : ℤ) := by exact_mod_cast hmul
    have hdvd : (d₀ : ℤ) ∣ ((i : ℤ) - (j : ℤ)) := ⟨zi - zj, by linarith⟩
    have hi_lt : (i : ℕ) < d₀ := i.isLt
    have hj_lt : (j : ℕ) < d₀ := j.isLt
    rcases hdvd with ⟨k, hk⟩
    have hk0 : k = 0 := by
      by_contra hkne
      have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hkne
      have habs : |(i : ℤ) - (j : ℤ)| < (d₀ : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      have hge : (d₀ : ℤ) ≤ |(d₀ : ℤ) * k| := by
        rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ d₀)]
        nlinarith
      rw [← hk] at hge
      linarith
    rw [hk0, mul_zero] at hk
    exact Fin.ext (by omega)
  have hne_fin : (Finset.univ : Finset (Fin d₀)).Nonempty := ⟨⟨0, hd₀⟩, Finset.mem_univ _⟩
  obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ (fun i => ‖term i‖) hne_fin
  have hci0_ne : c i0 ≠ 0 := by
    intro h0
    have hzero : ‖term i0‖ = 0 := by simp [term, h0]
    have hall0 : ∀ i : Fin d₀, term i = 0 := fun i =>
      norm_eq_zero.mp (le_antisymm ((hi0_max i (Finset.mem_univ i)).trans_eq hzero) (norm_nonneg _))
    have hy0 : (y : PadicAlgCl p) = 0 := by
      rw [hc]; exact Finset.sum_eq_zero fun i _ => hall0 i
    exact hy_ne (Subtype.ext hy0)
  have hrest_lt : ‖∑ i ∈ Finset.univ.erase i0, term i‖ < ‖term i0‖ := by
    have hti0_pos : 0 < ‖term i0‖ := by
      rcases hterm_val i0 hci0_ne with ⟨z, hz⟩
      rw [hz]; exact Real.rpow_pos_of_pos hp_pos _
    by_cases he : (Finset.univ.erase i0).Nonempty
    · obtain ⟨j0, hj0, hj0_max⟩ := Finset.exists_max_image (Finset.univ.erase i0) (fun i => ‖term i‖) he
      have hlt_j0 : ‖term j0‖ < ‖term i0‖ := by
        apply lt_of_le_of_ne (hi0_max j0 (Finset.mem_univ j0))
        intro heq
        have hcj0 : c j0 ≠ 0 := by
          intro h0
          have hj0z : ‖term j0‖ = 0 := by simp [term, h0]
          linarith
        exact (Finset.ne_of_mem_erase hj0) (hterm_inj j0 i0 hcj0 hci0_ne heq)
      exact (norm_finset_sum_le_of_forall _ _ (norm_nonneg _) hj0_max).trans_lt hlt_j0
    · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty, norm_zero]
      exact hti0_pos
  have hy_norm : ‖(y : PadicAlgCl p)‖ = ‖term i0‖ := by
    rw [hc, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    exact norm_add_eq_left_of_lt hrest_lt
  rcases hterm_val i0 hci0_ne with ⟨z, hz⟩
  exact ⟨(d₀ : ℤ) * z - (i0 : ℤ), by rw [hy_norm, hz]⟩

end DegreeFormula

/-! ### Part 5: Explicit Unramified Extensions `K = ℚ_[p](α) ⊂ PadicAlgCl p` -/

section UnramifiedExt

variable (p : ℕ) [hp : Fact p.Prime]

/-- For every `r ≥ 1`, there exists a monic irreducible polynomial `gbar ∈ (ZMod p)[X]`
of degree `r`. -/
theorem exists_monic_irred_zmod {r : ℕ} (hr : 1 ≤ r) :
    ∃ gbar : (ZMod p)[X], gbar.Monic ∧ gbar.natDegree = r ∧ Irreducible gbar := by
  have : NeZero r := ⟨by omega⟩
  let F := GaloisField p r
  have hfin : Module.finrank (ZMod p) F = r := GaloisField.finrank p (by omega)
  have : FiniteDimensional (ZMod p) F := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨θ, hθ⟩ := IsCyclic.exists_generator (α := Fˣ)
  let gbar := minpoly (ZMod p) (θ : F)
  have hint : IsIntegral (ZMod p) (θ : F) := Algebra.IsIntegral.isIntegral _
  have hmon : gbar.Monic := minpoly.monic hint
  have hirr : Irreducible gbar := minpoly.irreducible hint
  have htop : IntermediateField.adjoin (ZMod p) {(θ : F)} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hx : x = 0
    · subst hx; exact zero_mem _
    · let ux : Fˣ := Units.mk0 x hx
      rcases Subgroup.mem_zpowers_iff.mp (hθ ux) with ⟨k, hk⟩
      have hθ_mem : (θ : F) ∈ IntermediateField.adjoin (ZMod p) {(θ : F)} :=
        IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
      have hpow_mem : (θ : F) ^ k ∈ IntermediateField.adjoin (ZMod p) {(θ : F)} :=
        zpow_mem hθ_mem k
      have heq : (θ : F) ^ k = x := by
        have := congrArg (fun u : Fˣ => (u : F)) hk
        simpa [ux, Units.val_zpow_eq_zpow_val] using this
      rwa [heq] at hpow_mem
  have hdeg : gbar.natDegree = r := by
    have h1 := IntermediateField.adjoin.finrank hint
    rw [htop] at h1
    have h2 : Module.finrank (ZMod p) (⊤ : IntermediateField (ZMod p) F) = Module.finrank (ZMod p) F :=
      LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
    dsimp only [gbar]
    omega
  exact ⟨gbar, hmon, hdeg, hirr⟩

/-- Lift a monic polynomial `gbar ∈ (ZMod p)[X]` of degree `r` to a monic `g ∈ ℤ_[p][X]`
of degree `r` reducing to `gbar` modulo `p`. -/
theorem exists_monic_lift_padicInt {r : ℕ} (gbar : (ZMod p)[X])
    (hm : gbar.Monic) (hd : gbar.natDegree = r) :
    ∃ g : ℤ_[p][X], g.Monic ∧ g.natDegree = r ∧ g.map PadicInt.toZMod = gbar := by
  let liftC : ZMod p → ℤ_[p] := fun a => (ZMod.val a : ℤ_[p])
  have hliftC : ∀ a : ZMod p, PadicInt.toZMod (liftC a) = a := by
    intro a; dsimp only [liftC]; rw [map_natCast, ZMod.natCast_zmod_val]
  let g : ℤ_[p][X] := X ^ r + ∑ i ∈ Finset.range r, C (liftC (gbar.coeff i)) * X ^ i
  have hsum_deg : (∑ i ∈ Finset.range r, C (liftC (gbar.coeff i)) * X ^ i).degree < (X ^ r : ℤ_[p][X]).degree := by
    rw [degree_X_pow]
    refine degree_finset_sum_lt _ _ fun i hi => ?_
    have hi_lt : i < r := Finset.mem_range.mp hi
    calc (C (liftC (gbar.coeff i)) * X ^ i).degree
        ≤ (C (liftC (gbar.coeff i))).degree + (X ^ i).degree := degree_mul_le _ _
      _ ≤ 0 + (i : WithBot ℕ) := add_le_add degree_C_le (by rw [degree_X_pow])
      _ = (i : WithBot ℕ) := zero_add _
      _ < (r : WithBot ℕ) := WithBot.coe_lt_coe.mpr hi_lt
  have hg_mon : g.Monic := (monic_X_pow r).add_of_left hsum_deg
  have hg_deg : g.natDegree = r := by
    rw [natDegree_add_eq_left_of_degree_lt hsum_deg, natDegree_X_pow]
  have hg_map : g.map PadicInt.toZMod = gbar := by
    ext k
    rw [coeff_map]
    dsimp only [g]
    rw [coeff_add, coeff_X_pow, coeff_finset_sum]
    simp_rw [coeff_C_mul_X_pow]
    by_cases hkr : k < r
    · have hne : k ≠ r := by omega
      rw [if_neg hne, zero_add, Finset.sum_eq_single k]
      · simp [hliftC]
      · intro i _ hik; simp [hik.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr hkr) hnot
    · have hsum0 : ∑ i ∈ Finset.range r, (if k = i then liftC (gbar.coeff i) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have : k ≠ i := by have := Finset.mem_range.mp hi; omega
        simp [this]
      rw [hsum0, add_zero]
      by_cases hkeq : k = r
      · subst hkeq
        simp only [↓reduceIte, map_one]
        rw [← hd]; exact hm.leadingCoeff.symm
      · rw [if_neg hkeq, map_zero]
        exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
  exact ⟨g, hg_mon, hg_deg, hg_map⟩

/-- **Sup-norm formula for `ℚ_[p](α)`** where `α : PadicAlgCl p` is a root of a monic lift
`g ∈ ℤ_[p][X]` of an irreducible polynomial `gbar ∈ (ZMod p)[X]` of degree `r ≥ 1`. -/
theorem norm_unramified_lincomb {r : ℕ} (hr : 1 ≤ r)
    {gbar : (ZMod p)[X]} (_hgbar_m : gbar.Monic) (hgbar_d : gbar.natDegree = r)
    (hgbar_irr : Irreducible gbar)
    {g : ℤ_[p][X]} (hg_m : g.Monic) (hg_d : g.natDegree = r) (hg_map : g.map PadicInt.toZMod = gbar)
    {α : PadicAlgCl p} (hα : aeval α (g.map (algebraMap ℤ_[p] ℚ_[p])) = 0) :
    ‖α‖ ≤ 1 ∧
    (∀ c : Fin r → ℚ_[p],
      ‖∑ i : Fin r, ((c i : PadicAlgCl p) * α ^ (i : ℕ))‖ =
        Finset.sup' Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun i => ‖c i‖)) := by
  have hα_le1 : ‖α‖ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hα_pos : 0 < ‖α‖ := by linarith
    have hev : α ^ r + ∑ i ∈ Finset.range r, (((g.coeff i : ℚ_[p]) : PadicAlgCl p) * α ^ i) = 0 := by
      have h1 : aeval α (g.map (algebraMap ℤ_[p] ℚ_[p])) =
          ∑ i ∈ Finset.range (r + 1), (((g.coeff i : ℚ_[p]) : PadicAlgCl p) * α ^ i) := by
        rw [aeval_eq_sum_range, hg_m.natDegree_map (algebraMap ℤ_[p] ℚ_[p]), hg_d]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, coeff_map]; rfl
      rw [h1, Finset.sum_range_succ] at hα
      have hlead : g.coeff r = 1 := by rw [← hg_d]; exact hg_m.leadingCoeff
      have hlead_val : (((g.coeff r : ℚ_[p]) : PadicAlgCl p)) = 1 := by
        rw [hlead]; simp
      rw [hlead_val, one_mul, add_comm] at hα
      exact hα
    have hlow_lt : ‖∑ i ∈ Finset.range r, (((g.coeff i : ℚ_[p]) : PadicAlgCl p) * α ^ i)‖ < ‖α‖ ^ r := by
      have hterm : ∀ i ∈ Finset.range r,
          ‖(((g.coeff i : ℚ_[p]) : PadicAlgCl p) * α ^ i)‖ ≤ ‖α‖ ^ (r - 1) := by
        intro i hi
        have hilt : i ≤ r - 1 := by have := Finset.mem_range.mp hi; omega
        rw [norm_mul, PadicAlgCl.norm_extends, norm_pow]
        have hc_le1 : ‖(g.coeff i : ℚ_[p])‖ ≤ 1 := PadicInt.norm_le_one _
        have hpow_le : ‖α‖ ^ i ≤ ‖α‖ ^ (r - 1) := pow_le_pow_right₀ hgt.le hilt
        exact (mul_le_of_le_one_left (pow_nonneg hα_pos.le i) hc_le1).trans hpow_le
      have hsum_le := norm_finset_sum_le_of_forall _ _ (pow_nonneg hα_pos.le (r - 1)) hterm
      have hstrict : ‖α‖ ^ (r - 1) < ‖α‖ ^ r := by
        have h1 : ‖α‖ ^ (r - 1) * 1 < ‖α‖ ^ (r - 1) * ‖α‖ :=
          mul_lt_mul_of_pos_left hgt (pow_pos hα_pos (r - 1))
        rw [mul_one, ← pow_succ, Nat.sub_add_cancel hr] at h1
        exact h1
      exact hsum_le.trans_lt hstrict
    have hnorm0 : ‖α ^ r + ∑ i ∈ Finset.range r, (((g.coeff i : ℚ_[p]) : PadicAlgCl p) * α ^ i)‖ = ‖α‖ ^ r := by
      rw [norm_add_eq_left_of_lt (by rwa [norm_pow]), norm_pow]
    rw [hev, norm_zero] at hnorm0
    exact (pow_pos hα_pos r).ne hnorm0
  refine ⟨hα_le1, ?_⟩
  have hunit_case : ∀ c : Fin r → ℤ_[p], (∃ i0 : Fin r, ‖c i0‖ = 1) →
      ‖∑ i : Fin r, (((c i : ℚ_[p]) : PadicAlgCl p) * α ^ (i : ℕ))‖ = 1 := by
    intro c ⟨i0, hi0⟩
    let h : ℤ_[p][X] := ∑ i : Fin r, C (c i) * X ^ (i : ℕ)
    let hbar : (ZMod p)[X] := h.map PadicInt.toZMod
    have hbar_ne : hbar ≠ 0 := by
      intro h0
      have hcoeff : hbar.coeff (i0 : ℕ) = 0 := by rw [h0, coeff_zero]
      have hcoeff_val : hbar.coeff (i0 : ℕ) = PadicInt.toZMod (c i0) := by
        dsimp only [hbar, h]
        rw [coeff_map, coeff_finset_sum]
        simp_rw [coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single i0]
        · simp
        · intro j _ hne; simp [Fin.val_ne_iff.mpr hne.symm]
        · intro hnot; exact absurd (Finset.mem_univ i0) hnot
      rw [hcoeff_val] at hcoeff
      have hdvd : (p : ℤ_[p]) ∣ c i0 := by
        rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
          RingHom.mem_ker]
        exact hcoeff
      have hlt : ‖c i0‖ < 1 := (PadicInt.norm_lt_one_iff_dvd _).mpr hdvd
      linarith
    have hbar_deg : hbar.natDegree < r := by
      have hle : h.natDegree < r := by
        by_cases hh0 : h = 0
        · rw [hh0, natDegree_zero]; omega
        · have hdeg_lt : h.degree < (r : WithBot ℕ) := by
            refine degree_finset_sum_lt _ _ fun i _ => ?_
            calc (C (c i) * X ^ (i : ℕ)).degree
                ≤ (C (c i)).degree + (X ^ (i : ℕ)).degree := degree_mul_le _ _
              _ ≤ 0 + ((i : ℕ) : WithBot ℕ) := add_le_add degree_C_le (by rw [degree_X_pow])
              _ = ((i : ℕ) : WithBot ℕ) := zero_add _
              _ < (r : WithBot ℕ) := WithBot.coe_lt_coe.mpr i.isLt
          rw [degree_eq_natDegree hh0] at hdeg_lt
          exact WithBot.coe_lt_coe.mp hdeg_lt
      exact (natDegree_map_le (f := PadicInt.toZMod) (p := h)).trans_lt hle
    have hcop : IsCoprime hbar gbar := by
      apply (hgbar_irr.coprime_iff_not_dvd.mpr ?_).symm
      intro hdvd
      have hle := natDegree_le_of_dvd hdvd hbar_ne
      omega
    rcases hcop with ⟨ubar, vbar, huv⟩
    let liftPoly : (ZMod p)[X] → ℤ_[p][X] := fun q =>
      ∑ j ∈ Finset.range (q.natDegree + 1), C ((ZMod.val (q.coeff j) : ℤ_[p])) * X ^ j
    have hlift_map : ∀ q : (ZMod p)[X], (liftPoly q).map PadicInt.toZMod = q := by
      intro q
      ext k
      rw [coeff_map]
      dsimp only [liftPoly]
      rw [coeff_finset_sum]
      simp_rw [coeff_C_mul_X_pow]
      by_cases hk : k < q.natDegree + 1
      · rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hne; simp [hne.symm]
        · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
      · have h0 : ∑ j ∈ Finset.range (q.natDegree + 1),
            (if k = j then (ZMod.val (q.coeff j) : ℤ_[p]) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro j hj
          have : k ≠ j := by have := Finset.mem_range.mp hj; omega
          simp [this]
        rw [h0, map_zero]
        exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
    let u : ℤ_[p][X] := liftPoly ubar
    let v : ℤ_[p][X] := liftPoly vbar
    let w : ℤ_[p][X] := u * h + v * g - 1
    have hw_mod : w.map PadicInt.toZMod = 0 := by
      dsimp only [w]
      rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.map_one, hlift_map ubar, hlift_map vbar, hg_map]
      change ubar * hbar + vbar * gbar - 1 = 0
      rw [huv, sub_self]
    have heval_le1 : ∀ q : ℤ_[p][X], ‖aeval α (q.map (algebraMap ℤ_[p] ℚ_[p]))‖ ≤ 1 := by
      intro q
      rw [aeval_eq_sum_range]
      refine norm_finset_sum_le_of_forall _ _ zero_le_one fun j _ => ?_
      rw [Algebra.smul_def, norm_mul, coeff_map]
      change ‖((q.coeff j : ℚ_[p]) : PadicAlgCl p)‖ * ‖α ^ j‖ ≤ 1
      rw [PadicAlgCl.norm_extends, norm_pow]
      exact mul_le_one₀ (PadicInt.norm_le_one _) (pow_nonneg (norm_nonneg α) j)
        (pow_le_one₀ (norm_nonneg α) hα_le1)
    have hw_lt1 : ‖aeval α (w.map (algebraMap ℤ_[p] ℚ_[p]))‖ < 1 := by
      rw [aeval_eq_sum_range]
      have hterm : ∀ j ∈ Finset.range ((w.map (algebraMap ℤ_[p] ℚ_[p])).natDegree + 1),
          ‖(w.map (algebraMap ℤ_[p] ℚ_[p])).coeff j • α ^ j‖ ≤ (p : ℝ)⁻¹ := by
        intro j _
        rw [Algebra.smul_def, norm_mul, coeff_map]
        change ‖((w.coeff j : ℚ_[p]) : PadicAlgCl p)‖ * ‖α ^ j‖ ≤ (p : ℝ)⁻¹
        rw [PadicAlgCl.norm_extends, norm_pow]
        have h0 : PadicInt.toZMod (w.coeff j) = 0 := by
          have := congrArg (fun P => P.coeff j) hw_mod
          simpa [coeff_map] using this
        have hdvd : (p : ℤ_[p]) ∣ w.coeff j := by
          rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
            RingHom.mem_ker]
          exact h0
        rcases hdvd with ⟨q0, hq0⟩
        have hwc : ‖(w.coeff j : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
          have : ‖w.coeff j‖ ≤ (p : ℝ)⁻¹ := by
            rw [hq0, norm_mul, PadicInt.norm_p]
            exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one q0)
          exact this
        exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg α) hα_le1)).trans hwc
      have hpinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
      exact (norm_finset_sum_le_of_forall _ _ (by positivity) hterm).trans_lt hpinv_lt1
    have hprod_eq : aeval α (u.map (algebraMap ℤ_[p] ℚ_[p])) * aeval α (h.map (algebraMap ℤ_[p] ℚ_[p])) =
        1 + aeval α (w.map (algebraMap ℤ_[p] ℚ_[p])) := by
      have hw_def : u * h + v * g = 1 + w := by dsimp only [w]; ring
      have hmap := congrArg (fun q : ℤ_[p][X] => aeval α (q.map (algebraMap ℤ_[p] ℚ_[p]))) hw_def
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, map_add, map_mul,
        map_one, hα, mul_zero, add_zero] at hmap
      exact hmap
    have hnorm_prod : ‖aeval α (u.map (algebraMap ℤ_[p] ℚ_[p]))‖ *
        ‖aeval α (h.map (algebraMap ℤ_[p] ℚ_[p]))‖ = 1 := by
      rw [← norm_mul, hprod_eq, norm_add_eq_left_of_lt (by simpa using hw_lt1), norm_one]
    have hh_le1 : ‖aeval α (h.map (algebraMap ℤ_[p] ℚ_[p]))‖ ≤ 1 := heval_le1 h
    have hu_le1 : ‖aeval α (u.map (algebraMap ℤ_[p] ℚ_[p]))‖ ≤ 1 := heval_le1 u
    have hh_eq1 : ‖aeval α (h.map (algebraMap ℤ_[p] ℚ_[p]))‖ = 1 := by
      nlinarith [norm_nonneg (aeval α (u.map (algebraMap ℤ_[p] ℚ_[p]))),
        norm_nonneg (aeval α (h.map (algebraMap ℤ_[p] ℚ_[p])))]
    have hh_sum : aeval α (h.map (algebraMap ℤ_[p] ℚ_[p])) =
        ∑ i : Fin r, (((c i : ℚ_[p]) : PadicAlgCl p) * α ^ (i : ℕ)) := by
      dsimp only [h]
      rw [Polynomial.map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    rwa [← hh_sum]
  intro c
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ (fun i => ‖c i‖) hne
  have hsup_eq : Finset.sup' Finset.univ hne (fun i => ‖c i‖) = ‖c i0‖ := by
    apply le_antisymm
    · exact Finset.sup'_le hne _ fun i hi => hi0_max i hi
    · exact Finset.le_sup' (fun i => ‖c i‖) (Finset.mem_univ i0)
  rw [hsup_eq]
  by_cases hc0 : c i0 = 0
  · have hall0 : ∀ i : Fin r, c i = 0 := fun i =>
      norm_eq_zero.mp (le_antisymm ((hi0_max i (Finset.mem_univ i)).trans_eq (by rw [hc0, norm_zero])) (norm_nonneg _))
    simp [hall0]
  · let c' : Fin r → ℤ_[p] := fun i =>
      ⟨c i * (c i0)⁻¹, by
        rw [norm_mul, norm_inv, mul_inv_le_iff₀ (norm_pos_iff.mpr hc0), one_mul]
        exact hi0_max i (Finset.mem_univ i)⟩
    have hc'i0 : ‖c' i0‖ = 1 := by
      change ‖c i0 * (c i0)⁻¹‖ = 1
      rw [mul_inv_cancel₀ hc0, norm_one]
    have hscaled : ∑ i : Fin r, ((c i : PadicAlgCl p) * α ^ (i : ℕ)) =
        (c i0 : PadicAlgCl p) * ∑ i : Fin r, (((c' i : ℚ_[p]) : PadicAlgCl p) * α ^ (i : ℕ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hci : (c i : PadicAlgCl p) = (c i0 : PadicAlgCl p) * ((c' i : ℚ_[p]) : PadicAlgCl p) := by
        have hq : c i = c i0 * (c' i : ℚ_[p]) := by
          change c i = c i0 * (c i * (c i0)⁻¹)
          field_simp [hc0]
        simpa [map_mul] using congrArg (algebraMap ℚ_[p] (PadicAlgCl p)) hq
      rw [hci, mul_assoc]
    rw [hscaled, norm_mul, PadicAlgCl.norm_extends, hunit_case c' ⟨i0, hc'i0⟩, mul_one]

/-- Complete package of an unramified extension `K = ℚ_[p](α) ⊂ PadicAlgCl p` of degree `r ≥ 1`. -/
structure UnramifiedData (r : ℕ) where
  hr : 1 ≤ r
  gbar : (ZMod p)[X]
  hgbar_m : gbar.Monic
  hgbar_d : gbar.natDegree = r
  hgbar_irr : Irreducible gbar
  g : ℤ_[p][X]
  hg_m : g.Monic
  hg_d : g.natDegree = r
  hg_map : g.map PadicInt.toZMod = gbar
  α : PadicAlgCl p
  hα : aeval α (g.map (algebraMap ℤ_[p] ℚ_[p])) = 0

/-- Construct `UnramifiedData p r` for every `r ≥ 1`. -/
noncomputable def mkUnramifiedData {r : ℕ} (hr : 1 ≤ r) : UnramifiedData p r := by
  let h1 := exists_monic_irred_zmod p hr
  let gbar := Classical.choose h1
  have hgbar := Classical.choose_spec h1
  let h2 := exists_monic_lift_padicInt p gbar hgbar.1 hgbar.2.1
  let g := Classical.choose h2
  have hg := Classical.choose_spec h2
  let gA : (PadicAlgCl p)[X] := (g.map (algebraMap ℤ_[p] ℚ_[p])).map (algebraMap ℚ_[p] (PadicAlgCl p))
  have hdeg_pos : 0 < gA.degree := by
    have hgAm : gA.Monic := (hg.1.map _).map _
    rw [degree_eq_natDegree hgAm.ne_zero, (hg.1.map _).natDegree_map _, hg.1.natDegree_map _, hg.2.1]
    exact_mod_cast (by omega : 0 < r)
  have hroot := IsAlgClosed.exists_root gA (ne_of_gt hdeg_pos)
  exact ⟨hr, gbar, hgbar.1, hgbar.2.1, hgbar.2.2, g, hg.1, hg.2.1, hg.2.2,
    Classical.choose hroot, by
      have hr0 := Classical.choose_spec hroot
      simpa [gA, IsRoot.def, aeval_def, eval_map] using hr0⟩

namespace UnramifiedData

variable {p : ℕ} [hp : Fact p.Prime] {r : ℕ} (U : UnramifiedData p r)

/-- The intermediate field `K = ℚ_[p](α) ⊂ PadicAlgCl p`. -/
noncomputable def K : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  IntermediateField.adjoin ℚ_[p] {U.α}

lemma α_isIntegral : IsIntegral ℚ_[p] U.α :=
  ⟨U.g.map (algebraMap ℤ_[p] ℚ_[p]), U.hg_m.map _, U.hα⟩

lemma norm_α_le_one : ‖U.α‖ ≤ 1 :=
  (norm_unramified_lincomb p U.hr U.hgbar_m U.hgbar_d U.hgbar_irr U.hg_m U.hg_d U.hg_map U.hα).1

lemma norm_lincomb (c : Fin r → ℚ_[p]) :
    ‖∑ i : Fin r, ((c i : PadicAlgCl p) * U.α ^ (i : ℕ))‖ =
      Finset.sup' Finset.univ ⟨⟨0, U.hr⟩, Finset.mem_univ _⟩ (fun i => ‖c i‖) :=
  (norm_unramified_lincomb p U.hr U.hgbar_m U.hgbar_d U.hgbar_irr U.hg_m U.hg_d U.hg_map U.hα).2 c

lemma minpoly_α : minpoly ℚ_[p] U.α = U.g.map (algebraMap ℤ_[p] ℚ_[p]) := by
  have hdvd : minpoly ℚ_[p] U.α ∣ U.g.map (algebraMap ℤ_[p] ℚ_[p]) := minpoly.dvd ℚ_[p] U.α U.hα
  have hdeg_ge : r ≤ (minpoly ℚ_[p] U.α).natDegree := by
    by_contra hlt
    push Not at hlt
    let mp := minpoly ℚ_[p] U.α
    let c : Fin r → ℚ_[p] := fun i => mp.coeff (i : ℕ)
    have hsum0 : ∑ i : Fin r, ((c i : PadicAlgCl p) * U.α ^ (i : ℕ)) = 0 := by
      have h1 : aeval U.α mp = 0 := minpoly.aeval ℚ_[p] U.α
      rw [aeval_eq_sum_range' hlt, ← Fin.sum_univ_eq_sum_range] at h1
      refine Eq.trans ?_ h1
      refine Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def]
    have hsup0 : Finset.sup' Finset.univ ⟨⟨0, U.hr⟩, Finset.mem_univ _⟩ (fun i => ‖c i‖) = 0 := by
      rw [← U.norm_lincomb c, hsum0, norm_zero]
    have hlead0 : ‖c ⟨mp.natDegree, hlt⟩‖ = 0 := by
      have hle : ‖c ⟨mp.natDegree, hlt⟩‖ ≤ 0 := by
        rw [← hsup0]
        exact Finset.le_sup' (fun i => ‖c i‖) (Finset.mem_univ _)
      exact le_antisymm hle (norm_nonneg _)
    have hlead1 : c ⟨mp.natDegree, hlt⟩ = 1 := (minpoly.monic U.α_isIntegral).leadingCoeff
    rw [hlead1, norm_one] at hlead0
    norm_num at hlead0
  rcases hdvd with ⟨q, hq⟩
  have hgQ_m : (U.g.map (algebraMap ℤ_[p] ℚ_[p])).Monic := U.hg_m.map _
  have hmp_m : (minpoly ℚ_[p] U.α).Monic := minpoly.monic U.α_isIntegral
  have hq_ne : q ≠ 0 := fun h0 => hgQ_m.ne_zero (by rw [hq, h0, mul_zero])
  have hdeg_add : (U.g.map (algebraMap ℤ_[p] ℚ_[p])).natDegree =
      (minpoly ℚ_[p] U.α).natDegree + q.natDegree := by
    rw [hq, natDegree_mul hmp_m.ne_zero hq_ne]
  have hq_deg0 : q.natDegree = 0 := by
    have hgQ_d : (U.g.map (algebraMap ℤ_[p] ℚ_[p])).natDegree = r := by
      rw [U.hg_m.natDegree_map _, U.hg_d]
    omega
  have hq_lead : q.leadingCoeff = 1 := by
    have h1 : (U.g.map (algebraMap ℤ_[p] ℚ_[p])).leadingCoeff =
        (minpoly ℚ_[p] U.α).leadingCoeff * q.leadingCoeff := by
      rw [hq, leadingCoeff_mul]
    rw [hgQ_m.leadingCoeff, hmp_m.leadingCoeff, one_mul] at h1
    exact h1.symm
  have hq_eq1 : q = 1 := by
    have hc0 : q.coeff 0 = 1 := by
      rw [← hq_deg0]; exact hq_lead
    rw [eq_C_of_natDegree_eq_zero hq_deg0, hc0, map_one]
  rw [hq, hq_eq1, mul_one]

instance finiteDimensional_K : FiniteDimensional ℚ_[p] U.K :=
  IntermediateField.adjoin.finiteDimensional U.α_isIntegral

lemma exists_unique_coords (x : U.K) :
    ∃! c : Fin r → ℚ_[p], (x : PadicAlgCl p) = ∑ i : Fin r, ((c i : PadicAlgCl p) * U.α ^ (i : ℕ)) := by
  let pb := IntermediateField.adjoin.powerBasis U.α_isIntegral
  have hpb_dim : pb.dim = r := by
    rw [IntermediateField.adjoin.powerBasis_dim U.α_isIntegral, U.minpoly_α,
      U.hg_m.natDegree_map _, U.hg_d]
  have hpb_gen : ((pb.gen : U.K) : PadicAlgCl p) = U.α := by
    rw [IntermediateField.adjoin.powerBasis_gen U.α_isIntegral]
    rfl
  let c : Fin r → ℚ_[p] := fun i => pb.basis.repr x (Fin.cast hpb_dim.symm i)
  have heq : (x : PadicAlgCl p) = ∑ i : Fin r, ((c i : PadicAlgCl p) * U.α ^ (i : ℕ)) := by
    have hsum := pb.basis.sum_repr x
    have hval := congrArg (fun z : U.K => (z : PadicAlgCl p)) hsum
    rw [AddSubmonoidClass.coe_finsetSum] at hval
    rw [← hval]
    let e : Fin r ≃ Fin pb.dim := finCongr hpb_dim.symm
    symm
    refine Fintype.sum_equiv e _ _ fun i => ?_
    rw [PowerBasis.coe_basis]
    dsimp only
    rw [Algebra.smul_def, MulMemClass.coe_mul, SubmonoidClass.coe_pow, hpb_gen]
    rfl
  refine ⟨c, heq, fun c' hc' => ?_⟩
  ext i
  have hdiff0 : ∑ j : Fin r, ((((c' j - c j) : ℚ_[p]) : PadicAlgCl p) * U.α ^ (j : ℕ)) = 0 := by
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← hc', ← heq, sub_self]
  have hsup0 : Finset.sup' Finset.univ ⟨⟨0, U.hr⟩, Finset.mem_univ _⟩ (fun j => ‖c' j - c j‖) = 0 := by
    rw [← U.norm_lincomb, hdiff0, norm_zero]
  have hle : ‖c' i - c i‖ ≤ 0 := by
    rw [← hsup0]; exact Finset.le_sup' (fun j => ‖c' j - c j‖) (Finset.mem_univ i)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))

noncomputable def coords (x : U.K) : Fin r → ℚ_[p] :=
  Classical.choose (U.exists_unique_coords x)

lemma coords_spec (x : U.K) :
    (x : PadicAlgCl p) = ∑ i : Fin r, ((U.coords x i : PadicAlgCl p) * U.α ^ (i : ℕ)) :=
  (Classical.choose_spec (U.exists_unique_coords x)).1

lemma coords_unique (x : U.K) {c : Fin r → ℚ_[p]}
    (hc : (x : PadicAlgCl p) = ∑ i : Fin r, ((c i : PadicAlgCl p) * U.α ^ (i : ℕ))) :
    c = U.coords x :=
  (Classical.choose_spec (U.exists_unique_coords x)).2 c hc

lemma norm_K_eq_sup_coords (x : U.K) :
    ‖(x : PadicAlgCl p)‖ =
      Finset.sup' Finset.univ ⟨⟨0, U.hr⟩, Finset.mem_univ _⟩ (fun i => ‖U.coords x i‖) := by
  rw [U.coords_spec x, U.norm_lincomb]

/-- Value group of `U.K` is `p^ℤ` (perfectly unramified!). -/
theorem norm_K_mem_zpow (x : U.K) (hx : x ≠ 0) :
    ∃ z : ℤ, ‖(x : PadicAlgCl p)‖ = (p : ℝ) ^ (z : ℝ) := by
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, U.hr⟩, Finset.mem_univ _⟩
  obtain ⟨i0, _, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => ‖U.coords x i‖) hne
  have hnorm : ‖(x : PadicAlgCl p)‖ = ‖U.coords x i0‖ := by
    rw [U.norm_K_eq_sup_coords x]
    exact le_antisymm (Finset.sup'_le hne _ fun i hi => hi0 i hi)
      (Finset.le_sup' (fun i => ‖U.coords x i‖) (Finset.mem_univ i0))
  have hc0 : U.coords x i0 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    exact hx (Subtype.ext (norm_eq_zero.mp hnorm))
  refine ⟨-(Padic.valuation (U.coords x i0)), ?_⟩
  rw [hnorm, Padic.norm_eq_zpow_neg_valuation hc0, Real.rpow_intCast]

/-- Ring of integers `𝒪_K = {x ∈ K | ‖x‖ ≤ 1}`. -/
noncomputable def OK : Subring U.K where
  carrier := {x : U.K | ‖(x : PadicAlgCl p)‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    change ‖(a : PadicAlgCl p) * (b : PadicAlgCl p)‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by change ‖(1 : PadicAlgCl p)‖ ≤ 1; simp
  add_mem' {a b} ha hb := by
    change ‖(a : PadicAlgCl p) + (b : PadicAlgCl p)‖ ≤ 1
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by change ‖(0 : PadicAlgCl p)‖ ≤ 1; simp
  neg_mem' {a} ha := by
    change ‖-(a : PadicAlgCl p)‖ ≤ 1
    rwa [norm_neg]

/-- Canonical ring homomorphism `𝒪_K →+* PadicAlgCl p`. -/
noncomputable def okVal : U.OK →+* PadicAlgCl p :=
  (IntermediateField.val U.K).toRingHom.comp U.OK.subtype

lemma okVal_injective : Function.Injective U.okVal :=
  (IntermediateField.val U.K).injective.comp Subtype.val_injective

lemma okVal_apply (x : U.OK) : U.okVal x = ((x : U.K) : PadicAlgCl p) := rfl

lemma okVal_norm_le_one (x : U.OK) : ‖U.okVal x‖ ≤ 1 := x.2

/-- Canonical `ℤ_[p] →+* 𝒪_K` ring homomorphism. -/
noncomputable def padicIntToOK : ℤ_[p] →+* U.OK where
  toFun z := ⟨algebraMap ℚ_[p] U.K (z : ℚ_[p]), by
    change ‖((z : ℚ_[p]) : PadicAlgCl p)‖ ≤ 1
    rw [PadicAlgCl.norm_extends]
    exact PadicInt.norm_le_one z⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

lemma okVal_padicIntToOK (z : ℤ_[p]) : U.okVal (U.padicIntToOK z) = ((z : ℚ_[p]) : PadicAlgCl p) := rfl

lemma okVal_p_norm : ‖U.okVal (p : U.OK)‖ = (p : ℝ)⁻¹ := by
  rw [map_natCast, show (p : PadicAlgCl p) = ((p : ℚ_[p]) : PadicAlgCl p) by simp,
    PadicAlgCl.norm_extends, Padic.norm_p]

lemma OK_norm_lt_one_iff_p_dvd (x : U.OK) : ‖U.okVal x‖ < 1 ↔ (p : U.OK) ∣ x := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  constructor
  · intro hlt
    by_cases hx0 : (x : U.K) = 0
    · refine ⟨0, Subtype.ext (by simp [hx0])⟩
    · rcases U.norm_K_mem_zpow x hx0 with ⟨z, hz⟩
      have hz_neg : z ≤ -1 := by
        by_contra hge
        have hz0 : (0 : ℤ) ≤ z := by omega
        have h1 : (1 : ℝ) ≤ (p : ℝ) ^ (z : ℝ) := by
          rw [Real.rpow_intCast]; exact one_le_zpow₀ hp_gt1.le hz0
        rw [U.okVal_apply] at hlt
        linarith
      have hdiv_le1 : ‖(((x : U.K) / (p : U.K)) : PadicAlgCl p)‖ ≤ 1 := by
        rw [norm_div, hz, show ((p : U.K) : PadicAlgCl p) = U.okVal (p : U.OK) by simp [okVal],
          U.okVal_p_norm, div_inv_eq_mul, Real.rpow_intCast, ← zpow_add_one₀ hp_pos.ne']
        exact zpow_le_one_of_nonpos₀ hp_gt1.le (by omega)
      refine ⟨⟨(x : U.K) / (p : U.K), hdiv_le1⟩, Subtype.ext ?_⟩
      change (x : U.K) = (p : U.K) * ((x : U.K) / (p : U.K))
      have hpK_ne : (p : U.K) ≠ 0 := by
        intro h0
        have := congrArg (fun y : U.K => ‖(y : PadicAlgCl p)‖) h0
        have hpn : ‖((p : U.K) : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := U.okVal_p_norm
        rw [hpn, ZeroMemClass.coe_zero, norm_zero] at this
        exact hp_pos.ne' (inv_eq_zero.mp this)
      exact (mul_div_cancel₀ _ hpK_ne).symm
  · rintro ⟨q, rfl⟩
    rw [map_mul, norm_mul, U.okVal_p_norm]
    have hq1 : ‖U.okVal q‖ ≤ 1 := q.2
    have hpinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
    have hpinv_nn : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
    nlinarith [norm_nonneg (U.okVal q)]

lemma OK_isUnit_iff (x : U.OK) : IsUnit x ↔ ‖U.okVal x‖ = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : ‖U.okVal (u : U.OK)‖ ≤ 1 := u.1.2
    have h2 : ‖U.okVal (u⁻¹ : U.OKˣ)‖ ≤ 1 := u.2.2
    have hmul : ‖U.okVal (u : U.OK)‖ * ‖U.okVal (u⁻¹ : U.OKˣ)‖ = 1 := by
      rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
    nlinarith [norm_nonneg (U.okVal (u : U.OK)), norm_nonneg (U.okVal (u⁻¹ : U.OKˣ))]
  · intro h1
    have hx_ne : (x : U.K) ≠ 0 := fun h0 => by
      have : U.okVal x = 0 := by rw [U.okVal_apply, h0]; rfl
      rw [this, norm_zero] at h1; norm_num at h1
    have hinv_le1 : ‖(((x : U.K)⁻¹ : U.K) : PadicAlgCl p)‖ ≤ 1 := by
      change ‖(U.okVal x)⁻¹‖ ≤ 1
      rw [norm_inv, h1, inv_one]
    refine ⟨⟨x, ⟨(x : U.K)⁻¹, hinv_le1⟩,
      Subtype.ext (mul_inv_cancel₀ hx_ne), Subtype.ext (inv_mul_cancel₀ hx_ne)⟩, rfl⟩

instance OK_isLocalRing : IsLocalRing U.OK :=
  IsLocalRing.of_nonunits_add fun {a b} ha hb => by
    simp only [mem_nonunits_iff, U.OK_isUnit_iff] at ha hb ⊢
    have ha_lt : ‖U.okVal a‖ < 1 := lt_of_le_of_ne a.2 ha
    have hb_lt : ‖U.okVal b‖ < 1 := lt_of_le_of_ne b.2 hb
    have hsum_lt : ‖U.okVal (a + b)‖ < 1 := by
      rw [map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha_lt hb_lt)
    exact ne_of_lt hsum_lt

lemma OK_maximalIdeal_eq_span_p :
    IsLocalRing.maximalIdeal U.OK = Ideal.span {(p : U.OK)} := by
  ext x
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, U.OK_isUnit_iff, Ideal.mem_span_singleton,
    ← U.OK_norm_lt_one_iff_p_dvd]
  exact ⟨fun hne => lt_of_le_of_ne x.2 hne, fun hlt => ne_of_lt hlt⟩

lemma OK_mem_span_p_pow_iff (x : U.OK) (n : ℕ) :
    x ∈ Ideal.span {(p : U.OK) ^ n} ↔ ‖U.okVal x‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hpn_norm : ‖U.okVal ((p : U.OK) ^ n)‖ = (p : ℝ) ^ (-(n : ℤ)) := by
    rw [map_pow, norm_pow, U.okVal_p_norm, inv_pow, zpow_neg, zpow_natCast]
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨q, rfl⟩
    rw [map_mul, norm_mul, hpn_norm]
    exact mul_le_of_le_one_right (zpow_nonneg hp_pos.le _) q.2
  · intro hle
    have hpn_ne : (p : U.K) ^ n ≠ 0 := by
      intro h0
      have hval0 : U.okVal ((p : U.OK) ^ n) = 0 := by
        rw [U.okVal_apply]
        change (((p : U.K) ^ n : U.K) : PadicAlgCl p) = 0
        rw [h0]; rfl
      rw [hval0, norm_zero] at hpn_norm
      exact (zpow_pos hp_pos _).ne hpn_norm
    have hq_le1 : ‖(((x : U.K) / (p : U.K) ^ n) : PadicAlgCl p)‖ ≤ 1 := by
      change ‖U.okVal x / U.okVal ((p : U.OK) ^ n)‖ ≤ 1
      rw [norm_div, hpn_norm]
      exact (div_le_one (zpow_pos hp_pos _)).mpr hle
    refine ⟨⟨(x : U.K) / (p : U.K) ^ n, hq_le1⟩, Subtype.ext ?_⟩
    change (x : U.K) = (p : U.K) ^ n * ((x : U.K) / (p : U.K) ^ n)
    exact (mul_div_cancel₀ _ hpn_ne).symm

lemma OK_smodEq_iff (a b : U.OK) (n : ℕ) :
    a ≡ b [SMOD (IsLocalRing.maximalIdeal U.OK ^ n • (⊤ : Submodule U.OK U.OK))] ↔
      ‖U.okVal (a - b)‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  rw [SModEq.sub_mem, ← Ideal.one_eq_top, smul_eq_mul, mul_one,
    U.OK_maximalIdeal_eq_span_p, Ideal.span_singleton_pow, U.OK_mem_span_p_pow_iff]

/-- `𝒪_K` is `(p)`-adically complete (both Hausdorff and precomplete). -/
instance OK_isAdicComplete : IsAdicComplete (IsLocalRing.maximalIdeal U.OK) U.OK where
  haus' x hx := by
    apply U.okVal_injective
    rw [map_zero]
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    by_contra hpos
    push Not at hpos
    obtain ⟨n, hn⟩ := exists_prime_zpow_neg_lt p hpos
    have hle : ‖U.okVal x‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
      have h := (U.OK_smodEq_iff x 0 n).mp (hx n)
      simpa using h
    linarith
  prec' f hf := by
    have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    have hf' : ∀ {m n : ℕ}, m ≤ n → ‖U.okVal (f m - f n)‖ ≤ (p : ℝ) ^ (-(m : ℤ)) :=
      fun hmn => (U.OK_smodEq_iff (f _) (f _) _).mp (hf hmn)
    have hcoord_le1 : ∀ n (i : Fin r), ‖U.coords (f n : U.K) i‖ ≤ 1 := fun n i =>
      (Finset.le_sup' (fun j => ‖U.coords (f n : U.K) j‖) (Finset.mem_univ i)).trans
        (by rw [← U.norm_K_eq_sup_coords]; exact (f n).2)
    have hcoord_diff : ∀ {m n} (hmn : m ≤ n) (i : Fin r),
        ‖U.coords (f m : U.K) i - U.coords (f n : U.K) i‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
      intro m n hmn i
      have hsub : U.coords ((f m - f n : U.OK) : U.K) = fun j => U.coords (f m : U.K) j - U.coords (f n : U.K) j := by
        symm
        apply U.coords_unique
        change U.okVal (f m - f n) = _
        rw [map_sub, U.okVal_apply, U.okVal_apply, U.coords_spec (f m : U.K),
          U.coords_spec (f n : U.K), ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by rw [map_sub, sub_mul]
      have hle := Finset.le_sup' (fun j => ‖U.coords ((f m - f n : U.OK) : U.K) j‖) (Finset.mem_univ i)
      rw [← U.norm_K_eq_sup_coords] at hle
      have hfm : ‖U.okVal (f m - f n)‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := hf' hmn
      rw [hsub] at hle
      exact hle.trans hfm
    let cseq : Fin r → ℕ → ℤ_[p] := fun i n => ⟨U.coords (f n : U.K) i, hcoord_le1 n i⟩
    have hcseq_cauchy : ∀ i : Fin r, CauchySeq (cseq i) := by
      intro i
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_prime_zpow_neg_lt p hε
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [dist_eq_norm]
      change ‖U.coords (f m : U.K) i - U.coords (f n : U.K) i‖ < ε
      rcases le_total m n with hmn | hnm
      · exact (hcoord_diff hmn i).trans_lt
          ((zpow_le_zpow_right₀ hp_gt1.le (by omega)).trans_lt hN)
      · rw [← neg_sub, norm_neg]
        exact (hcoord_diff hnm i).trans_lt
          ((zpow_le_zpow_right₀ hp_gt1.le (by omega)).trans_lt hN)
    have hclim_ex : ∀ i : Fin r, ∃ l : ℤ_[p], Filter.Tendsto (cseq i) Filter.atTop (nhds l) :=
      fun i => cauchySeq_tendsto_of_complete (hcseq_cauchy i)
    choose clim hclim using hclim_ex
    have hclim_bound : ∀ n (i : Fin r), ‖U.coords (f n : U.K) i - (clim i : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
      intro n i
      have hpos : (0 : ℝ) < (p : ℝ) ^ (-(n : ℤ)) := zpow_pos (by exact_mod_cast hp.out.pos) _
      have ht := Metric.tendsto_atTop.mp (hclim i) ((p : ℝ) ^ (-(n : ℤ))) hpos
      obtain ⟨N, hN⟩ := ht
      let M := max n N
      have h1 : ‖U.coords (f n : U.K) i - U.coords (f M : U.K) i‖ ≤ (p : ℝ) ^ (-(n : ℤ)) :=
        hcoord_diff (le_max_left n N) i
      have h2 : ‖U.coords (f M : U.K) i - (clim i : ℚ_[p])‖ < (p : ℝ) ^ (-(n : ℤ)) := by
        have hM := hN M (le_max_right n N)
        rw [dist_eq_norm] at hM
        exact hM
      have htri := IsUltrametricDist.norm_add_le_max
        (U.coords (f n : U.K) i - U.coords (f M : U.K) i)
        (U.coords (f M : U.K) i - (clim i : ℚ_[p]))
      rw [sub_add_sub_cancel] at htri
      exact htri.trans (max_le h1 h2.le)
    have hα_mem : U.α ∈ U.K := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
    let LK : U.K := ∑ i : Fin r, algebraMap ℚ_[p] U.K (clim i : ℚ_[p]) * (⟨U.α, hα_mem⟩ : U.K) ^ (i : ℕ)
    have hLK_val : (LK : PadicAlgCl p) = ∑ i : Fin r, (((clim i : ℚ_[p]) : PadicAlgCl p) * U.α ^ (i : ℕ)) := by
      simp [LK]
    have hLK_le1 : ‖(LK : PadicAlgCl p)‖ ≤ 1 := by
      rw [hLK_val, U.norm_lincomb]
      exact Finset.sup'_le _ _ fun i _ => PadicInt.norm_le_one (clim i)
    refine ⟨⟨LK, hLK_le1⟩, fun n => (U.OK_smodEq_iff (f n) ⟨LK, hLK_le1⟩ n).mpr ?_⟩
    have hdiff_val : U.okVal (f n - ⟨LK, hLK_le1⟩) =
        ∑ i : Fin r, ((((U.coords (f n : U.K) i - (clim i : ℚ_[p])) : ℚ_[p]) : PadicAlgCl p) * U.α ^ (i : ℕ)) := by
      rw [map_sub, U.okVal_apply, U.okVal_apply, U.coords_spec (f n : U.K), hLK_val, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [map_sub, sub_mul]
    rw [hdiff_val, U.norm_lincomb]
    exact Finset.sup'_le _ _ fun i _ => hclim_bound n i

/-- Single Newton iteration step for Hensel lifting over `𝒪_K`. -/
private lemma hensel_newton_step (P : U.OK[X]) (x : U.OK) (k : ℕ) (hk : 1 ≤ k)
    (hPx : ‖U.okVal (P.eval x)‖ ≤ (p : ℝ) ^ (-(k : ℤ)))
    (hP'x : ‖U.okVal (P.derivative.eval x)‖ = 1) :
    ∃ x' : U.OK,
      ‖U.okVal (x' - x)‖ ≤ (p : ℝ) ^ (-(k : ℤ)) ∧
      ‖U.okVal (P.eval x')‖ ≤ (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) ∧
      ‖U.okVal (P.derivative.eval x')‖ = 1 := by
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hunit : IsUnit (P.derivative.eval x) := (U.OK_isUnit_iff _).mpr hP'x
  let δ : U.OK := -(P.eval x) * (hunit.unit⁻¹ : U.OKˣ)
  let x' : U.OK := x + δ
  have hδ_norm : ‖U.okVal δ‖ = ‖U.okVal (P.eval x)‖ := by
    dsimp only [δ]
    rw [map_mul, map_neg, norm_mul, norm_neg]
    have hinv1 : ‖U.okVal (hunit.unit⁻¹ : U.OKˣ)‖ = 1 := (U.OK_isUnit_iff _).mp (Units.isUnit _)
    rw [hinv1, mul_one]
  have hδ_le : ‖U.okVal δ‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by rw [hδ_norm]; exact hPx
  have hδ_lt1 : ‖U.okVal δ‖ < 1 := hδ_le.trans_lt (zpow_lt_one_of_neg₀ hp_gt1 (by omega))
  obtain ⟨Q, hQ⟩ := poly_taylor_second_order P x δ
  have hlin0 : P.eval x + P.derivative.eval x * δ = 0 := by
    dsimp only [δ]
    have hmul : P.derivative.eval x * (hunit.unit⁻¹ : U.OKˣ) = 1 := hunit.mul_val_inv
    calc P.eval x + P.derivative.eval x * (-(P.eval x) * (hunit.unit⁻¹ : U.OKˣ))
        = P.eval x - P.eval x * (P.derivative.eval x * (hunit.unit⁻¹ : U.OKˣ)) := by ring
      _ = P.eval x - P.eval x * 1 := by rw [hmul]
      _ = 0 := by ring
  have hPx'_eq : P.eval x' = Q * δ ^ 2 := by dsimp only [x']; rw [hQ, hlin0, zero_add]
  have hPx'_le : ‖U.okVal (P.eval x')‖ ≤ (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
    rw [hPx'_eq, map_mul, map_pow, norm_mul, norm_pow]
    have hδ2 : ‖U.okVal δ‖ ^ 2 ≤ ((p : ℝ) ^ (-(k : ℤ))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hδ_le 2
    have h2k : ((p : ℝ) ^ (-(k : ℤ))) ^ 2 ≤ (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
      rw [← zpow_natCast, ← zpow_mul]
      exact zpow_le_zpow_right₀ hp_gt1.le (by omega)
    exact (mul_le_of_le_one_left (sq_nonneg _) Q.2).trans (hδ2.trans h2k)
  obtain ⟨R, hR⟩ := poly_eval_sub_eq_mul_sub P.derivative x' x
  have hP'x' : ‖U.okVal (P.derivative.eval x')‖ = 1 := by
    have hdiff : P.derivative.eval x' - P.derivative.eval x = R * δ := by
      simpa [x', add_sub_cancel_left] using hR
    have hlt : ‖U.okVal (P.derivative.eval x' - P.derivative.eval x)‖ < 1 := by
      rw [hdiff, map_mul, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) R.2).trans_lt hδ_lt1
    have heq : U.okVal (P.derivative.eval x') =
        U.okVal (P.derivative.eval x) + U.okVal (P.derivative.eval x' - P.derivative.eval x) := by
      rw [map_sub]; ring
    rw [heq, norm_add_eq_left_of_lt (by rw [hP'x]; exact hlt), hP'x]
  exact ⟨x', by simpa [x', add_sub_cancel_left] using hδ_le, hPx'_le, hP'x'⟩

/-- **Hensel lifting over `𝒪_K`** for simple roots modulo `p`. -/
theorem hensel_lift_simple (P : U.OK[X]) (a₀ : U.OK)
    (hPa₀ : ‖U.okVal (P.eval a₀)‖ < 1)
    (hP'a₀ : ‖U.okVal (P.derivative.eval a₀)‖ = 1) :
    ∃! a : U.OK, P.eval a = 0 ∧ ‖U.okVal (a - a₀)‖ < 1 := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hPa₀_le : ‖U.okVal (P.eval a₀)‖ ≤ (p : ℝ) ^ (-(1 : ℤ)) := by
    have hdvd : (p : U.OK) ∣ P.eval a₀ := (U.OK_norm_lt_one_iff_p_dvd _).mp hPa₀
    have hmem : P.eval a₀ ∈ Ideal.span {(p : U.OK) ^ 1} := by
      rw [pow_one, Ideal.mem_span_singleton]; exact hdvd
    exact (U.OK_mem_span_p_pow_iff _ 1).mp hmem
  let seq : (n : ℕ) → {x : U.OK //
      ‖U.okVal (P.eval x)‖ ≤ (p : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) ∧
      ‖U.okVal (P.derivative.eval x)‖ = 1} :=
    Nat.rec ⟨a₀, hPa₀_le, hP'a₀⟩ fun n prev =>
      let hs := U.hensel_newton_step P prev.1 (n + 1) (by omega) prev.2.1 prev.2.2
      ⟨Classical.choose hs, (Classical.choose_spec hs).2.1, (Classical.choose_spec hs).2.2⟩
  have hstep_dist : ∀ n : ℕ, ‖U.okVal ((seq (n + 1)).1 - (seq n).1)‖ ≤ (p : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) :=
    fun n => (Classical.choose_spec (U.hensel_newton_step P (seq n).1 (n + 1) (by omega) (seq n).2.1 (seq n).2.2)).1
  have hcauchy : ∀ {m n : ℕ}, m ≤ n →
      ‖U.okVal ((seq m).1 - (seq n).1)‖ ≤ (p : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp; exact zpow_nonneg hp_pos.le _
    | succ k hmk ih =>
      have hrew : U.okVal ((seq m).1 - (seq (k + 1)).1) =
          U.okVal ((seq m).1 - (seq k).1) + U.okVal ((seq k).1 - (seq (k + 1)).1) := by
        simp only [map_sub]; ring
      rw [hrew]
      have hk_le : ‖U.okVal ((seq k).1 - (seq (k + 1)).1)‖ ≤ (p : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := by
        have h1 : ‖U.okVal ((seq k).1 - (seq (k + 1)).1)‖ = ‖U.okVal ((seq (k + 1)).1 - (seq k).1)‖ := by
          rw [map_sub, map_sub, norm_sub_rev]
        rw [h1]
        exact (hstep_dist k).trans (zpow_le_zpow_right₀ hp_gt1.le (by omega))
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih hk_le)
  have hprec : ∀ {m n : ℕ}, m ≤ n →
      (seq m).1 ≡ (seq n).1 [SMOD (IsLocalRing.maximalIdeal U.OK ^ m • (⊤ : Submodule U.OK U.OK))] :=
    fun hmn => (U.OK_smodEq_iff _ _ _).mpr ((hcauchy hmn).trans (zpow_le_zpow_right₀ hp_gt1.le (by omega)))
  obtain ⟨a, ha⟩ := (U.OK_isAdicComplete).prec' (fun n => (seq n).1) hprec
  have ha_dist : ∀ n : ℕ, ‖U.okVal ((seq n).1 - a)‖ ≤ (p : ℝ) ^ (-(n : ℤ)) :=
    fun n => (U.OK_smodEq_iff _ _ _).mp (ha n)
  have ha_a0 : ‖U.okVal (a - a₀)‖ < 1 := by
    have h1 := ha_dist 1
    have h2 : ‖U.okVal ((seq 1).1 - a₀)‖ ≤ (p : ℝ) ^ (-(1 : ℤ)) := hstep_dist 0
    have hrew : U.okVal (a - a₀) = -U.okVal ((seq 1).1 - a) + U.okVal ((seq 1).1 - a₀) := by
      simp only [map_sub]; ring
    rw [hrew]
    have hpinv : (p : ℝ) ^ (-(1 : ℤ)) < 1 := zpow_lt_one_of_neg₀ hp_gt1 (by omega)
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (by rw [norm_neg]; exact h1.trans_lt hpinv) (h2.trans_lt hpinv))
  have hPa_eq0 : P.eval a = 0 := by
    apply U.okVal_injective
    rw [map_zero]
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    by_contra hpos
    push Not at hpos
    obtain ⟨N, hN⟩ := exists_prime_zpow_neg_lt p hpos
    obtain ⟨R, hR⟩ := poly_eval_sub_eq_mul_sub P a (seq N).1
    have hdiff_le : ‖U.okVal (P.eval a - P.eval (seq N).1)‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := by
      rw [hR, map_mul, norm_mul]
      have hd : ‖U.okVal (a - (seq N).1)‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := by
        rw [map_sub, norm_sub_rev, ← map_sub]; exact ha_dist N
      exact (mul_le_of_le_one_left (norm_nonneg _) R.2).trans hd
    have hseqN_le : ‖U.okVal (P.eval (seq N).1)‖ ≤ (p : ℝ) ^ (-(N : ℤ)) :=
      (seq N).2.1.trans (zpow_le_zpow_right₀ hp_gt1.le (by omega))
    have hPa_le : ‖U.okVal (P.eval a)‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := by
      have heq : U.okVal (P.eval a) = U.okVal (P.eval a - P.eval (seq N).1) + U.okVal (P.eval (seq N).1) := by
        rw [map_sub]; ring
      rw [heq]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hdiff_le hseqN_le)
    linarith
  refine ⟨a, ⟨hPa_eq0, ha_a0⟩, fun b ⟨hPb, hb_a0⟩ => ?_⟩
  by_contra hne
  have hba_lt1 : ‖U.okVal (b - a)‖ < 1 := by
    have heq : U.okVal (b - a) = U.okVal (b - a₀) - U.okVal (a - a₀) := by simp only [map_sub]; ring
    rw [heq, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hb_a0 (by rwa [norm_neg]))
  have hP'a_eq1 : ‖U.okVal (P.derivative.eval a)‖ = 1 := by
    obtain ⟨R, hR⟩ := poly_eval_sub_eq_mul_sub P.derivative a a₀
    have hlt : ‖U.okVal (P.derivative.eval a - P.derivative.eval a₀)‖ < 1 := by
      rw [hR, map_mul, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) R.2).trans_lt ha_a0
    have heq : U.okVal (P.derivative.eval a) =
        U.okVal (P.derivative.eval a₀) + U.okVal (P.derivative.eval a - P.derivative.eval a₀) := by
      rw [map_sub]; ring
    rw [heq, norm_add_eq_left_of_lt (by rw [hP'a₀]; exact hlt), hP'a₀]
  obtain ⟨Q, hQ⟩ := poly_taylor_second_order P a (b - a)
  rw [add_sub_cancel, hPb, hPa_eq0, zero_add] at hQ
  have hfac : (P.derivative.eval a + Q * (b - a)) * (b - a) = 0 := by linear_combination -hQ
  have hsum0 : P.derivative.eval a + Q * (b - a) = 0 :=
    (mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr hne)
  have hQba_lt1 : ‖U.okVal (Q * (b - a))‖ < 1 := by
    rw [map_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) Q.2).trans_lt hba_lt1
  have hnorm1 : ‖U.okVal (P.derivative.eval a + Q * (b - a))‖ = 1 := by
    rw [map_add, norm_add_eq_left_of_lt (by rw [hP'a_eq1]; exact hQba_lt1), hP'a_eq1]
  rw [hsum0, map_zero, norm_zero] at hnorm1
  norm_num at hnorm1

/-- Evaluation ring hom `ℤ_[p][X] →+* 𝒪_K` sending `X ↦ α`. -/
noncomputable def evAlphaHom : ℤ_[p][X] →+* U.OK :=
  Polynomial.eval₂RingHom U.padicIntToOK
    ⟨⟨U.α, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩, U.norm_α_le_one⟩

lemma evAlphaHom_surjective : Function.Surjective U.evAlphaHom := by
  intro x
  have hc_le1 : ∀ i : Fin r, ‖U.coords (x : U.K) i‖ ≤ 1 := fun i =>
    (Finset.le_sup' (fun j => ‖U.coords (x : U.K) j‖) (Finset.mem_univ i)).trans
      (by rw [← U.norm_K_eq_sup_coords]; exact x.2)
  let ci : Fin r → ℤ_[p] := fun i => ⟨U.coords (x : U.K) i, hc_le1 i⟩
  refine ⟨∑ i : Fin r, C (ci i) * X ^ (i : ℕ), ?_⟩
  apply U.okVal_injective
  change U.okVal (eval₂ U.padicIntToOK _ _) = ((x : U.K) : PadicAlgCl p)
  rw [U.coords_spec (x : U.K), eval₂_finset_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval₂_mul, eval₂_C, eval₂_X_pow, map_mul, map_pow, U.okVal_padicIntToOK]
  rfl

/-- Residue homomorphism `𝒪_K →+* (ZMod p)[X] ⧸ Ideal.span {gbar}`. -/
noncomputable def residueHom : U.OK →+* ((ZMod p)[X] ⧸ Ideal.span {U.gbar}) := by
  let resRing := (ZMod p)[X] ⧸ Ideal.span {U.gbar}
  let mkQ : (ZMod p)[X] →+* resRing := Ideal.Quotient.mk (Ideal.span {U.gbar})
  let φ : ℤ_[p][X] →+* resRing := mkQ.comp (Polynomial.mapRingHom PadicInt.toZMod)
  have hker_le : RingHom.ker U.evAlphaHom ≤ RingHom.ker φ := by
    intro q hq
    rw [RingHom.mem_ker] at hq ⊢
    have hqα : aeval U.α (q.map (algebraMap ℤ_[p] ℚ_[p])) = 0 := by
      have h := congrArg U.okVal hq
      rw [map_zero] at h
      have hev : U.okVal (U.evAlphaHom q) = aeval U.α (q.map (algebraMap ℤ_[p] ℚ_[p])) := by
        change U.okVal (eval₂ U.padicIntToOK _ q) = _
        have hcomp : U.okVal.comp U.padicIntToOK = (algebraMap ℚ_[p] (PadicAlgCl p)).comp (algebraMap ℤ_[p] ℚ_[p]) := by
          ext z; rfl
        have h2 := Polynomial.hom_eval₂ q U.padicIntToOK U.okVal
          ⟨⟨U.α, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩, U.norm_α_le_one⟩
        have hα_eq : U.okVal ⟨⟨U.α, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩, U.norm_α_le_one⟩ = U.α := rfl
        rw [hcomp, hα_eq] at h2
        simpa [aeval_def, eval₂_map] using h2
      rw [← hev]; exact h
    have hdiv := Polynomial.modByMonic_add_div q U.g
    set R := q %ₘ U.g
    have hRα : aeval U.α (R.map (algebraMap ℤ_[p] ℚ_[p])) = 0 := by
      have hmap := congrArg (fun P : ℤ_[p][X] => aeval U.α (P.map (algebraMap ℤ_[p] ℚ_[p]))) hdiv
      simp only [Polynomial.map_add, Polynomial.map_mul, map_add, map_mul, U.hα, zero_mul, add_zero] at hmap
      exact hmap.trans hqα
    have hR0 : R = 0 := by
      by_contra hne
      have hR_deg : R.natDegree < r := by
        rw [← U.hg_d]
        exact natDegree_lt_natDegree hne (degree_modByMonic_lt q U.hg_m)
      have hsum0 : ∑ i : Fin r, (((R.coeff (i : ℕ) : ℚ_[p]) : PadicAlgCl p) * U.α ^ (i : ℕ)) = 0 := by
        have hdeg_map : (R.map (algebraMap ℤ_[p] ℚ_[p])).natDegree < r :=
          (natDegree_map_le (f := algebraMap ℤ_[p] ℚ_[p]) (p := R)).trans_lt hR_deg
        rw [aeval_eq_sum_range' hdeg_map, ← Fin.sum_univ_eq_sum_range] at hRα
        refine Eq.trans ?_ hRα
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, coeff_map]; rfl
      have hsup0 : Finset.sup' (Finset.univ : Finset (Fin r)) ⟨⟨0, U.hr⟩, Finset.mem_univ _⟩
          (fun i : Fin r => ‖(R.coeff (i : ℕ) : ℚ_[p])‖) = 0 := by
        rw [← U.norm_lincomb, hsum0, norm_zero]
      have hcoeff0 : ∀ k : ℕ, R.coeff k = 0 := by
        intro k
        by_cases hk : k < r
        · have hle : ‖(R.coeff k : ℚ_[p])‖ ≤ 0 := by
            rw [← hsup0]
            exact Finset.le_sup' (fun i : Fin r => ‖(R.coeff (i : ℕ) : ℚ_[p])‖) (Finset.mem_univ ⟨k, hk⟩)
          have : (R.coeff k : ℚ_[p]) = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
          exact Subtype.ext this
        · exact coeff_eq_zero_of_natDegree_lt (by omega)
      exact hne (Polynomial.ext hcoeff0)
    rw [← hdiv, hR0, zero_add, map_mul]
    have hφg : φ U.g = 0 := by
      dsimp only [φ, mkQ]
      rw [RingHom.comp_apply, Polynomial.coe_mapRingHom, U.hg_map, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
    rw [hφg, zero_mul]
  let liftHom : (ℤ_[p][X] ⧸ RingHom.ker U.evAlphaHom) →+* resRing :=
    Ideal.Quotient.lift (RingHom.ker U.evAlphaHom) φ hker_le
  let iso : (ℤ_[p][X] ⧸ RingHom.ker U.evAlphaHom) ≃+* U.OK :=
    RingHom.quotientKerEquivOfSurjective U.evAlphaHom_surjective
  exact liftHom.comp iso.symm.toRingHom

lemma residueHom_evAlphaHom (q : ℤ_[p][X]) :
    U.residueHom (U.evAlphaHom q) =
      Ideal.Quotient.mk (Ideal.span {U.gbar}) (q.map PadicInt.toZMod) := by
  have hsymm : (RingHom.quotientKerEquivOfSurjective U.evAlphaHom_surjective).symm (U.evAlphaHom q) =
      Ideal.Quotient.mk (RingHom.ker U.evAlphaHom) q := by
    apply (RingHom.quotientKerEquivOfSurjective U.evAlphaHom_surjective).injective
    rw [RingEquiv.apply_symm_apply]
    rfl
  unfold residueHom
  dsimp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  rw [hsymm]
  rfl

lemma residueHom_surjective : Function.Surjective U.residueHom := by
  intro y
  rcases Ideal.Quotient.mk_surjective y with ⟨qbar, rfl⟩
  let liftPoly : (ZMod p)[X] → ℤ_[p][X] := fun q =>
    ∑ j ∈ Finset.range (q.natDegree + 1), C ((ZMod.val (q.coeff j) : ℤ_[p])) * X ^ j
  have hlift_map : (liftPoly qbar).map PadicInt.toZMod = qbar := by
    ext k
    rw [coeff_map]
    dsimp only [liftPoly]
    rw [coeff_finset_sum]
    simp_rw [coeff_C_mul_X_pow]
    by_cases hk : k < qbar.natDegree + 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hne; simp [hne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
    · have h0 : ∑ j ∈ Finset.range (qbar.natDegree + 1),
          (if k = j then (ZMod.val (qbar.coeff j) : ℤ_[p]) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro j hj
        have : k ≠ j := by have := Finset.mem_range.mp hj; omega
        simp [this]
      rw [h0, map_zero]
      exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
  refine ⟨U.evAlphaHom (liftPoly qbar), ?_⟩
  rw [U.residueHom_evAlphaHom, hlift_map]

lemma residueHom_eq_zero_iff (x : U.OK) : U.residueHom x = 0 ↔ ‖U.okVal x‖ < 1 := by
  have _ : Ideal.IsMaximal (Ideal.span {U.gbar}) :=
    PrincipalIdealRing.isMaximal_of_irreducible U.hgbar_irr
  let k := (ZMod p)[X] ⧸ Ideal.span {U.gbar}
  let _ : Field k := Ideal.Quotient.field (Ideal.span {U.gbar})
  have hker_max : RingHom.ker U.residueHom = IsLocalRing.maximalIdeal U.OK := by
    have hmax : (RingHom.ker U.residueHom).IsMaximal := by
      rw [Ideal.isMaximal_iff]
      refine ⟨?_, fun J a hle ha_not ha_mem => ?_⟩
      · intro h1
        have h0 : U.residueHom 1 = 0 := h1
        rw [map_one] at h0
        exact one_ne_zero h0
      · have hne : U.residueHom a ≠ 0 := ha_not
        obtain ⟨b, hb⟩ := U.residueHom_surjective (U.residueHom a)⁻¹
        have hsub : 1 - b * a ∈ RingHom.ker U.residueHom := by
          rw [RingHom.mem_ker, map_sub, map_one, map_mul, hb, inv_mul_cancel₀ hne, sub_self]
        have hba : b * a ∈ J := J.mul_mem_left b ha_mem
        have h1 : (1 - b * a) + b * a ∈ J := J.add_mem (hle hsub) hba
        simpa using h1
    exact IsLocalRing.eq_maximalIdeal hmax
  rw [← RingHom.mem_ker, hker_max, U.OK_maximalIdeal_eq_span_p, Ideal.mem_span_singleton,
    ← U.OK_norm_lt_one_iff_p_dvd]

lemma residueField_card :
    Nat.card ((ZMod p)[X] ⧸ Ideal.span {U.gbar}) = p ^ r := by
  have _ : Ideal.IsMaximal (Ideal.span {U.gbar}) :=
    PrincipalIdealRing.isMaximal_of_irreducible U.hgbar_irr
  let k := (ZMod p)[X] ⧸ Ideal.span {U.gbar}
  let _ : Field k := Ideal.Quotient.field (Ideal.span {U.gbar})
  let pb := AdjoinRoot.powerBasis U.hgbar_irr.ne_zero
  have hdim : Module.finrank (ZMod p) k = r := by
    change Module.finrank (ZMod p) (AdjoinRoot U.gbar) = r
    rw [pb.finrank]
    simp [pb, U.hgbar_d]
  have hr_pos : 0 < r := U.hr
  have _ : FiniteDimensional (ZMod p) k := FiniteDimensional.of_finrank_pos (by omega)
  have _ : Finite k := Module.finite_of_finite (ZMod p)
  let _ : Fintype k := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p) (V := k),
    ZMod.card p, hdim]

/-- **Teichmüller roots of unity in `𝒪_K`**: Whenever `M ∣ (p^r - 1)`, `X^M - 1` has `M` distinct
roots in `𝒪_K` (pairwise distinct modulo `p`). -/
theorem exists_roots_of_unity {M : ℕ} (_hM_pos : 1 ≤ M) (hM_dvd : M ∣ (p ^ r - 1)) :
    ∃ Ω : Finset U.OK, Ω.card = M ∧
      (∀ ζ ∈ Ω, ζ ^ M = 1) ∧
      (∀ ζ₁ ∈ Ω, ∀ ζ₂ ∈ Ω, ζ₁ ≠ ζ₂ → ‖U.okVal (ζ₁ - ζ₂)‖ = 1) := by
  classical
  have hr_pos : 1 ≤ r := U.hr
  have _ : Ideal.IsMaximal (Ideal.span {U.gbar}) :=
    PrincipalIdealRing.isMaximal_of_irreducible U.hgbar_irr
  let k := (ZMod p)[X] ⧸ Ideal.span {U.gbar}
  let _ : Field k := Ideal.Quotient.field (Ideal.span {U.gbar})
  have hcard : Nat.card k = p ^ r := U.residueField_card
  have _ : Finite k := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero r hp.out.ne_zero)
  let _ : Fintype k := Fintype.ofFinite k
  have hft_card : Fintype.card k = p ^ r := by rw [← Nat.card_eq_fintype_card, hcard]
  have hp_not_dvd_M : ¬ p ∣ M := by
    intro hdvd
    have h1 : p ∣ (p ^ r - 1) := dvd_trans hdvd hM_dvd
    have h2 : p ∣ p ^ r := dvd_pow_self p (by omega : r ≠ 0)
    have hpr_pos : 1 ≤ p ^ r := Nat.one_le_pow r p hp.out.one_lt.le
    have h3 : p ∣ 1 := by
      have : (p ^ r - 1) + 1 = p ^ r := Nat.sub_add_cancel hpr_pos
      exact (Nat.dvd_add_right h1).mp (this.symm ▸ h2)
    exact hp.out.not_dvd_one h3
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := kˣ)
  have hord_g₀ : orderOf g₀ = p ^ r - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg₀, Nat.card_eq_fintype_card,
      Fintype.card_units, hft_card]
  rcases hM_dvd with ⟨t, ht⟩
  let u₀ : kˣ := g₀ ^ t
  have hord_u₀ : orderOf u₀ = M := by
    rw [orderOf_pow, hord_g₀, ht]
    have ht_pos : 0 < t := by
      by_contra h0; have : t = 0 := by omega
      rw [this, mul_zero] at ht
      have hpr_gt1 : 1 < p ^ r := one_lt_pow₀ hp.out.one_lt (by omega : r ≠ 0)
      omega
    have hgcd : Nat.gcd (M * t) t = t := Nat.gcd_eq_right (dvd_mul_left t M)
    rw [hgcd, Nat.mul_div_cancel M ht_pos]
  have hlift_each : ∀ j : Fin M, ∃ ζ : U.OK, ζ ^ M = 1 ∧ U.residueHom ζ = (u₀ ^ (j : ℕ) : k) := by
    intro j
    obtain ⟨a₀, ha₀⟩ := U.residueHom_surjective (u₀ ^ (j : ℕ) : k)
    let P : U.OK[X] := X ^ M - 1
    have hPa₀ : ‖U.okVal (P.eval a₀)‖ < 1 := by
      rw [← U.residueHom_eq_zero_iff]
      simp only [P, eval_sub, eval_pow, eval_X, eval_one, map_sub, map_pow, map_one, ha₀]
      have hpow1 : (u₀ ^ (j : ℕ)) ^ M = 1 := by
        have hM1 : u₀ ^ M = 1 := by rw [← hord_u₀, pow_orderOf_eq_one]
        rw [← pow_mul, mul_comm (j : ℕ) M, pow_mul, hM1, one_pow]
      have hval1 : (((u₀ : k) ^ (j : ℕ)) ^ M) = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, hpow1, Units.val_one]
      rw [hval1, sub_self]
    have hP'a₀ : ‖U.okVal (P.derivative.eval a₀)‖ = 1 := by
      apply le_antisymm (P.derivative.eval a₀).2
      by_contra hlt
      push Not at hlt
      have h0 : U.residueHom (P.derivative.eval a₀) = 0 := (U.residueHom_eq_zero_iff _).mpr hlt
      have hderiv : P.derivative = C (M : U.OK) * X ^ (M - 1) := by
        dsimp only [P]
        rw [derivative_sub, derivative_one, sub_zero, derivative_X_pow]
      rw [hderiv, eval_mul, eval_C, eval_pow, eval_X, map_mul, map_natCast, map_pow, ha₀] at h0
      have hM_ne0 : (M : k) ≠ 0 := by
        intro hM0
        have hchar : CharP k p :=
          charP_of_injective_algebraMap (algebraMap (ZMod p) k).injective p
        exact hp_not_dvd_M ((CharP.cast_eq_zero_iff k p M).mp hM0)
      have hu_ne0 : ((u₀ : k) ^ (j : ℕ)) ^ (M - 1) ≠ 0 :=
        pow_ne_zero _ (pow_ne_zero _ (Units.ne_zero _))
      exact (mul_ne_zero hM_ne0 hu_ne0) h0
    obtain ⟨ζ, ⟨hζP, hζa⟩, _⟩ := U.hensel_lift_simple P a₀ hPa₀ hP'a₀
    refine ⟨ζ, ?_, ?_⟩
    · simp only [P, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero] at hζP
      exact hζP
    · have h0 := (U.residueHom_eq_zero_iff (ζ - a₀)).mpr hζa
      rw [map_sub, sub_eq_zero] at h0
      rw [h0, ha₀]
  choose liftF hlift_pow hlift_res using hlift_each
  have hlift_inj : Function.Injective liftF := by
    intro j1 j2 heq
    have hres : (u₀ ^ (j1 : ℕ) : k) = (u₀ ^ (j2 : ℕ) : k) := by
      rw [← hlift_res j1, ← hlift_res j2, heq]
    have hu_eq : u₀ ^ (j1 : ℕ) = u₀ ^ (j2 : ℕ) := Units.ext (by simpa [Units.val_pow_eq_pow_val] using hres)
    have hmod : (j1 : ℕ) ≡ (j2 : ℕ) [MOD orderOf u₀] := pow_eq_pow_iff_modEq.mp hu_eq
    rw [hord_u₀] at hmod
    have h1 := Nat.mod_eq_of_lt j1.isLt
    have h2 := Nat.mod_eq_of_lt j2.isLt
    exact Fin.ext (by rw [← h1, ← h2]; exact hmod)
  refine ⟨Finset.univ.image liftF, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hlift_inj, Finset.card_univ, Fintype.card_fin]
  · intro ζ hζ
    rcases Finset.mem_image.mp hζ with ⟨j, _, rfl⟩
    exact hlift_pow j
  · intro ζ₁ hζ₁ ζ₂ hζ₂ hne
    rcases Finset.mem_image.mp hζ₁ with ⟨j1, _, rfl⟩
    rcases Finset.mem_image.mp hζ₂ with ⟨j2, _, rfl⟩
    have hjne : j1 ≠ j2 := fun h => hne (congrArg liftF h)
    apply le_antisymm (liftF j1 - liftF j2).2
    by_contra hlt
    push Not at hlt
    have h0 := (U.residueHom_eq_zero_iff _).mpr hlt
    rw [map_sub, sub_eq_zero, hlift_res j1, hlift_res j2] at h0
    have hu_eq : u₀ ^ (j1 : ℕ) = u₀ ^ (j2 : ℕ) := Units.ext (by simpa [Units.val_pow_eq_pow_val] using h0)
    have hmod : (j1 : ℕ) ≡ (j2 : ℕ) [MOD M] := by
      have h := pow_eq_pow_iff_modEq.mp hu_eq
      rwa [hord_u₀] at h
    have h1 := Nat.mod_eq_of_lt j1.isLt
    have h2 := Nat.mod_eq_of_lt j2.isLt
    exact hjne (Fin.ext (by rw [← h1, ← h2]; exact hmod))

/-- **Frobenius automorphism `σ : K ≃ₐ[ℚ_[p]] K`**: lifts `x ↦ x^p` on the residue field
and preserves `𝒪_K` isometrically. -/
theorem exists_frobenius_aut :
    ∃ σ : U.K ≃ₐ[ℚ_[p]] U.K,
      (∀ x : U.K, ‖((σ x : U.K) : PadicAlgCl p)‖ = ‖(x : PadicAlgCl p)‖) ∧
      (∀ x : U.OK, ‖((σ (x : U.K) : PadicAlgCl p) - (U.okVal x) ^ p)‖ < 1) := by
  have _ : Ideal.IsMaximal (Ideal.span {U.gbar}) :=
    PrincipalIdealRing.isMaximal_of_irreducible U.hgbar_irr
  let k := (ZMod p)[X] ⧸ Ideal.span {U.gbar}
  let _ : Field k := Ideal.Quotient.field (Ideal.span {U.gbar})
  have _ : CharP k p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) k).injective p
  let αOK : U.OK := ⟨⟨U.α, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩, U.norm_α_le_one⟩
  let gOK : U.OK[X] := U.g.map U.padicIntToOK
  have hg_eval_α : gOK.eval αOK = 0 := by
    apply U.okVal_injective
    rw [map_zero]
    have h1 : U.okVal (gOK.eval αOK) = aeval U.α (U.g.map (algebraMap ℤ_[p] ℚ_[p])) := by
      dsimp only [gOK]
      rw [eval_map]
      have hcomp : U.okVal.comp U.padicIntToOK = (algebraMap ℚ_[p] (PadicAlgCl p)).comp (algebraMap ℤ_[p] ℚ_[p]) := by
        ext z; rfl
      have h2 := Polynomial.hom_eval₂ U.g U.padicIntToOK U.okVal αOK
      rw [hcomp] at h2
      have hα_eq : U.okVal αOK = U.α := rfl
      rw [hα_eq] at h2
      simpa [aeval_def, eval₂_map] using h2
    rw [h1]; exact U.hα
  have hres_comp : U.residueHom.comp U.padicIntToOK =
      (algebraMap (ZMod p) k).comp PadicInt.toZMod := by
    ext z
    have h1 : U.residueHom (U.padicIntToOK z) = U.residueHom (U.evAlphaHom (C z)) := by
      simp [evAlphaHom]
    rw [RingHom.comp_apply, h1, U.residueHom_evAlphaHom, Polynomial.map_C]
    rfl
  have hres_g : gOK.map U.residueHom = U.gbar.map (algebraMap (ZMod p) k) := by
    dsimp only [gOK]
    rw [Polynomial.map_map, hres_comp, ← Polynomial.map_map, U.hg_map]
  have heval_res : ∀ (P : U.OK[X]) (x : U.OK), U.residueHom (P.eval x) = (P.map U.residueHom).eval (U.residueHom x) := by
    intro P x
    have h := Polynomial.hom_eval₂ P (RingHom.id U.OK) U.residueHom x
    rw [eval_map]
    rw [RingHom.comp_id] at h
    exact h
  have hfrob_poly : ∀ (q : (ZMod p)[X]) (y : k),
      (q.map (algebraMap (ZMod p) k)).eval (y ^ p) = ((q.map (algebraMap (ZMod p) k)).eval y) ^ p := by
    intro q y
    rw [eval_eq_sum_range, eval_eq_sum_range]
    have hpow_sum : (∑ i ∈ Finset.range ((q.map (algebraMap (ZMod p) k)).natDegree + 1),
        (q.map (algebraMap (ZMod p) k)).coeff i * y ^ i) ^ p =
        ∑ i ∈ Finset.range ((q.map (algebraMap (ZMod p) k)).natDegree + 1),
        ((q.map (algebraMap (ZMod p) k)).coeff i * y ^ i) ^ p :=
      map_sum (frobenius k p) _ _
    rw [hpow_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm p i, coeff_map, ← map_pow, ZMod.pow_card]
  have hg_αp_lt1 : ‖U.okVal (gOK.eval (αOK ^ p))‖ < 1 := by
    rw [← U.residueHom_eq_zero_iff, heval_res, map_pow, hres_g, hfrob_poly]
    have h0 : (U.gbar.map (algebraMap (ZMod p) k)).eval (U.residueHom αOK) = 0 := by
      rw [← hres_g, ← heval_res, hg_eval_α, map_zero]
    rw [h0, zero_pow hp.out.ne_zero]
  have hg'_αp_eq1 : ‖U.okVal (gOK.derivative.eval (αOK ^ p))‖ = 1 := by
    apply le_antisymm (gOK.derivative.eval (αOK ^ p)).2
    by_contra hlt
    push Not at hlt
    have h0 : U.residueHom (gOK.derivative.eval (αOK ^ p)) = 0 := (U.residueHom_eq_zero_iff _).mpr hlt
    rw [heval_res, map_pow, ← derivative_map, hres_g, derivative_map, hfrob_poly] at h0
    have hderiv0 : (U.gbar.derivative.map (algebraMap (ZMod p) k)).eval (U.residueHom αOK) = 0 :=
      eq_zero_of_pow_eq_zero h0
    have hα_res : U.residueHom αOK = Ideal.Quotient.mk (Ideal.span {U.gbar}) X := by
      have h1 : αOK = U.evAlphaHom X := by simp [evAlphaHom, αOK]
      rw [h1, U.residueHom_evAlphaHom, Polynomial.map_X]
    rw [hα_res] at hderiv0
    have hdvd : U.gbar ∣ U.gbar.derivative := by
      have heval_mk : (U.gbar.derivative.map (algebraMap (ZMod p) k)).eval
          (Ideal.Quotient.mk (Ideal.span {U.gbar}) X) =
          Ideal.Quotient.mk (Ideal.span {U.gbar}) U.gbar.derivative := by
        rw [eval_eq_sum_range]
        conv_rhs => rw [U.gbar.derivative.as_sum_range]
        rw [map_sum]
        have hdeg_eq : (U.gbar.derivative.map (algebraMap (ZMod p) k)).natDegree = U.gbar.derivative.natDegree :=
          natDegree_map_eq_of_injective (algebraMap (ZMod p) k).injective _
        rw [hdeg_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [coeff_map, ← C_mul_X_pow_eq_monomial, map_mul, map_pow]; rfl
      rw [heval_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hderiv0
      exact hderiv0
    have hderiv_ne : U.gbar.derivative ≠ 0 := by
      intro h0d
      let q : (ZMod p)[X] :=
        ∑ j ∈ Finset.range (U.gbar.natDegree / p + 1), C (U.gbar.coeff (j * p)) * X ^ j
      have hq_pow : q ^ p = U.gbar := by
        have hfrob : q ^ p = ∑ j ∈ Finset.range (U.gbar.natDegree / p + 1),
            C (U.gbar.coeff (j * p)) * X ^ (j * p) := by
          have h1 : q ^ p = ∑ j ∈ Finset.range (U.gbar.natDegree / p + 1),
              (C (U.gbar.coeff (j * p)) * X ^ j) ^ p :=
            map_sum (frobenius (ZMod p)[X] p) _ _
          rw [h1]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_pow, ← C_pow, ZMod.pow_card, ← pow_mul]
        rw [hfrob]
        ext n
        rw [coeff_finset_sum]
        simp_rw [coeff_C_mul_X_pow]
        by_cases hpn : p ∣ n
        · rcases hpn with ⟨j, rfl⟩
          by_cases hj : j < U.gbar.natDegree / p + 1
          · rw [Finset.sum_eq_single j]
            · simp [mul_comm]
            · intro i _ hne
              have hne' : p * j ≠ i * p := by
                intro heq; apply hne
                have : i * p = j * p := by linarith
                exact Nat.eq_of_mul_eq_mul_right hp.out.pos this
              simp [hne']
            · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
          · have hgt : U.gbar.natDegree < p * j := by
              have h1 : U.gbar.natDegree / p + 1 ≤ j := by omega
              have hdiv := Nat.div_add_mod U.gbar.natDegree p
              have hmod := Nat.mod_lt U.gbar.natDegree hp.out.pos
              nlinarith
            have hsum0 : ∑ i ∈ Finset.range (U.gbar.natDegree / p + 1),
                (if p * j = i * p then U.gbar.coeff (i * p) else 0) = 0 := by
              apply Finset.sum_eq_zero; intro i hi
              have hi_lt : i < U.gbar.natDegree / p + 1 := Finset.mem_range.mp hi
              have hne' : p * j ≠ i * p := by
                intro heq
                have : i * p = j * p := by linarith
                have := Nat.eq_of_mul_eq_mul_right hp.out.pos this
                omega
              simp [hne']
            rw [hsum0, coeff_eq_zero_of_natDegree_lt hgt]
        · have hsum0 : ∑ i ∈ Finset.range (U.gbar.natDegree / p + 1),
              (if n = i * p then U.gbar.coeff (i * p) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro i _
            have hne' : n ≠ i * p := fun heq => hpn ⟨i, by linarith⟩
            simp [hne']
          rw [hsum0]
          cases n with
          | zero => exact absurd (dvd_zero p) hpn
          | succ m =>
            have hc0 : U.gbar.derivative.coeff m = 0 := by rw [h0d, coeff_zero]
            rw [coeff_derivative] at hc0
            have hm_ne : ((m + 1 : ℕ) : ZMod p) ≠ 0 := by
              intro h0
              exact hpn ((ZMod.natCast_eq_zero_iff (m + 1) p).mp h0)
            rw [Nat.cast_add, Nat.cast_one] at hm_ne
            exact (mul_eq_zero.mp hc0).resolve_right hm_ne |>.symm
      have hfac : U.gbar = q * q ^ (p - 1) := by
        rw [← hq_pow, ← pow_succ', Nat.sub_add_cancel hp.out.pos]
      have hp1_ne : p - 1 ≠ 0 := by have := hp.out.two_le; omega
      rcases U.hgbar_irr.isUnit_or_isUnit hfac with hq_u | hqp_u
      · exact U.hgbar_irr.not_isUnit (hq_pow ▸ hq_u.pow p)
      · exact U.hgbar_irr.not_isUnit (hq_pow ▸ ((isUnit_pow_iff hp1_ne).mp hqp_u).pow p)
    have hle := natDegree_le_of_dvd hdvd hderiv_ne
    have hlt_d := natDegree_derivative_lt (by rw [U.hgbar_d]; have := U.hr; omega : U.gbar.natDegree ≠ 0)
    omega
  obtain ⟨α', ⟨hα'_root, hα'_close⟩, _⟩ := U.hensel_lift_simple gOK (αOK ^ p) hg_αp_lt1 hg'_αp_eq1
  have hα'_min : aeval (α' : U.K) (minpoly ℚ_[p] U.α) = 0 := by
    rw [U.minpoly_α]
    apply (IntermediateField.val U.K).injective
    rw [map_zero]
    have h1 : U.okVal (gOK.eval α') = aeval (U.okVal α') (U.g.map (algebraMap ℤ_[p] ℚ_[p])) := by
      dsimp only [gOK]
      rw [eval_map]
      have hcomp : U.okVal.comp U.padicIntToOK = (algebraMap ℚ_[p] (PadicAlgCl p)).comp (algebraMap ℤ_[p] ℚ_[p]) := by
        ext z; rfl
      have h2 := Polynomial.hom_eval₂ U.g U.padicIntToOK U.okVal α'
      rw [hcomp] at h2
      simpa [aeval_def, eval₂_map] using h2
    have h2 : (IntermediateField.val U.K) (aeval (α' : U.K) (U.g.map (algebraMap ℤ_[p] ℚ_[p]))) =
        aeval (U.okVal α') (U.g.map (algebraMap ℤ_[p] ℚ_[p])) :=
      (aeval_algHom_apply (IntermediateField.val U.K) (α' : U.K) _).symm
    change (IntermediateField.val U.K) _ = 0
    rw [h2, ← h1, hα'_root, map_zero]
  let pb := IntermediateField.adjoin.powerBasis U.α_isIntegral
  have hpb_gen : pb.gen = ⟨U.α, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩ :=
    IntermediateField.adjoin.powerBasis_gen U.α_isIntegral
  have hα'_min' : aeval (α' : U.K) (minpoly ℚ_[p] pb.gen) = 0 := by
    have heq : minpoly ℚ_[p] pb.gen = minpoly ℚ_[p] U.α := by
      rw [hpb_gen]
      exact (minpoly.algHom_eq (IntermediateField.val U.K) (IntermediateField.val U.K).injective _).symm
    rw [heq]; exact hα'_min
  let σ_hom : U.K →ₐ[ℚ_[p]] U.K := pb.lift (α' : U.K) hα'_min'
  have hσ_bij : Function.Bijective σ_hom :=
    ⟨σ_hom.toRingHom.injective,
      LinearMap.surjective_of_injective (f := σ_hom.toLinearMap) σ_hom.toRingHom.injective⟩
  let σ : U.K ≃ₐ[ℚ_[p]] U.K := AlgEquiv.ofBijective σ_hom hσ_bij
  have hσ_α : σ ⟨U.α, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩ = (α' : U.K) := by
    change pb.lift (α' : U.K) hα'_min' ⟨U.α, _⟩ = (α' : U.K)
    rw [← hpb_gen, pb.lift_gen]
  have hσ_isom : ∀ x : U.K, ‖((σ x : U.K) : PadicAlgCl p)‖ = ‖(x : PadicAlgCl p)‖ := by
    intro x
    have hmin_σ : minpoly ℚ_[p] ((σ x : U.K) : PadicAlgCl p) = minpoly ℚ_[p] ((x : U.K) : PadicAlgCl p) := by
      change minpoly ℚ_[p] (U.K.val (σ x)) = minpoly ℚ_[p] (U.K.val x)
      rw [minpoly.algHom_eq (IntermediateField.val U.K) (IntermediateField.val U.K).injective (σ x),
        minpoly.algHom_eq (IntermediateField.val U.K) (IntermediateField.val U.K).injective x]
      exact minpoly.algHom_eq σ.toAlgHom σ.injective x
    rw [NormedAlgebra.norm_eq_spectralNorm ℚ_[p],
      NormedAlgebra.norm_eq_spectralNorm ℚ_[p],
      spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow (K := ℚ_[p]) (L := PadicAlgCl p),
      spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow (K := ℚ_[p]) (L := PadicAlgCl p),
      hmin_σ]
  refine ⟨σ, hσ_isom, ?_⟩
  intro x
  have hc_le1 : ∀ i : Fin r, ‖U.coords (x : U.K) i‖ ≤ 1 := fun i =>
    (Finset.le_sup' (fun j => ‖U.coords (x : U.K) j‖) (Finset.mem_univ i)).trans
      (by rw [← U.norm_K_eq_sup_coords]; exact x.2)
  let ci : Fin r → ℤ_[p] := fun i => ⟨U.coords (x : U.K) i, hc_le1 i⟩
  have hx_eq : (x : U.K) = ∑ i : Fin r, algebraMap ℚ_[p] U.K (ci i : ℚ_[p]) *
      (⟨U.α, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩ : U.K) ^ (i : ℕ) := by
    apply Subtype.ext
    simpa [ci] using U.coords_spec (x : U.K)
  have hσx_eq : σ (x : U.K) = ∑ i : Fin r, algebraMap ℚ_[p] U.K (ci i : ℚ_[p]) * (α' : U.K) ^ (i : ℕ) := by
    conv_lhs => rw [hx_eq]
    simp [map_sum, map_mul, map_pow, hσ_α]
  have hσx_OK : σ (x : U.K) ∈ U.OK := by
    change ‖((σ (x : U.K) : U.K) : PadicAlgCl p)‖ ≤ 1
    rw [hσ_isom]; exact x.2
  change ‖U.okVal (⟨σ (x : U.K), hσx_OK⟩ - x ^ p)‖ < 1
  rw [← U.residueHom_eq_zero_iff, map_sub, sub_eq_zero]
  have hα'_res : U.residueHom α' = (U.residueHom αOK) ^ p := by
    have h0 := (U.residueHom_eq_zero_iff (α' - αOK ^ p)).mpr hα'_close
    rw [map_sub, sub_eq_zero, map_pow] at h0
    exact h0
  have hx_OK_eq : x = ∑ i : Fin r, U.padicIntToOK (ci i) * αOK ^ (i : ℕ) := by
    apply Subtype.ext
    rw [hx_eq, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ => rfl
  have hσx_OK_eq : (⟨σ (x : U.K), hσx_OK⟩ : U.OK) =
      ∑ i : Fin r, U.padicIntToOK (ci i) * α' ^ (i : ℕ) := by
    apply Subtype.ext
    change σ (x : U.K) = _
    rw [hσx_eq, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ => rfl
  rw [hσx_OK_eq, hx_OK_eq, map_pow, map_sum, map_sum]
  have hfrob_sum : (∑ i : Fin r, U.residueHom (U.padicIntToOK (ci i) * αOK ^ (i : ℕ))) ^ p =
      ∑ i : Fin r, (U.residueHom (U.padicIntToOK (ci i) * αOK ^ (i : ℕ))) ^ p :=
    map_sum (frobenius k p) _ _
  rw [hfrob_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, mul_pow, hα'_res, ← pow_mul, mul_comm p (i : ℕ), pow_mul]
  congr 1
  have hcoef := congrArg (fun f : ℤ_[p] →+* k => f (ci i)) hres_comp
  simp only [RingHom.comp_apply] at hcoef
  rw [hcoef, ← map_pow, ZMod.pow_card]

end UnramifiedData

end UnramifiedExt

#print axioms prime_dvd_choose_prime_pow
#print axioms one_sub_X_mul_binomNegInv_pow
#print axioms exists_unique_binom_root
#print axioms norm_binom_root_linear_approx
#print axioms norm_pow_minpoly_natDegree_eq_norm_coeff_zero
#print axioms dvd_minpoly_natDegree_of_norm_rpow
#print axioms norm_eisenstein_adjoin_mem
#print axioms UnramifiedData.OK_isAdicComplete
#print axioms UnramifiedData.hensel_lift_simple
#print axioms UnramifiedData.exists_roots_of_unity
#print axioms UnramifiedData.exists_frobenius_aut

end Posed5837
