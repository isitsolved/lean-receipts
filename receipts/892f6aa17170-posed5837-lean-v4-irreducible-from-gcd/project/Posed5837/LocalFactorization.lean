import Mathlib
import Posed5837.Section1
import Posed5837.Section4_6
import Posed5837.LocalAndMain
import Posed5837.UnramifiedLocal

/-!
# Sections 2–4: Local Irreducibility Theory, Weierstrass Factorization, and the Congruence `q ∣ L * D - r`

This file connects the $p$-adic infrastructure in `UnramifiedLocal.lean` and the Weierstrass
preparation theorem in `LocalAndMain.lean` to the global factorization of the trinomial
`F(X) = X^(L * E + 1) - X^(L * E) - q^L` (where `q = p^H`, `Nat.Coprime E H`, `p ≡ 3 [MOD 4]`):

1. **Mod-$p$ & Real-Root Classification**: For any monic integral factorization `F = A * C`
   where `A` has no real roots, `A(1) = 1`, `C(1) = -q^L`, `A ≡ X^(deg A) (mod p)`, and
   `C ≡ X^(deg C - 1) * (X - 1) (mod p)`.
2. **$p$-adic Root Norm & Newton Polygon Degree/Constant-Term Theorem**: Every root `β ∈ PadicAlgCl p`
   of `A` satisfies `‖β‖ = p^(-H / E)`, forcing `A.natDegree = r * E` (`1 ≤ r < L`),
   `|A(0)| = q^r`, `C.natDegree = (L - r) * E + 1`, and `|C(0)| = q^(L - r)`.
3. **Weierstrass Local Factorization (Lemma 3, `¬ p ∣ L`)**: Over the unramified extension `K / ℚ_[p]`
   containing the `2L`-th roots of unity, `F` factors into `(X - β₀) * ∏_{ζ^L = -1} W_ζ`, where each
   `W_ζ ∈ 𝒪_K[X]` has degree `E`, is irreducible over `K`, and satisfies
   `W_ζ(0) ≡ -ζ q (mod q^2)`, `W_ζ'(0) ≡ -ζ q / L (mod q^2)`, `coeff (E - 1) W_ζ ≡ 0 (mod q)`.
   Consequently, `A = ∏_{ζ ∈ S} W_ζ` for a Frobenius-invariant subset `S` of size `r`,
   `D = -A_{d-1} + A_1 / A_0` is an integer satisfying `(q : ℤ) ∣ L * D - r`,
   and for `L = 2` (`b = 1`) no proper factor exists while for `L = 4` (`b = 2`) we have `r = 2`.
-/

noncomputable section
open Polynomial Finset BigOperators

namespace Posed5837

/-! ### Part 1: Mod-`p` and Real-Root Factor Classification -/

/-- If `F(X) = X^(N+1) - X^N - p^M` (`p` prime, `N` positive even, `M ≥ 1`) factors as
`A * C` in `ℤ[X]` with `A, C` monic, then one of the two factors has no real roots. -/
theorem exists_factor_without_real_roots {p N M : ℕ} (hp : Nat.Prime p)
    (hNpos : 0 < N) (hNeven : Even N) (_hM : 1 ≤ M)
    {A C : ℤ[X]} (_hAm : A.Monic) (_hCm : C.Monic)
    (hfac : A * C = X ^ (N + 1) - X ^ N - Polynomial.C ((p : ℤ) ^ M)) :
    (∀ x : ℝ, (A.map (Int.castRingHom ℝ)).eval x ≠ 0) ∨
    (∀ x : ℝ, (C.map (Int.castRingHom ℝ)).eval x ≠ 0) := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  have hfacR : (A.map (Int.castRingHom ℝ)) * (C.map (Int.castRingHom ℝ)) =
      X ^ (N + 1) - X ^ N - Polynomial.C (((p : ℝ) ^ M)) := by
    have h := congrArg (Polynomial.map (Int.castRingHom ℝ)) hfac
    simpa [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C] using h
  have hfx : x ^ (N + 1) - x ^ N - (p : ℝ) ^ M = 0 := by
    have h := congrArg (Polynomial.eval x) hfacR
    simp only [eval_mul, hx, zero_mul, eval_sub, eval_pow, eval_X, eval_C] at h
    exact h.symm
  have hfy : y ^ (N + 1) - y ^ N - (p : ℝ) ^ M = 0 := by
    have h := congrArg (Polynomial.eval y) hfacR
    simp only [eval_mul, hy, mul_zero, eval_sub, eval_pow, eval_X, eval_C] at h
    exact h.symm
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ M := pow_pos (by exact_mod_cast hp.pos) M
  have hxy : x = y := trinomial_real_root_unique hNpos hNeven hp_pos hfx hfy
  subst hxy
  have hderiv0 : (X ^ (N + 1) - X ^ N - Polynomial.C ((p : ℝ) ^ M)).derivative.eval x = 0 := by
    rw [← hfacR, derivative_mul, eval_add, eval_mul, eval_mul, hx, hy, mul_zero, zero_mul, add_zero]
  have hderiv_eq : (X ^ (N + 1) - X ^ N - Polynomial.C ((p : ℝ) ^ M)).derivative.eval x =
      ((N + 1 : ℝ) * x ^ N - (N : ℝ) * x ^ (N - 1)) := by
    simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero,
      eval_sub, eval_mul, eval_C, eval_pow, eval_X]
    push_cast; ring
  rw [hderiv_eq] at hderiv0
  have hx_gt1 : 1 < x := by
    by_contra hle; push Not at hle
    linarith [trinomial_neg_of_le_one hNeven hp_pos hle]
  have hx_ne0 : x ≠ 0 := by linarith
  have hfac_d : (N + 1 : ℝ) * x ^ N - (N : ℝ) * x ^ (N - 1) =
      x ^ (N - 1) * ((N + 1 : ℝ) * x - (N : ℝ)) := by
    have hpow : x ^ N = x ^ (N - 1) * x := by
      rw [← pow_succ, Nat.sub_add_cancel hNpos]
    rw [hpow]; ring
  rw [hfac_d] at hderiv0
  have hlin0 : (N + 1 : ℝ) * x - (N : ℝ) = 0 :=
    (mul_eq_zero.mp hderiv0).resolve_left (pow_ne_zero _ hx_ne0)
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  nlinarith

/-- Mod-`p` and `X = 1` classification for the factor `A` without real roots of
`X^(N+1) - X^N - p^M` (`p ≥ 3` prime, `M ≥ 1`):
`A(1) = 1`, `C(1) = -p^M`, `A ≡ X^(deg A) (mod p)`, and `C ≡ X^(deg C - 1) * (X - 1) (mod p)`. -/
theorem trinomial_factor_signs_and_eval_one {p N M : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hM : 1 ≤ M) {A C : ℤ[X]} (hAm : A.Monic) (hCm : C.Monic)
    (hA_no : ∀ x : ℝ, (A.map (Int.castRingHom ℝ)).eval x ≠ 0)
    (hfac : A * C = X ^ (N + 1) - X ^ N - Polynomial.C ((p : ℤ) ^ M)) :
    A.eval 1 = 1 ∧ C.eval 1 = -((p : ℤ) ^ M) ∧
    A.map (Int.castRingHom (ZMod p)) = X ^ A.natDegree ∧
    C.map (Int.castRingHom (ZMod p)) = X ^ (C.natDegree - 1) * (X - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  let Abar : (ZMod p)[X] := A.map (Int.castRingHom (ZMod p))
  let Cbar : (ZMod p)[X] := C.map (Int.castRingHom (ZMod p))
  have hAm_bar : Abar.Monic := hAm.map _
  have hCm_bar : Cbar.Monic := hCm.map _
  have hAd_bar : Abar.natDegree = A.natDegree := hAm.natDegree_map _
  have hCd_bar : Cbar.natDegree = C.natDegree := hCm.natDegree_map _
  have hfac_bar : Abar * Cbar = X ^ N * (X - 1) := by
    have h := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hfac
    have hp0_C : Polynomial.map (Int.castRingHom (ZMod p)) (Polynomial.C ((p : ℤ) ^ M)) = 0 := by
      rw [Polynomial.map_C]
      simp [zero_pow (by omega : M ≠ 0)]
    have hmul_rhs : (X : (ZMod p)[X]) ^ (N + 1) - X ^ N = X ^ N * (X - 1) := by
      rw [pow_succ]; ring
    simpa [Abar, Cbar, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, hp0_C, hmul_rhs, zero_pow (by omega : M ≠ 0)] using h
  have hX1_prime : Prime (X - 1 : (ZMod p)[X]) :=
    (Polynomial.irreducible_X_sub_C (1 : ZMod p)).prime
  have hX1_dvd : (X - 1 : (ZMod p)[X]) ∣ Abar * Cbar := ⟨X ^ N, by rw [hfac_bar, mul_comm]⟩
  have monic_dvd_X_pow : ∀ P : (ZMod p)[X], P.Monic → P ∣ X ^ N → P = X ^ P.natDegree := by
    intro P hPm hdvd
    rcases (dvd_prime_pow Polynomial.prime_X N).mp hdvd with ⟨k, _, hk_assoc⟩
    rcases hk_assoc with ⟨u, hu⟩
    have hu_C : (u : (ZMod p)[X]) = Polynomial.C ((u : (ZMod p)[X]).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit u.isUnit)
    have hlc : (u : (ZMod p)[X]).coeff 0 = 1 := by
      have h1 := congrArg Polynomial.leadingCoeff hu
      rw [hu_C, leadingCoeff_mul, hPm.leadingCoeff, one_mul, leadingCoeff_C, leadingCoeff_X_pow] at h1
      exact h1
    have hu1 : (u : (ZMod p)[X]) = 1 := by rw [hu_C, hlc, map_one]
    have hPeq : P = X ^ k := by rw [← hu, hu1, mul_one]
    have hk_eq : k = P.natDegree := by rw [hPeq, natDegree_X_pow]
    rw [← hk_eq]; exact hPeq
  have hA1_pos : (0 : ℤ) < A.eval 1 := by
    have hposR : (0 : ℝ) < (A.map (Int.castRingHom ℝ)).eval 1 :=
      monic_eval_pos_of_no_real_roots (hAm.map _) hA_no 1
    have hev : ((A.eval 1 : ℤ) : ℝ) = (A.map (Int.castRingHom ℝ)).eval 1 := by
      simp [Polynomial.eval_map]
    have : (0 : ℝ) < ((A.eval 1 : ℤ) : ℝ) := by linarith
    exact_mod_cast this
  have hprod1 : A.eval 1 * C.eval 1 = -((p : ℤ) ^ M) := by
    have h := congrArg (Polynomial.eval 1) hfac
    simpa [eval_mul, eval_sub, eval_pow, eval_X, eval_C] using h
  rcases hX1_prime.dvd_or_dvd hX1_dvd with hX1_A | hX1_C
  · exfalso
    rcases hX1_A with ⟨Q, hQ⟩
    have hCbar_dvd : Cbar ∣ X ^ N := by
      refine ⟨Q, ?_⟩
      have h1 : (X - 1 : (ZMod p)[X]) * (Q * Cbar) = (X - 1 : (ZMod p)[X]) * X ^ N := by
        calc (X - 1 : (ZMod p)[X]) * (Q * Cbar) = ((X - 1) * Q) * Cbar := by ring
          _ = Abar * Cbar := by rw [← hQ]
          _ = X ^ N * (X - 1) := hfac_bar
          _ = (X - 1) * X ^ N := by ring
      exact (mul_left_cancel₀ hX1_prime.ne_zero h1).symm.trans (mul_comm Q Cbar)
    have hCbar_eq : Cbar = X ^ Cbar.natDegree := monic_dvd_X_pow Cbar hCm_bar hCbar_dvd
    have hC1_mod : ((C.eval 1 : ℤ) : ZMod p) = 1 := by
      have h1 : Cbar.eval 1 = 1 := by rw [hCbar_eq]; simp
      have h2 : Cbar.eval 1 = ((C.eval 1 : ℤ) : ZMod p) := by
        simp [Cbar, Polynomial.eval_map]
      exact h2.symm.trans h1
    have hC1_neg : C.eval 1 < 0 := by
      have hpM_pos : (0 : ℤ) < (p : ℤ) ^ M := pow_pos (by exact_mod_cast hp.pos) M
      nlinarith
    have hC1_dvd : (C.eval 1).natAbs ∣ p ^ M := by
      have h1 : (A.eval 1).natAbs * (C.eval 1).natAbs = p ^ M := by
        have := congrArg Int.natAbs hprod1
        simpa [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_pow] using this
      exact ⟨(A.eval 1).natAbs, by linarith⟩
    rcases (Nat.dvd_prime_pow hp).mp hC1_dvd with ⟨t, _, ht⟩
    have hC1_eq : C.eval 1 = -((p : ℤ) ^ t) := by
      have h1 : ((C.eval 1).natAbs : ℤ) = (p : ℤ) ^ t := by exact_mod_cast ht
      rcases Int.natAbs_eq (C.eval 1) with h | h <;> linarith
    rw [hC1_eq, Int.cast_neg, Int.cast_pow, Int.cast_natCast] at hC1_mod
    cases t with
    | zero =>
      simp only [pow_zero] at hC1_mod
      have h2_0 : (2 : ZMod p) = 0 := by
        have : (1 : ZMod p) + 1 = 0 := by
          calc (1 : ZMod p) + 1 = (-1 : ZMod p) + 1 := by rw [hC1_mod]
            _ = 0 := neg_add_cancel 1
        simpa [one_add_one_eq_two] using this
      have hp_dvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2_0
      have := Nat.le_of_dvd (by norm_num) hp_dvd2
      omega
    | succ t' =>
      rw [ZMod.natCast_self, zero_pow (Nat.succ_ne_zero t'), neg_zero] at hC1_mod
      exact zero_ne_one hC1_mod
  · rcases hX1_C with ⟨Q, hQ⟩
    have hAbar_dvd : Abar ∣ X ^ N := by
      refine ⟨Q, ?_⟩
      have h1 : (X - 1 : (ZMod p)[X]) * (Abar * Q) = (X - 1 : (ZMod p)[X]) * X ^ N := by
        calc (X - 1 : (ZMod p)[X]) * (Abar * Q) = Abar * ((X - 1) * Q) := by ring
          _ = Abar * Cbar := by rw [← hQ]
          _ = X ^ N * (X - 1) := hfac_bar
          _ = (X - 1) * X ^ N := by ring
      exact (mul_left_cancel₀ hX1_prime.ne_zero h1).symm
    have hAbar_eq : Abar = X ^ A.natDegree := by
      rw [← hAd_bar]; exact monic_dvd_X_pow Abar hAm_bar hAbar_dvd
    have hA1_mod : (p : ℤ) ∣ A.eval 1 - 1 := by
      have h1 : Abar.eval 1 = 1 := by rw [hAbar_eq]; simp
      have h2 : Abar.eval 1 = ((A.eval 1 : ℤ) : ZMod p) := by
        simp [Abar, Polynomial.eval_map]
      have h3 : ((A.eval 1 - 1 : ℤ) : ZMod p) = 0 := by
        rw [Int.cast_sub, Int.cast_one, ← h2, h1, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (A.eval 1 - 1) p).mp h3
    have hA1_eq1 : A.eval 1 = 1 := factor_eval_one_eq_one hp hAm hA_no hfac hA1_mod
    have hC1_eq : C.eval 1 = -((p : ℤ) ^ M) := by rw [hA1_eq1, one_mul] at hprod1; exact hprod1
    have hCbar_eq : Cbar = X ^ (C.natDegree - 1) * (X - 1) := by
      have hQ_dvd : Q ∣ X ^ N := ⟨Abar, by
        have h1 : (X - 1 : (ZMod p)[X]) * (Abar * Q) = (X - 1 : (ZMod p)[X]) * X ^ N := by
          calc (X - 1 : (ZMod p)[X]) * (Abar * Q) = Abar * ((X - 1) * Q) := by ring
            _ = Abar * Cbar := by rw [← hQ]
            _ = X ^ N * (X - 1) := hfac_bar
            _ = (X - 1) * X ^ N := by ring
        exact (mul_left_cancel₀ hX1_prime.ne_zero h1).symm.trans (mul_comm Abar Q)⟩
      have hX1_m : (X - 1 : (ZMod p)[X]).Monic := by simpa using monic_X_sub_C (1 : ZMod p)
      have hX1_deg : (X - 1 : (ZMod p)[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ZMod p)
      have hQ_monic : Q.Monic := by
        have h1 : ((X - 1 : (ZMod p)[X]) * Q).leadingCoeff = 1 := by rw [← hQ]; exact hCm_bar.leadingCoeff
        rw [leadingCoeff_mul, hX1_m.leadingCoeff, one_mul] at h1
        exact h1
      have hQ_eq : Q = X ^ Q.natDegree := monic_dvd_X_pow Q hQ_monic hQ_dvd
      have hQ_deg : Q.natDegree = C.natDegree - 1 := by
        have hdeg := congrArg Polynomial.natDegree hQ
        rw [natDegree_mul hX1_m.ne_zero hQ_monic.ne_zero, hX1_deg, hCd_bar] at hdeg
        omega
      rw [hQ, hQ_eq, hQ_deg, mul_comm]
    exact ⟨hA1_eq1, hC1_eq, hAbar_eq, hCbar_eq⟩

/-! ### Part 2: `p`-adic Root Norms, Degree Divisibility, and `|A(0)| = q^r` -/

/-- If `A : ℤ[X]` is monic with `A ≡ X^d (mod p)` and `aeval β (A.map _) = 0`, then `‖β‖ < 1`. -/
lemma norm_lt_one_of_root_mod_X_pow {p : ℕ} [hp : Fact p.Prime]
    {A : ℤ[X]} (hAm : A.Monic)
    (hAbar : A.map (Int.castRingHom (ZMod p)) = X ^ A.natDegree)
    {β : PadicAlgCl p} (hβ : aeval β (A.map (Int.castRingHom ℚ_[p])) = 0) :
    ‖β‖ < 1 := by
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  by_contra hge
  push Not at hge
  have hcoeff_le : ∀ k < A.natDegree, ‖((A.coeff k : ℚ_[p]) : PadicAlgCl p)‖ ≤ (p : ℝ)⁻¹ := by
    intro k hk
    have hk0 : ((A.coeff k : ℤ) : ZMod p) = 0 := by
      have h1 := congrArg (fun P => P.coeff k) hAbar
      rw [coeff_map, coeff_X_pow, if_neg (ne_of_lt hk)] at h1
      exact h1
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hk0 with ⟨t, ht⟩
    rw [ht, Int.cast_mul, Int.cast_natCast, map_mul, norm_mul,
      PadicAlgCl.norm_extends, Padic.norm_p]
    have ht_le1 : ‖((t : ℚ_[p]) : PadicAlgCl p)‖ ≤ 1 := by
      rw [show ((t : ℚ_[p]) : PadicAlgCl p) = (((t : ℤ_[p]) : ℚ_[p]) : PadicAlgCl p) by simp,
        PadicAlgCl.norm_extends]
      exact PadicInt.norm_le_one _
    exact mul_le_of_le_one_right (by positivity) ht_le1
  have hlead : β ^ A.natDegree = -(∑ k ∈ Finset.range A.natDegree,
      ((A.coeff k : ℚ_[p]) : PadicAlgCl p) * β ^ k) := by
    have hev := hβ
    rw [aeval_eq_sum_range, hAm.natDegree_map _, Finset.sum_range_succ] at hev
    have hlc : (A.map (Int.castRingHom ℚ_[p])).coeff A.natDegree = 1 := by
      rw [coeff_map, hAm.coeff_natDegree, map_one]
    rw [hlc, one_smul] at hev
    have hsum_eq : ∑ x ∈ Finset.range A.natDegree,
        (A.map (Int.castRingHom ℚ_[p])).coeff x • β ^ x =
        ∑ k ∈ Finset.range A.natDegree, ((A.coeff k : ℚ_[p]) : PadicAlgCl p) * β ^ k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [coeff_map, Algebra.smul_def]; rfl
    rw [hsum_eq] at hev
    exact eq_neg_of_add_eq_zero_right hev
  have hnorm_le : ‖β‖ ^ A.natDegree ≤ (p : ℝ)⁻¹ * ‖β‖ ^ A.natDegree := by
    calc ‖β‖ ^ A.natDegree = ‖β ^ A.natDegree‖ := (norm_pow _ _).symm
      _ = ‖∑ k ∈ Finset.range A.natDegree,
            ((A.coeff k : ℚ_[p]) : PadicAlgCl p) * β ^ k‖ := by rw [hlead, norm_neg]
      _ ≤ (p : ℝ)⁻¹ * ‖β‖ ^ A.natDegree := by
          refine norm_finset_sum_le_of_forall _ _ (by positivity) fun k hk => ?_
          rw [norm_mul, norm_pow]
          have hk_lt : k < A.natDegree := Finset.mem_range.mp hk
          have hpow_le : ‖β‖ ^ k ≤ ‖β‖ ^ A.natDegree := pow_le_pow_right₀ hge hk_lt.le
          exact mul_le_mul (hcoeff_le k hk_lt) hpow_le (by positivity) (by positivity)
  have hpos : (0 : ℝ) < ‖β‖ ^ A.natDegree := pow_pos (by linarith) _
  have hpinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
  nlinarith

/-- If `P : U.OK[X]` is monic with `∀ k < P.natDegree, (p : U.OK) ∣ P.coeff k`, then every
root `β ∈ PadicAlgCl p` of `P` has `‖β‖ < 1`. -/
lemma norm_lt_one_of_distinguished_root {p r : ℕ} [hp : Fact p.Prime] (U : UnramifiedData p r)
    {P : U.OK[X]} (hPm : P.Monic)
    (hPdist : ∀ k < P.natDegree, (p : U.OK) ∣ P.coeff k)
    {β : PadicAlgCl p} (hβ : Polynomial.eval₂ U.okVal β P = 0) :
    ‖β‖ < 1 := by
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  by_contra hge
  push Not at hge
  have hcoeff_le : ∀ k < P.natDegree, ‖U.okVal (P.coeff k)‖ ≤ (p : ℝ)⁻¹ := by
    intro k hk
    rcases hPdist k hk with ⟨t, ht⟩
    rw [ht, map_mul, norm_mul, U.okVal_p_norm]
    exact mul_le_of_le_one_right (by positivity) t.2
  have hlead : β ^ P.natDegree = -(∑ k ∈ Finset.range P.natDegree,
      U.okVal (P.coeff k) * β ^ k) := by
    have hev := hβ
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hPm.coeff_natDegree, map_one, one_mul] at hev
    exact eq_neg_of_add_eq_zero_right hev
  have hnorm_le : ‖β‖ ^ P.natDegree ≤ (p : ℝ)⁻¹ * ‖β‖ ^ P.natDegree := by
    calc ‖β‖ ^ P.natDegree = ‖β ^ P.natDegree‖ := (norm_pow _ _).symm
      _ = ‖∑ k ∈ Finset.range P.natDegree, U.okVal (P.coeff k) * β ^ k‖ := by rw [hlead, norm_neg]
      _ ≤ (p : ℝ)⁻¹ * ‖β‖ ^ P.natDegree := by
          refine norm_finset_sum_le_of_forall _ _ (by positivity) fun k hk => ?_
          rw [norm_mul, norm_pow]
          have hk_lt : k < P.natDegree := Finset.mem_range.mp hk
          have hpow_le : ‖β‖ ^ k ≤ ‖β‖ ^ P.natDegree := pow_le_pow_right₀ hge hk_lt.le
          exact mul_le_mul (hcoeff_le k hk_lt) hpow_le (by positivity) (by positivity)
  have hpos : (0 : ℝ) < ‖β‖ ^ P.natDegree := pow_pos (by linarith) _
  have hpinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
  nlinarith

/-- Any root `β ∈ PadicAlgCl p` of `X^(L*E+1) - X^(L*E) - (p^H)^L` with `‖β‖ < 1` has
`‖β‖ = p^(-H / E)`. -/
lemma norm_trinomial_small_root {p L E H : ℕ} [hp : Fact p.Prime]
    (hL : 1 ≤ L) (hE : 1 ≤ E)
    {β : PadicAlgCl p} (hβ_lt1 : ‖β‖ < 1)
    (hFβ : β ^ (L * E + 1) - β ^ (L * E) = (((p : ℤ) ^ H) ^ L : PadicAlgCl p)) :
    ‖β‖ = (p : ℝ) ^ (-(H : ℝ) / (E : ℝ)) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hfac_β : β ^ (L * E) * (β - 1) = (((p : ℤ) ^ H) ^ L : PadicAlgCl p) := by
    rw [← hFβ, pow_succ]; ring
  have hsub1 : ‖β - 1‖ = 1 := by
    rw [← neg_sub, norm_neg]
    simpa using norm_sub_eq_left_of_lt (show ‖β‖ < ‖(1 : PadicAlgCl p)‖ by simpa using hβ_lt1)
  have hnorm_pow : ‖β‖ ^ (L * E) = (p : ℝ) ^ (-(H * L : ℕ) : ℝ) := by
    have hn := congrArg norm hfac_β
    rw [norm_mul, norm_pow, hsub1, mul_one] at hn
    rw [hn, show (((p : ℤ) ^ H) ^ L : PadicAlgCl p) = (((p : ℚ_[p]) : PadicAlgCl p)) ^ (H * L) by
      rw [← pow_mul]; push_cast; rfl]
    rw [norm_pow, PadicAlgCl.norm_extends, Padic.norm_p, inv_pow,
      Real.rpow_neg hp_pos.le, Real.rpow_natCast]
  have hpow_eq : ‖β‖ ^ (L * E) = ((p : ℝ) ^ (-(H : ℝ) / (E : ℝ))) ^ (L * E) := by
    rw [hnorm_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    congr 1; have hE_ne : (E : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hE_ne]
  exact (pow_left_inj₀ (norm_nonneg β) (Real.rpow_nonneg hp_pos.le _) (by nlinarith)).mp hpow_eq

/-- Mapping a polynomial by a ring equivalence preserves irreducibility. -/
private lemma irreducible_map_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {P : R[X]} (hP : Irreducible P) : Irreducible (P.map e.toRingHom) := by
  have hcomp1 : e.symm.toRingHom.comp e.toRingHom = RingHom.id R := by ext x; simp
  have hcomp2 : e.toRingHom.comp e.symm.toRingHom = RingHom.id S := by ext x; simp
  refine ⟨fun hu => hP.not_isUnit ?_, fun a b hab => ?_⟩
  · have := hu.map (Polynomial.mapRingHom e.symm.toRingHom)
    simpa [Polynomial.map_map, hcomp1] using this
  · have hab' := congrArg (Polynomial.map e.symm.toRingHom) hab
    simp only [Polynomial.map_map, Polynomial.map_mul, hcomp1, Polynomial.map_id] at hab'
    rcases hP.isUnit_or_isUnit hab' with ha | hb
    · left; simpa [Polynomial.map_map, hcomp2] using ha.map (Polynomial.mapRingHom e.toRingHom)
    · right; simpa [Polynomial.map_map, hcomp2] using hb.map (Polynomial.mapRingHom e.toRingHom)

/-- **Newton Polygon Degree & Constant-Term Theorem**: For `A * C = X^(L*E+1) - X^(L*E) - q^L`
(`q = p^H`, `Nat.Coprime E H`, `A ≡ X^(deg A) (mod p)`), there exists `1 ≤ r < L` such that
`A.natDegree = r * E`, `|A(0)| = q^r`, `C.natDegree = (L - r) * E + 1`, and `|C(0)| = q^(L - r)`. -/
theorem trinomial_factor_deg_and_const {p L E H : ℕ} [hp : Fact p.Prime]
    (hL : 2 ≤ L) (hE : 1 ≤ E) (hH : 1 ≤ H) (hcop : Nat.Coprime E H)
    {A C : ℤ[X]} (hAm : A.Monic) (hCm : C.Monic)
    (hA_deg1 : 1 ≤ A.natDegree) (hC_deg1 : 1 ≤ C.natDegree)
    (hAbar : A.map (Int.castRingHom (ZMod p)) = X ^ A.natDegree)
    (hfac : A * C = X ^ (L * E + 1) - X ^ (L * E) - Polynomial.C (((p : ℤ) ^ H) ^ L)) :
    ∃ r : ℕ, 1 ≤ r ∧ r < L ∧
      A.natDegree = r * E ∧
      (A.eval 0).natAbs = (p ^ H) ^ r ∧
      C.natDegree = (L - r) * E + 1 ∧
      (C.eval 0).natAbs = (p ^ H) ^ (L - r) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hroot_norm : ∀ β : PadicAlgCl p, aeval β (A.map (Int.castRingHom ℚ_[p])) = 0 →
      ‖β‖ = (p : ℝ) ^ (-(H : ℝ) / (E : ℝ)) := by
    intro β hβ
    have hβ_lt1 := norm_lt_one_of_root_mod_X_pow hAm hAbar hβ
    have hFβ : β ^ (L * E + 1) - β ^ (L * E) = (((p : ℤ) ^ H) ^ L : PadicAlgCl p) := by
      have hfacQ := congrArg (Polynomial.map (Int.castRingHom ℚ_[p])) hfac
      have hev := congrArg (aeval β) hfacQ
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C, map_mul, map_sub, map_pow, aeval_X, aeval_C, hβ, zero_mul] at hev
      exact sub_eq_zero.mp (by simpa using hev.symm)
    exact norm_trinomial_small_root (by omega) hE hβ_lt1 hFβ
  have hdvd_deg : ∀ P : ℚ_[p][X], P.Monic → P ∣ A.map (Int.castRingHom ℚ_[p]) → E ∣ P.natDegree := by
    intro P hPm hPdvd
    induction hn : P.natDegree using Nat.strong_induction_on generalizing P with
    | h n ih =>
      by_cases h0 : n = 0
      · rw [h0]; exact dvd_zero E
      · have hdeg_pos : 0 < P.degree := by
          rw [Polynomial.degree_eq_natDegree hPm.ne_zero, hn]; exact_mod_cast (Nat.pos_of_ne_zero h0)
        obtain ⟨β, hβ⟩ := IsAlgClosed.exists_aeval_eq_zero (PadicAlgCl p) P (ne_of_gt hdeg_pos)
        have hβA : aeval β (A.map (Int.castRingHom ℚ_[p])) = 0 := by
          rcases hPdvd with ⟨Q, hQ⟩
          rw [hQ, map_mul, hβ, zero_mul]
        have hβ_norm := hroot_norm β hβA
        have hmp_dvd : minpoly ℚ_[p] β ∣ P := minpoly.dvd ℚ_[p] β hβ
        have hmp_monic : (minpoly ℚ_[p] β).Monic :=
          minpoly.monic (Algebra.IsAlgebraic.isAlgebraic β).isIntegral
        let K0 : IntermediateField ℚ_[p] (PadicAlgCl p) := ⊥
        have hK0_vals : ∀ y : K0, y ≠ 0 → ∃ z : ℤ, ‖(y : PadicAlgCl p)‖ = (p : ℝ) ^ ((z : ℝ) / ((1 : ℕ) : ℝ)) := by
          intro y hy
          rcases IntermediateField.mem_bot.mp y.2 with ⟨c, hc⟩
          have hc_ne : c ≠ 0 := fun h0 => hy (Subtype.ext (by rw [← hc, h0, map_zero]; rfl))
          refine ⟨-c.valuation, ?_⟩
          rw [← hc, PadicAlgCl.norm_extends, Padic.norm_eq_zpow_neg_valuation hc_ne]
          rw [Nat.cast_one, div_one, Real.rpow_intCast]
        have hE_dvd_mpK0 : E ∣ (minpoly K0 β).natDegree := by
          have hnorm' : ‖β‖ = (p : ℝ) ^ (-(H : ℝ) / ((1 * E : ℕ) : ℝ)) := by
            simpa using hβ_norm
          exact dvd_minpoly_natDegree_of_norm_rpow K0 (d₀ := 1) (D := E) (a := H)
            le_rfl hE hcop.symm hK0_vals hnorm'
        have hmp_eq : (minpoly K0 β).natDegree = (minpoly ℚ_[p] β).natDegree := by
          let e : ℚ_[p] ≃ₐ[ℚ_[p]] K0 := (IntermediateField.botEquiv ℚ_[p] (PadicAlgCl p)).symm
          have h1 : (minpoly ℚ_[p] β).map (e : ℚ_[p] →+* K0) = minpoly K0 β := by
            apply minpoly.eq_of_irreducible_of_monic
            · exact irreducible_map_ringEquiv e.toRingEquiv
                (minpoly.irreducible (Algebra.IsAlgebraic.isAlgebraic β).isIntegral)
            · rw [aeval_def, eval₂_map]
              have hcomp : (algebraMap K0 (PadicAlgCl p)).comp (e : ℚ_[p] →+* K0) =
                  algebraMap ℚ_[p] (PadicAlgCl p) := by ext z; rfl
              rw [hcomp]
              exact minpoly.aeval ℚ_[p] β
            · exact hmp_monic.map _
          rw [← h1, hmp_monic.natDegree_map]
        have hE_dvd_mp : E ∣ (minpoly ℚ_[p] β).natDegree := hmp_eq ▸ hE_dvd_mpK0
        rcases hmp_dvd with ⟨Q, hQ⟩
        have hQ_monic : Q.Monic := by
          have h1 := congrArg Polynomial.leadingCoeff hQ
          rw [hPm.leadingCoeff, leadingCoeff_mul, hmp_monic.leadingCoeff, one_mul] at h1
          exact h1.symm
        have hdeg_add : P.natDegree = (minpoly ℚ_[p] β).natDegree + Q.natDegree := by
          rw [hQ, natDegree_mul hmp_monic.ne_zero hQ_monic.ne_zero]
        have hmp_pos : 0 < (minpoly ℚ_[p] β).natDegree :=
          minpoly.natDegree_pos (Algebra.IsAlgebraic.isAlgebraic β).isIntegral
        have hE_dvd_Q : E ∣ Q.natDegree :=
          ih Q.natDegree (by omega) Q hQ_monic (dvd_trans ⟨minpoly ℚ_[p] β, by rw [hQ, mul_comm]⟩ hPdvd) rfl
        rw [← hn, hdeg_add]
        exact dvd_add hE_dvd_mp hE_dvd_Q
  have hE_dvd_A : E ∣ A.natDegree := by
    have h1 := hdvd_deg (A.map (Int.castRingHom ℚ_[p])) (hAm.map _) dvd_rfl
    rwa [hAm.natDegree_map _] at h1
  rcases hE_dvd_A with ⟨r, hr_eq⟩
  have hdeg_sum : A.natDegree + C.natDegree = L * E + 1 := by
    have h1 := congrArg Polynomial.natDegree hfac
    rw [natDegree_mul hAm.ne_zero hCm.ne_zero] at h1
    have hF_deg : (X ^ (L * E + 1) - X ^ (L * E) - Polynomial.C (((p : ℤ) ^ H) ^ L)).natDegree = L * E + 1 := by
      have hsub : (X ^ (L * E) + Polynomial.C (((p : ℤ) ^ H) ^ L) : ℤ[X]).natDegree <
          (X ^ (L * E + 1) : ℤ[X]).natDegree := by
        rw [natDegree_X_pow]
        have hle1 : (X ^ (L * E) : ℤ[X]).natDegree ≤ L * E := by rw [natDegree_X_pow]
        have hle2 : (Polynomial.C (((p : ℤ) ^ H) ^ L) : ℤ[X]).natDegree ≤ L * E := by
          rw [natDegree_C]; omega
        exact (natDegree_add_le _ _).trans_lt (by omega)
      rw [show (X ^ (L * E + 1) - X ^ (L * E) - Polynomial.C (((p : ℤ) ^ H) ^ L) : ℤ[X]) =
          X ^ (L * E + 1) - (X ^ (L * E) + Polynomial.C (((p : ℤ) ^ H) ^ L)) by ring]
      rw [natDegree_sub_eq_left_of_natDegree_lt hsub, natDegree_X_pow]
    omega
  have hr1 : 1 ≤ r := by nlinarith
  have hrL : r < L := by
    by_contra hge; push Not at hge
    have : L * E ≤ A.natDegree := by rw [hr_eq]; nlinarith
    have hC1 : C.natDegree = 1 := by omega
    have hC_eq : C = X + Polynomial.C (C.coeff 0) := by
      have h1 := Polynomial.eq_X_add_C_of_natDegree_le_one (by omega : C.natDegree ≤ 1)
      rw [show C.coeff 1 = 1 by rw [← hC1]; exact hCm.coeff_natDegree, map_one, one_mul] at h1
      exact h1
    have hC0_dvd : (C.coeff 0).natAbs ∣ (p ^ H) ^ L := by
      have h0 := congrArg (Polynomial.eval 0) hfac
      simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_C, zero_pow (by nlinarith : L * E + 1 ≠ 0),
        zero_pow (by nlinarith : L * E ≠ 0), sub_self, zero_sub] at h0
      have habs := congrArg Int.natAbs h0
      simp only [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_natCast] at habs
      exact ⟨(A.eval 0).natAbs, by rw [Polynomial.coeff_zero_eq_eval_zero, mul_comm]; exact habs.symm⟩
    have hC1_dvd : (1 + C.coeff 0).natAbs ∣ (p ^ H) ^ L := by
      have h1 := congrArg (Polynomial.eval 1) hfac
      simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_C, one_pow, sub_self, zero_sub] at h1
      have hC1_val : C.eval 1 = 1 + C.coeff 0 := by rw [hC_eq]; simp
      rw [hC1_val] at h1
      have habs := congrArg Int.natAbs h1
      simp only [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_natCast] at habs
      exact ⟨(A.eval 1).natAbs, by linarith⟩
    rw [← pow_mul] at hC0_dvd hC1_dvd
    rcases (Nat.dvd_prime_pow hp.out).mp hC0_dvd with ⟨a0, _, ha0⟩
    rcases (Nat.dvd_prime_pow hp.out).mp hC1_dvd with ⟨a1, _, ha1⟩
    have ha_zero : a0 = 0 ∨ a1 = 0 := by
      by_contra hboth; push Not at hboth
      have hd0 : (p : ℤ) ∣ C.coeff 0 :=
        Int.natCast_dvd.mpr (by rw [ha0]; exact dvd_pow_self p hboth.1)
      have hd1 : (p : ℤ) ∣ 1 + C.coeff 0 :=
        Int.natCast_dvd.mpr (by rw [ha1]; exact dvd_pow_self p hboth.2)
      have hd_one : (p : ℤ) ∣ 1 := by have := dvd_sub hd1 hd0; simpa using this
      exact hp.out.not_dvd_one (Int.natCast_dvd_natCast.mp hd_one)
    rcases ha_zero with h0 | h1
    · rw [h0, pow_zero] at ha0
      have hc_cases : C.coeff 0 = 1 ∨ C.coeff 0 = -1 := by omega
      rcases hc_cases with hc1 | hcm1
      · have hF_m1 : (X ^ (L * E + 1) - X ^ (L * E) - Polynomial.C (((p : ℤ) ^ H) ^ L)).eval (-1) = 0 := by
          rw [← hfac, eval_mul, hC_eq, hc1]; simp
        simp only [eval_sub, eval_pow, eval_X, eval_C] at hF_m1
        by_cases hev : Even (L * E)
        · have h1 : (-1 : ℤ) ^ (L * E) = 1 := hev.neg_one_pow
          have h2 : (-1 : ℤ) ^ (L * E + 1) = -1 := by rw [pow_succ, h1]; ring
          rw [h1, h2] at hF_m1
          have hpHL_pos : (0 : ℤ) < ((p : ℤ) ^ H) ^ L := pow_pos (pow_pos (by exact_mod_cast hp.out.pos) H) L
          linarith
        · have hodd : Odd (L * E) := Nat.not_even_iff_odd.mp hev
          have h1 : (-1 : ℤ) ^ (L * E) = -1 := hodd.neg_one_pow
          have h2 : (-1 : ℤ) ^ (L * E + 1) = 1 := by rw [pow_succ, h1]; ring
          rw [h1, h2] at hF_m1
          have hpHL : (4 : ℤ) ≤ ((p : ℤ) ^ H) ^ L := by
            rw [← pow_mul]
            have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.out.two_le
            have hHL2 : 2 ≤ H * L := by nlinarith
            calc (4 : ℤ) = 2 ^ 2 := by norm_num
              _ ≤ (p : ℤ) ^ 2 := by nlinarith
              _ ≤ (p : ℤ) ^ (H * L) := pow_le_pow_right₀ (by linarith) hHL2
          linarith
      · have hF_1 : (X ^ (L * E + 1) - X ^ (L * E) - Polynomial.C (((p : ℤ) ^ H) ^ L)).eval 1 = 0 := by
          rw [← hfac, eval_mul, hC_eq, hcm1]; simp
        simp only [eval_sub, eval_pow, eval_X, eval_C, one_pow, sub_self, zero_sub] at hF_1
        have hpHL_pos : (0 : ℤ) < ((p : ℤ) ^ H) ^ L := pow_pos (pow_pos (by exact_mod_cast hp.out.pos) H) L
        linarith
    · rw [h1, pow_zero] at ha1
      have hc_cases : C.coeff 0 = 0 ∨ C.coeff 0 = -2 := by omega
      rcases hc_cases with hc0 | hcm2
      · have hF_0 := congrArg (Polynomial.eval 0) hfac
        have hC0_val : C.eval 0 = 0 := by rw [hC_eq, hc0]; simp
        simp only [eval_mul, hC0_val, mul_zero, eval_sub, eval_pow, eval_X, eval_C,
          zero_pow (by nlinarith : L * E + 1 ≠ 0),
          zero_pow (by nlinarith : L * E ≠ 0), sub_self, zero_sub] at hF_0
        have hpHL_pos : (0 : ℤ) < ((p : ℤ) ^ H) ^ L := pow_pos (pow_pos (by exact_mod_cast hp.out.pos) H) L
        linarith
      · have hC_eval1 : (C.map (Int.castRingHom (ZMod p))).eval 1 = -1 := by
          rw [hC_eq, hcm2]; simp; ring
        have hfac_bar := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hfac
        have hp0 : (Int.castRingHom (ZMod p)) (((p : ℤ) ^ H) ^ L) = 0 := by
          simp [zero_pow (by omega : H ≠ 0), zero_pow (by omega : L ≠ 0)]
        have hbar_eval1 := congrArg (Polynomial.eval (1 : ZMod p)) hfac_bar
        simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_C, eval_mul, eval_sub, eval_pow, eval_X, eval_C, one_pow, sub_self,
          hAbar, hC_eval1, mul_neg, mul_one, hp0] at hbar_eval1
        exact one_ne_zero (neg_eq_zero.mp hbar_eval1)
  have hr_eq' : A.natDegree = r * E := by rw [hr_eq, mul_comm]
  have hA0_norm : ‖(((A.eval 0 : ℤ) : ℚ_[p]) : PadicAlgCl p)‖ = (p : ℝ) ^ (-(H * r : ℕ) : ℝ) := by
    let AP : (PadicAlgCl p)[X] := (A.map (Int.castRingHom ℚ_[p])).map (algebraMap ℚ_[p] (PadicAlgCl p))
    have hAP_monic : AP.Monic := (hAm.map _).map _
    have hAP_splits : AP.Splits := IsAlgClosed.splits AP
    have hAP_ev0 : AP.eval 0 = (AP.roots.map fun β => (0 : PadicAlgCl p) - β).prod :=
      hAP_splits.eval_eq_prod_roots_of_monic hAP_monic 0
    have hAP_card : AP.roots.card = r * E := by
      rw [hAP_splits.natDegree_eq_card_roots.symm, (hAm.map _).natDegree_map,
        hAm.natDegree_map, hr_eq']
    have hAP0 : AP.eval 0 = (((A.eval 0 : ℤ) : ℚ_[p]) : PadicAlgCl p) := by
      dsimp only [AP]
      simp [Polynomial.eval_map, Polynomial.eval₂_map, Polynomial.coeff_zero_eq_eval_zero]
    rw [← hAP0, hAP_ev0, norm_multiset_prod_field, Multiset.map_map]
    have hmap_norm : (AP.roots.map (norm ∘ fun β => (0 : PadicAlgCl p) - β)) =
        Multiset.replicate AP.roots.card ((p : ℝ) ^ (-(H : ℝ) / (E : ℝ))) := by
      rw [Multiset.eq_replicate]
      refine ⟨by simp, fun x hx => ?_⟩
      rcases Multiset.mem_map.mp hx with ⟨β, hβ_mem, rfl⟩
      simp only [Function.comp_apply, zero_sub, norm_neg]
      have hβ_root : aeval β (A.map (Int.castRingHom ℚ_[p])) = 0 := by
        have h0 : AP.IsRoot β := (Polynomial.mem_roots hAP_monic.ne_zero).mp hβ_mem
        simpa [AP, Polynomial.IsRoot, Polynomial.eval_map, aeval_def] using h0
      exact hroot_norm β hβ_root
    rw [hmap_norm, Multiset.prod_replicate, hAP_card, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    congr 1; have hE_ne : (E : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hE_ne]
  have hprod0 : (A.eval 0).natAbs * (C.eval 0).natAbs = (p ^ H) ^ L := by
    have h0 := congrArg (Polynomial.eval 0) hfac
    simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_C, zero_pow (by nlinarith : L * E + 1 ≠ 0),
      zero_pow (by nlinarith : L * E ≠ 0), sub_self, zero_sub] at h0
    have habs := congrArg Int.natAbs h0
    simpa [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_natCast] using habs
  have hA0_dvd : (A.eval 0).natAbs ∣ p ^ (H * L) := by
    rw [pow_mul]; exact ⟨(C.eval 0).natAbs, hprod0.symm⟩
  rcases (Nat.dvd_prime_pow hp.out).mp hA0_dvd with ⟨s, _, hs⟩
  have hs_eq : s = H * r := by
    have hA0_eq : ‖(((A.eval 0 : ℤ) : ℚ_[p]) : PadicAlgCl p)‖ = (p : ℝ) ^ (-(s : ℕ) : ℝ) := by
      have habs_norm : ‖(((A.eval 0 : ℤ) : ℚ_[p]) : PadicAlgCl p)‖ = ‖(((A.eval 0).natAbs : ℚ_[p]) : PadicAlgCl p)‖ := by
        rcases Int.natAbs_eq (A.eval 0) with h | h
        · exact (congrArg (fun z : ℤ => ‖((z : ℚ_[p]) : PadicAlgCl p)‖) h).trans
            (by rw [Int.cast_natCast])
        · exact (congrArg (fun z : ℤ => ‖((z : ℚ_[p]) : PadicAlgCl p)‖) h).trans
            (by rw [Int.cast_neg, Int.cast_natCast, map_neg, norm_neg])
      rw [habs_norm, hs, Nat.cast_pow, map_pow, norm_pow, PadicAlgCl.norm_extends, Padic.norm_p,
        inv_pow, Real.rpow_neg hp_pos.le, Real.rpow_natCast]
    rw [hA0_eq] at hA0_norm
    have hexp := (Real.rpow_right_inj hp_pos hp_gt1.ne').mp hA0_norm
    have : (s : ℝ) = ((H * r : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have hA0_abs : (A.eval 0).natAbs = (p ^ H) ^ r := by rw [hs, hs_eq, pow_mul]
  have hC0_abs : (C.eval 0).natAbs = (p ^ H) ^ (L - r) := by
    have hmul : (p ^ H) ^ r * (C.eval 0).natAbs = (p ^ H) ^ r * (p ^ H) ^ (L - r) := by
      calc (p ^ H) ^ r * (C.eval 0).natAbs = (A.eval 0).natAbs * (C.eval 0).natAbs := by rw [hA0_abs]
        _ = (p ^ H) ^ L := hprod0
        _ = (p ^ H) ^ (r + (L - r)) := by rw [Nat.add_sub_of_le hrL.le]
        _ = (p ^ H) ^ r * (p ^ H) ^ (L - r) := pow_add _ _ _
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (pow_pos hp.out.pos H) r) hmul
  have hC_deg : C.natDegree = (L - r) * E + 1 := by
    have h1 : (L - r) * E = L * E - r * E := Nat.sub_mul L r E
    have h2 : r * E ≤ L * E := Nat.mul_le_mul_right E hrL.le
    omega
  exact ⟨r, hr1, hrL, hr_eq', hA0_abs, hC_deg, hC0_abs⟩

/-! ### Part 3: Unramified Weierstrass Factorization & Congruence `q ∣ L * D - r` (`¬ p ∣ L`) -/

/-- Existence of `r_unr ≥ 1` such that `2 * L ∣ p ^ r_unr - 1` whenever `p` is an odd prime
and `¬ p ∣ L`. -/
lemma exists_unramified_deg_for_roots {p L : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hL : 1 ≤ L) (hpL : ¬ p ∣ L) :
    ∃ r_unr : ℕ, 1 ≤ r_unr ∧ (2 * L) ∣ (p ^ r_unr - 1) := by
  have hcop : Nat.Coprime p (2 * L) := by
    apply Nat.Coprime.mul_right
    · exact hp.coprime_iff_not_dvd.mpr (by intro h; have := Nat.le_of_dvd (by norm_num) h; omega)
    · exact hp.coprime_iff_not_dvd.mpr hpL
  refine ⟨Nat.totient (2 * L), Nat.totient_pos.mpr (by omega), ?_⟩
  have heuler := Nat.ModEq.pow_totient hcop
  have hpow1 : 1 ≤ p ^ Nat.totient (2 * L) := Nat.one_le_pow _ _ hp.pos
  exact (Nat.modEq_iff_dvd' hpow1).mp heuler.symm

/-- From `2 * L` distinct `(2 * L)`-th roots of unity in `𝒪_K` (pairwise distinct mod `p`),
extract `L` distinct solutions of `ζ ^ L = -1` in `𝒪_K` (pairwise distinct mod `p`). -/
lemma exists_neg_one_roots {p r L : ℕ} [hp : Fact p.Prime]
    (U : UnramifiedData p r) (hL : 1 ≤ L) (h2L_dvd : 2 * L ∣ p ^ r - 1) :
    ∃ Ω : Finset U.OK, Ω.card = L ∧
      (∀ ζ ∈ Ω, ζ ^ L = -1) ∧
      (∀ ζ₁ ∈ Ω, ∀ ζ₂ ∈ Ω, ζ₁ ≠ ζ₂ → ‖U.okVal (ζ₁ - ζ₂)‖ = 1) := by
  classical
  obtain ⟨Ω2, hΩ2_card, hΩ2_pow, hΩ2_sep⟩ := U.exists_roots_of_unity (M := 2 * L) (by omega) h2L_dvd
  obtain ⟨Ω1, hΩ1_card, hΩ1_pow, _⟩ :=
    U.exists_roots_of_unity (M := L) hL (dvd_trans (dvd_mul_left L 2) h2L_dvd)
  have hsub : Ω1 ⊆ Ω2 := by
    intro ζ hζ
    by_contra hnot
    let P : U.K[X] := X ^ (2 * L) - 1
    have hP_ne : P ≠ 0 := by
      intro h0
      have := congrArg (fun Q : U.K[X] => Q.coeff (2 * L)) h0
      simp [P, Polynomial.coeff_one, show 2 * L ≠ 0 by omega] at this
    have hsub_roots : ((insert ζ Ω2).image (fun x : U.OK => (x : U.K))).val ⊆ P.roots := by
      intro y hy
      rw [Finset.mem_val, Finset.mem_image] at hy
      rcases hy with ⟨x, hx, rfl⟩
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
      simp only [P, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero]
      have hx2L : x ^ (2 * L) = 1 := by
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · rw [mul_comm, pow_mul, hΩ1_pow x hζ, one_pow]
        · exact hΩ2_pow x hx2
      have := congrArg (fun z : U.OK => (z : U.K)) hx2L
      simpa using this
    have hcard_le : (insert ζ Ω2).card ≤ 2 * L := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      calc ((insert ζ Ω2).image (fun x : U.OK => (x : U.K))).card
          ≤ P.roots.card := Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub_roots)
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ = 2 * L := by dsimp only [P]; exact Polynomial.natDegree_X_pow_sub_C
    rw [Finset.card_insert_of_notMem hnot, hΩ2_card] at hcard_le
    omega
  refine ⟨Ω2 \ Ω1, ?_, ?_, ?_⟩
  · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hΩ2_card, hΩ1_card]; omega
  · intro ζ hζ
    rw [Finset.mem_sdiff] at hζ
    have hsq : (ζ ^ L) ^ 2 = 1 := by rw [← pow_mul, mul_comm L 2]; exact hΩ2_pow ζ hζ.1
    have hfac : (ζ ^ L - 1) * (ζ ^ L + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h1 | hm1
    · exfalso
      have hζL1 : ζ ^ L = 1 := sub_eq_zero.mp h1
      let P : U.K[X] := X ^ L - 1
      have hP_ne : P ≠ 0 := by
        intro h0
        have := congrArg (fun Q : U.K[X] => Q.coeff L) h0
        simp [P, Polynomial.coeff_one, show L ≠ 0 by omega] at this
      have hsub_roots : ((insert ζ Ω1).image (fun x : U.OK => (x : U.K))).val ⊆ P.roots := by
        intro y hy
        rw [Finset.mem_val, Finset.mem_image] at hy
        rcases hy with ⟨x, hx, rfl⟩
        rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
        simp only [P, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero]
        have hxL : x ^ L = 1 := by
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact hζL1
          · exact hΩ1_pow x hx1
        have := congrArg (fun z : U.OK => (z : U.K)) hxL
        simpa using this
      have hcard_le : (insert ζ Ω1).card ≤ L := by
        rw [← Finset.card_image_of_injective _ Subtype.val_injective]
        calc ((insert ζ Ω1).image (fun x : U.OK => (x : U.K))).card
            ≤ P.roots.card := Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub_roots)
          _ ≤ P.natDegree := Polynomial.card_roots' P
          _ = L := by dsimp only [P]; exact Polynomial.natDegree_X_pow_sub_C
      rw [Finset.card_insert_of_notMem hζ.2, hΩ1_card] at hcard_le
      omega
    · exact eq_neg_of_add_eq_zero_left hm1
  · intro ζ₁ hζ₁ ζ₂ hζ₂ hne
    exact hΩ2_sep ζ₁ (Finset.mem_sdiff.mp hζ₁).1 ζ₂ (Finset.mem_sdiff.mp hζ₂).1 hne

/-- Auxiliary lemma: if `P : U.OK[X]` is monic of degree `N` with `∀ k < N, p ∣ P.coeff k`,
and `R : U.OK[X]` has `R.natDegree < N` (or `R = 0`) and `(R : PowerSeries U.OK) = (P : PowerSeries U.OK) * S`
for some `S : PowerSeries U.OK`, then `R = 0`. -/
private lemma poly_eq_zero_of_dvd_distinguished_ps {p r N : ℕ} [hp : Fact p.Prime]
    (U : UnramifiedData p r) {P R : U.OK[X]} (hPm : P.Monic) (hPd : P.natDegree = N)
    (hPdist : ∀ k < N, (p : U.OK) ∣ P.coeff k)
    (hRdeg : R = 0 ∨ R.natDegree < N)
    {S : PowerSeries U.OK} (hRS : (R : PowerSeries U.OK) = (P : PowerSeries U.OK) * S) :
    R = 0 := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  -- Show by induction on n that (p : U.OK)^n divides every coeff of R and every coeff of S
  have hdvd_all : ∀ n : ℕ, (∀ k, (p : U.OK) ^ n ∣ R.coeff k) ∧ (∀ m, (p : U.OK) ^ n ∣ PowerSeries.coeff m S) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ => by simp, fun _ => by simp⟩
    | succ n ih =>
      -- First show p^(n+1) ∣ S.coeff m by strong induction on m, using coeff (N + m) of R = P * S
      have hS_next : ∀ m, (p : U.OK) ^ (n + 1) ∣ PowerSeries.coeff m S := by
        intro m
        induction m using Nat.strong_induction_on with
        | h m ihm =>
          have hR_Nm : R.coeff (N + m) = 0 := by
            rcases hRdeg with rfl | hlt
            · simp
            · exact coeff_eq_zero_of_natDegree_lt (by omega)
          have hc := congrArg (PowerSeries.coeff (N + m)) hRS
          rw [Polynomial.coeff_coe, hR_Nm, PowerSeries.coeff_mul] at hc
          have hNm_mem : (N, m) ∈ Finset.HasAntidiagonal.antidiagonal (N + m) := by simp
          rw [← Finset.add_sum_erase _ _ hNm_mem] at hc
          have hPN : P.coeff N = 1 := by rw [← hPd]; exact hPm.coeff_natDegree
          rw [Polynomial.coeff_coe, hPN, one_mul] at hc
          have hsum_dvd : (p : U.OK) ^ (n + 1) ∣ ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (N + m)).erase (N, m),
              PowerSeries.coeff x.1 (P : PowerSeries U.OK) * PowerSeries.coeff x.2 S := by
            apply Finset.dvd_sum
            intro x hx
            have hx_ne : x ≠ (N, m) := (Finset.mem_erase.mp hx).1
            have hx_sum : x.1 + x.2 = N + m := by simpa using (Finset.mem_erase.mp hx).2
            rw [Polynomial.coeff_coe]
            by_cases hx1 : x.1 < N
            · rw [pow_succ']
              exact mul_dvd_mul (hPdist x.1 hx1) (ih.2 x.2)
            · by_cases hx1_gt : N < x.1
              · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]; exact dvd_zero _
              · exfalso
                have hx1_eq : x.1 = N := by omega
                have hx2_eq : x.2 = m := by omega
                exact hx_ne (Prod.ext hx1_eq hx2_eq)
          have hSm : PowerSeries.coeff m S = -(∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (N + m)).erase (N, m),
              PowerSeries.coeff x.1 (P : PowerSeries U.OK) * PowerSeries.coeff x.2 S) :=
            eq_neg_of_add_eq_zero_left hc.symm
          rw [hSm]
          exact dvd_neg.mpr hsum_dvd
      -- Now for every k, R.coeff k = ∑_{i+j=k} P.coeff i * S.coeff j is divisible by p^(n+1)
      have hR_next : ∀ k, (p : U.OK) ^ (n + 1) ∣ R.coeff k := by
        intro k
        have hc := congrArg (PowerSeries.coeff k) hRS
        rw [Polynomial.coeff_coe, PowerSeries.coeff_mul] at hc
        rw [hc]
        apply Finset.dvd_sum
        intro x _
        exact dvd_mul_of_dvd_right (hS_next x.2) _
      exact ⟨hR_next, hS_next⟩
  apply Polynomial.ext
  intro k
  rw [coeff_zero]
  apply U.okVal_injective
  rw [map_zero]
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  by_contra hpos; push Not at hpos
  have hinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos hinv_lt1
  have hdvd : (p : U.OK) ^ n ∣ R.coeff k := (hdvd_all n).1 k
  rcases hdvd with ⟨t, ht⟩
  have hle : ‖U.okVal (R.coeff k)‖ ≤ (p : ℝ)⁻¹ ^ n := by
    rw [ht, map_mul, map_pow, norm_mul, norm_pow, U.okVal_p_norm]
    exact mul_le_of_le_one_right (by positivity) t.2
  linarith

/-- Leading-minus-1 coefficient of a nonempty product of monic polynomials of equal degree `E ≥ 1`. -/
private lemma coeff_prod_monic_pred {R ι : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (hne : s.Nonempty) (f : ι → R[X]) (E : ℕ) (hE : 1 ≤ E)
    (hm : ∀ i ∈ s, (f i).Monic) (hd : ∀ i ∈ s, (f i).natDegree = E) :
    (∏ i ∈ s, f i).coeff (s.card * E - 1) = ∑ i ∈ s, (f i).coeff (E - 1) := by
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hm_s : ∀ i ∈ s, (f i).Monic := fun i hi => hm i (Finset.mem_insert_of_mem hi)
    have hd_s : ∀ i ∈ s, (f i).natDegree = E := fun i hi => hd i (Finset.mem_insert_of_mem hi)
    have hfa_m : (f a).Monic := hm a (Finset.mem_insert_self a s)
    have hfa_d : (f a).natDegree = E := hd a (Finset.mem_insert_self a s)
    have hps_m : (∏ i ∈ s, f i).Monic := Polynomial.monic_prod_of_monic s f hm_s
    have hps_d : (∏ i ∈ s, f i).natDegree = s.card * E := by
      rw [Polynomial.natDegree_prod_of_monic s f hm_s]
      simp [Finset.sum_const, smul_eq_mul, Finset.sum_congr rfl fun i hi => hd_s i hi]
    by_cases hs0 : s.card = 0
    · have hse : s = ∅ := Finset.card_eq_zero.mp hs0
      subst hse; simp
    · have hs_pos : 1 ≤ s.card := Nat.pos_of_ne_zero hs0
      have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
      have hsE_pos : 1 ≤ s.card * E := by nlinarith
      have hdeg_eq : (s.card + 1) * E - 1 = E + (s.card * E - 1) := by
        have : (s.card + 1) * E = E + s.card * E := by ring
        omega
      rw [hdeg_eq, Polynomial.coeff_mul]
      have hmem1 : (E, s.card * E - 1) ∈ Finset.HasAntidiagonal.antidiagonal (E + (s.card * E - 1)) := by simp
      have hmem2 : (E - 1, s.card * E) ∈ Finset.HasAntidiagonal.antidiagonal (E + (s.card * E - 1)) := by
        simp; omega
      have hne12 : (E, s.card * E - 1) ≠ (E - 1, s.card * E) := by
        intro h; have := congrArg Prod.fst h; omega
      have hmem2' : (E - 1, s.card * E) ∈ (Finset.HasAntidiagonal.antidiagonal (E + (s.card * E - 1))).erase (E, s.card * E - 1) :=
        Finset.mem_erase.mpr ⟨hne12.symm, hmem2⟩
      rw [← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2']
      have hrest0 : ∑ x ∈ ((Finset.HasAntidiagonal.antidiagonal (E + (s.card * E - 1))).erase (E, s.card * E - 1)).erase (E - 1, s.card * E),
          (f a).coeff x.1 * (∏ i ∈ s, f i).coeff x.2 = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        have hx_ne2 : x ≠ (E - 1, s.card * E) := (Finset.mem_erase.mp hx).1
        have hx_er1 := (Finset.mem_erase.mp hx).2
        have hx_ne1 : x ≠ (E, s.card * E - 1) := (Finset.mem_erase.mp hx_er1).1
        have hx_sum : x.1 + x.2 = E + (s.card * E - 1) := by simpa using (Finset.mem_erase.mp hx_er1).2
        by_cases hx1 : E < x.1
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : (f a).natDegree < x.1), zero_mul]
        · have hx2 : s.card * E < x.2 := by
            by_contra hle
            push Not at hle
            have hcases : x.1 = E ∨ x.1 = E - 1 := by omega
            rcases hcases with h1 | h1
            · exact hx_ne1 (Prod.ext h1 (by omega))
            · exact hx_ne2 (Prod.ext h1 (by omega))
          rw [coeff_eq_zero_of_natDegree_lt (by omega : (∏ i ∈ s, f i).natDegree < x.2), mul_zero]
      rw [hrest0, add_zero]
      have hfa_E : (f a).coeff E = 1 := by rw [← hfa_d]; exact hfa_m.coeff_natDegree
      have hps_sE : (∏ i ∈ s, f i).coeff (s.card * E) = 1 := by rw [← hps_d]; exact hps_m.coeff_natDegree
      rw [hfa_E, one_mul, hps_sE, mul_one, ih hs_ne hm_s hd_s, add_comm]

/-- Linear coefficient `coeff 1` of a product of polynomials. -/
private lemma coeff_one_prod {R ι : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (f : ι → R[X]) :
    (∏ i ∈ s, f i).coeff 1 = ∑ i ∈ s, (f i).coeff 1 * ∏ j ∈ s.erase i, (f j).coeff 0 := by
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.erase_insert ha]
    have hmul : (f a * ∏ i ∈ s, f i).coeff 1 =
        (f a).coeff 1 * (∏ i ∈ s, f i).coeff 0 + (f a).coeff 0 * (∏ i ∈ s, f i).coeff 1 := by
      rw [Polynomial.coeff_mul]
      have hanti1 : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
      rw [hanti1, Finset.sum_pair (by decide : (0, 1) ≠ (1, 0))]; ring
    rw [hmul, ih, Finset.mul_sum]
    have hcoeff0 : (∏ i ∈ s, f i).coeff 0 = ∏ j ∈ s, (f j).coeff 0 := by
      rw [coeff_zero_eq_eval_zero, eval_prod]
      exact Finset.prod_congr rfl fun j _ => (coeff_zero_eq_eval_zero (p := f j)).symm
    rw [hcoeff0]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ a := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (by simp [ha])]
    ring

/-- Unpack `PowerSeries.IsWeierstrassFactorization` without relying on internal field names. -/
private lemma unpack_weierstrass {A : Type*} [CommRing A] [IsLocalRing A]
    {g : PowerSeries A} {f : A[X]} {h : PowerSeries A}
    (hspec : g.IsWeierstrassFactorization f h) :
    f.Monic ∧ (∀ k < f.natDegree, f.coeff k ∈ IsLocalRing.maximalIdeal A) ∧
    IsUnit h ∧ (f : PowerSeries A) * h = g := by
  rcases hspec with ⟨⟨hf_weak, hf_monic⟩, hh_unit, heq⟩
  exact ⟨hf_monic, fun k hk => hf_weak.mem hk, hh_unit, heq.symm⟩

set_option maxHeartbeats 2000000 in
/-- Modular coefficient properties of a single Weierstrass factor `W` of
`X^E - C(ζ * qOK) * B_OK`. -/
private lemma weierstrass_factor_props {p E r_unr : ℕ} [hp : Fact p.Prime]
    (hE : 2 ≤ E)
    (U : UnramifiedData p r_unr) (ζ qOK c1 : U.OK) (B_OK : PowerSeries U.OK)
    (hB0 : PowerSeries.constantCoeff B_OK = 1)
    (hB1 : PowerSeries.coeff 1 B_OK = c1)
    (hqOK_lt1 : ‖U.okVal qOK‖ < 1)
    {W : U.OK[X]} {Ups : PowerSeries U.OK}
    (hspec : (PowerSeries.X ^ E - PowerSeries.C (ζ * qOK) * B_OK).IsWeierstrassFactorization W Ups) :
    W.Monic ∧ W.natDegree = E ∧
    (∀ k < E, qOK ∣ W.coeff k) ∧
    (qOK ^ 2 ∣ W.coeff 0 + ζ * qOK) ∧
    (qOK ^ 2 ∣ W.coeff 1 + ζ * qOK * c1) := by
  obtain ⟨hW_monic, hW_mem_max, hU_unit, heq_ps⟩ := unpack_weierstrass hspec
  have hW_deg : W.natDegree = E := by
    have heq_res := congrArg (PowerSeries.map (IsLocalRing.residue U.OK)) heq_ps.symm
    have hq0 : IsLocalRing.residue U.OK qOK = 0 := by
      rw [IsLocalRing.residue_eq_zero_iff, U.OK_maximalIdeal_eq_span_p, Ideal.mem_span_singleton,
        ← U.OK_norm_lt_one_iff_p_dvd]
      exact hqOK_lt1
    have hW_res_ps : (PowerSeries.map (IsLocalRing.residue U.OK)) (W : PowerSeries U.OK) =
        PowerSeries.X ^ W.natDegree := by
      ext k
      rw [PowerSeries.coeff_map, Polynomial.coeff_coe, PowerSeries.coeff_X_pow]
      by_cases hk : k = W.natDegree
      · subst hk; simp [hW_monic.coeff_natDegree]
      · rw [if_neg hk]
        by_cases hlt : k < W.natDegree
        · exact (IsLocalRing.residue_eq_zero_iff _).mpr (hW_mem_max k hlt)
        · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    have hU_res_unit : IsUnit (Ups.map (IsLocalRing.residue U.OK)) :=
      hU_unit.map (PowerSeries.map (IsLocalRing.residue U.OK))
    have hU0_ne : PowerSeries.constantCoeff (Ups.map (IsLocalRing.residue U.OK)) ≠ 0 :=
      (PowerSeries.isUnit_iff_constantCoeff.mp hU_res_unit).ne_zero
    have heq_ps_res : (PowerSeries.X : PowerSeries (IsLocalRing.ResidueField U.OK)) ^ E =
        PowerSeries.X ^ W.natDegree * Ups.map (IsLocalRing.residue U.OK) := by
      simpa [map_sub, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C, hq0, hW_res_ps] using heq_res
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hc := congrArg (PowerSeries.coeff W.natDegree) heq_ps_res
      rw [PowerSeries.coeff_X_pow, if_neg (ne_of_lt hlt), PowerSeries.coeff_mul] at hc
      have hmem : (W.natDegree, 0) ∈ Finset.HasAntidiagonal.antidiagonal W.natDegree := by simp
      rw [← Finset.add_sum_erase _ _ hmem] at hc
      have hrest : ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal W.natDegree).erase (W.natDegree, 0),
          PowerSeries.coeff x.1 (PowerSeries.X ^ W.natDegree : PowerSeries (IsLocalRing.ResidueField U.OK)) *
          PowerSeries.coeff x.2 (Ups.map (IsLocalRing.residue U.OK)) = 0 := by
        apply Finset.sum_eq_zero; intro x hx
        have hx_ne : x ≠ (W.natDegree, 0) := (Finset.mem_erase.mp hx).1
        have hx_sum : x.1 + x.2 = W.natDegree := by simpa using (Finset.mem_erase.mp hx).2
        have hx1_ne : x.1 ≠ W.natDegree := fun h1 => hx_ne (Prod.ext h1 (by omega))
        rw [PowerSeries.coeff_X_pow, if_neg hx1_ne, zero_mul]
      rw [hrest, add_zero, PowerSeries.coeff_X_pow, if_pos rfl, one_mul,
        PowerSeries.coeff_zero_eq_constantCoeff] at hc
      exact hU0_ne hc.symm
    · have hc := congrArg (PowerSeries.coeff E) heq_ps_res
      rw [PowerSeries.coeff_X_pow, if_pos rfl, PowerSeries.coeff_mul] at hc
      have hsum0 : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal E,
          PowerSeries.coeff x.1 (PowerSeries.X ^ W.natDegree : PowerSeries (IsLocalRing.ResidueField U.OK)) *
          PowerSeries.coeff x.2 (Ups.map (IsLocalRing.residue U.OK)) = 0 := by
        apply Finset.sum_eq_zero; intro x hx
        have hx_sum : x.1 + x.2 = E := by simpa using hx
        rw [PowerSeries.coeff_X_pow, if_neg (by omega), zero_mul]
      rw [hsum0] at hc
      exact one_ne_zero hc
  have hU0_unit : IsUnit (PowerSeries.constantCoeff Ups) :=
    PowerSeries.isUnit_iff_constantCoeff.mp hU_unit
  have hW_dvd : ∀ k < E, qOK ∣ W.coeff k := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have hc := congrArg (PowerSeries.coeff k) heq_ps
      rw [PowerSeries.coeff_mul, map_sub, PowerSeries.coeff_X_pow, if_neg (ne_of_lt hk),
        zero_sub, PowerSeries.coeff_C_mul] at hc
      have hk0_mem : (k, 0) ∈ Finset.HasAntidiagonal.antidiagonal k := by simp
      rw [← Finset.add_sum_erase _ _ hk0_mem] at hc
      have hsum_dvd : qOK ∣ ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal k).erase (k, 0),
          PowerSeries.coeff x.1 (W : PowerSeries U.OK) * PowerSeries.coeff x.2 Ups := by
        apply Finset.dvd_sum; intro x hx
        have hx_ne : x ≠ (k, 0) := (Finset.mem_erase.mp hx).1
        have hx_sum : x.1 + x.2 = k := by simpa using (Finset.mem_erase.mp hx).2
        have hx1_lt : x.1 < k := by
          by_contra hge
          have h1 : x.1 = k := by omega
          exact hx_ne (Prod.ext h1 (by omega))
        rw [Polynomial.coeff_coe]
        exact dvd_mul_of_dvd_left (ih x.1 hx1_lt (by omega)) _
      have hterm_dvd : qOK ∣ W.coeff k * PowerSeries.constantCoeff Ups := by
        have hsub : W.coeff k * PowerSeries.constantCoeff Ups =
            -(ζ * qOK * PowerSeries.coeff k B_OK) -
            ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal k).erase (k, 0),
              PowerSeries.coeff x.1 (W : PowerSeries U.OK) * PowerSeries.coeff x.2 Ups := by
          rw [Polynomial.coeff_coe, PowerSeries.coeff_zero_eq_constantCoeff] at hc
          exact eq_sub_of_add_eq hc
        rw [hsub]
        exact dvd_sub (dvd_neg.mpr ⟨ζ * PowerSeries.coeff k B_OK, by ring⟩) hsum_dvd
      rcases hU0_unit with ⟨u, hu⟩
      rw [← hu] at hterm_dvd
      rcases hterm_dvd with ⟨t, ht⟩
      refine ⟨t * ((u⁻¹ : U.OKˣ) : U.OK), ?_⟩
      have h1 := congrArg (fun x : U.OK => x * ((u⁻¹ : U.OKˣ) : U.OK)) ht
      simpa [mul_assoc] using h1
  have hU0_mod : qOK ∣ PowerSeries.constantCoeff Ups - 1 := by
    have hc := congrArg (PowerSeries.coeff E) heq_ps
    rw [PowerSeries.coeff_mul, map_sub, PowerSeries.coeff_X_pow_self,
      PowerSeries.coeff_C_mul] at hc
    have hE0_mem : (E, 0) ∈ Finset.HasAntidiagonal.antidiagonal E := by simp
    rw [← Finset.add_sum_erase _ _ hE0_mem] at hc
    have hWE : W.coeff E = 1 := by rw [← hW_deg]; exact hW_monic.coeff_natDegree
    rw [Polynomial.coeff_coe, hWE, one_mul, PowerSeries.coeff_zero_eq_constantCoeff] at hc
    have hsum_dvd : qOK ∣ ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal E).erase (E, 0),
        PowerSeries.coeff x.1 (W : PowerSeries U.OK) * PowerSeries.coeff x.2 Ups := by
      apply Finset.dvd_sum; intro x hx
      have hx_ne : x ≠ (E, 0) := (Finset.mem_erase.mp hx).1
      have hx_sum : x.1 + x.2 = E := by simpa using (Finset.mem_erase.mp hx).2
      have hx1_lt : x.1 < E := by
        by_contra hge
        have h1 : x.1 = E := by omega
        exact hx_ne (Prod.ext h1 (by omega))
      rw [Polynomial.coeff_coe]
      exact dvd_mul_of_dvd_left (hW_dvd x.1 hx1_lt) _
    have hsub : PowerSeries.constantCoeff Ups - 1 =
        -(ζ * qOK * PowerSeries.coeff E B_OK) -
        ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal E).erase (E, 0),
          PowerSeries.coeff x.1 (W : PowerSeries U.OK) * PowerSeries.coeff x.2 Ups := by
      have h1 := eq_sub_of_add_eq hc
      rw [h1]; ring
    rw [hsub]
    exact dvd_sub (dvd_neg.mpr ⟨ζ * PowerSeries.coeff E B_OK, by ring⟩) hsum_dvd
  have hUn_mod : ∀ n ≥ 1, qOK ∣ PowerSeries.coeff n Ups := by
    intro n hn
    have hc := congrArg (PowerSeries.coeff (E + n)) heq_ps
    rw [PowerSeries.coeff_mul, map_sub, PowerSeries.coeff_X_pow,
      if_neg (by omega : E + n ≠ E), zero_sub, PowerSeries.coeff_C_mul] at hc
    have hEn_mem : (E, n) ∈ Finset.HasAntidiagonal.antidiagonal (E + n) := by simp
    rw [← Finset.add_sum_erase _ _ hEn_mem] at hc
    have hWE : W.coeff E = 1 := by rw [← hW_deg]; exact hW_monic.coeff_natDegree
    rw [Polynomial.coeff_coe, hWE, one_mul] at hc
    have hsum_dvd : qOK ∣ ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (E + n)).erase (E, n),
        PowerSeries.coeff x.1 (W : PowerSeries U.OK) * PowerSeries.coeff x.2 Ups := by
      apply Finset.dvd_sum; intro x hx
      have hx_ne : x ≠ (E, n) := (Finset.mem_erase.mp hx).1
      have hx_sum : x.1 + x.2 = E + n := by simpa using (Finset.mem_erase.mp hx).2
      rw [Polynomial.coeff_coe]
      by_cases hx1 : x.1 < E
      · exact dvd_mul_of_dvd_left (hW_dvd x.1 hx1) _
      · by_cases hx1_gt : E < x.1
        · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]; exact dvd_zero _
        · exfalso
          have h1 : x.1 = E := by omega
          exact hx_ne (Prod.ext h1 (by omega))
    have hsub : PowerSeries.coeff n Ups =
        -(ζ * qOK * PowerSeries.coeff (E + n) B_OK) -
        ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (E + n)).erase (E, n),
          PowerSeries.coeff x.1 (W : PowerSeries U.OK) * PowerSeries.coeff x.2 Ups :=
      eq_sub_of_add_eq hc
    rw [hsub]
    exact dvd_sub (dvd_neg.mpr ⟨ζ * PowerSeries.coeff (E + n) B_OK, by ring⟩) hsum_dvd
  have hc0_mod : qOK ^ 2 ∣ W.coeff 0 + ζ * qOK := by
    have hc := congrArg (PowerSeries.coeff 0) heq_ps
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_sub, map_pow,
      PowerSeries.constantCoeff_X, zero_pow (by omega : E ≠ 0), zero_sub,
      PowerSeries.constantCoeff_C, hB0, mul_one, Polynomial.constantCoeff_coe] at hc
    have h1 : W.coeff 0 + ζ * qOK =
        -(W.coeff 0 * (PowerSeries.constantCoeff Ups - 1)) := by
      have h2 : ζ * qOK = -(W.coeff 0 * PowerSeries.constantCoeff Ups) := by
        rw [hc, neg_neg]
      rw [h2]; ring
    rw [h1, sq]
    exact dvd_neg.mpr (mul_dvd_mul (hW_dvd 0 (by omega)) hU0_mod)
  have hc1_mod : qOK ^ 2 ∣ W.coeff 1 + ζ * qOK * c1 := by
    have hc := congrArg (PowerSeries.coeff 1) heq_ps
    rw [PowerSeries.coeff_mul, map_sub, PowerSeries.coeff_X_pow,
      if_neg (by omega : (1 : ℕ) ≠ E), zero_sub, PowerSeries.coeff_C_mul, hB1] at hc
    have hanti1 : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
    rw [hanti1, Finset.sum_pair (by decide : (0, 1) ≠ (1, 0))] at hc
    simp only [Polynomial.coeff_coe, PowerSeries.coeff_zero_eq_constantCoeff] at hc
    have h1 : W.coeff 1 + ζ * qOK * c1 =
        -(W.coeff 0 * PowerSeries.coeff 1 Ups) -
        (W.coeff 1 * (PowerSeries.constantCoeff Ups - 1)) := by
      have h2 : ζ * qOK * c1 =
          -(W.coeff 0 * PowerSeries.coeff 1 Ups +
            W.coeff 1 * PowerSeries.constantCoeff Ups) := by
        rw [hc, neg_neg]
      rw [h2]; ring
    rw [h1, sq]
    exact dvd_sub
      (dvd_neg.mpr (mul_dvd_mul (hW_dvd 0 (by omega)) (hUn_mod 1 le_rfl)))
      (mul_dvd_mul (hW_dvd 1 (by omega)) hU0_mod)
  exact ⟨hW_monic, hW_deg, hW_dvd, hc0_mod, hc1_mod⟩

set_option maxHeartbeats 2000000 in
/-- The product of the `L` Weierstrass factors `W_ζ` divides `X^(L*E+1) - X^(L*E) - qOK^L`
in `U.OK[X]`. -/
private lemma weierstrass_prod_dvd_trinomial {p L E r_unr : ℕ} [hp : Fact p.Prime]
    (hL : 2 ≤ L) (U : UnramifiedData p r_unr) (Ω : Finset U.OK)
    (hΩ_card : Ω.card = L) (hΩ_pow : ∀ ζ ∈ Ω, ζ ^ L = -1)
    (qOK : U.OK) (hqOK_ne : (qOK : U.K) ≠ 0)
    (B_OK : PowerSeries U.OK)
    (hB_pow : (1 - PowerSeries.X : PowerSeries U.OK) * B_OK ^ L = 1)
    (hB0 : PowerSeries.constantCoeff B_OK = 1)
    (W : ∀ ζ : U.OK, ζ ∈ Ω → U.OK[X])
    (Ups : ∀ ζ : U.OK, ζ ∈ Ω → PowerSeries U.OK)
    (hWU_spec : ∀ ζ (hζ : ζ ∈ Ω),
      (PowerSeries.X ^ E - PowerSeries.C (ζ * qOK) * B_OK).IsWeierstrassFactorization (W ζ hζ) (Ups ζ hζ))
    (hPW_monic : (∏ ζ ∈ Ω.attach, W ζ.1 ζ.2).Monic)
    (hPW_deg : (∏ ζ ∈ Ω.attach, W ζ.1 ζ.2).natDegree = L * E)
    (hPW_dist : ∀ k < L * E, (p : U.OK) ∣ (∏ ζ ∈ Ω.attach, W ζ.1 ζ.2).coeff k) :
    (∏ ζ ∈ Ω.attach, W ζ.1 ζ.2) ∣
      (X ^ (L * E + 1) - X ^ (L * E) - Polynomial.C (qOK ^ L) : U.OK[X]) := by
  classical
  let F_OK : U.OK[X] := X ^ (L * E + 1) - X ^ (L * E) - Polynomial.C (qOK ^ L)
  let P_W : U.OK[X] := ∏ ζ ∈ Ω.attach, W ζ.1 ζ.2
  -- First establish ∏_{ζ ∈ Ω} (X - C ζ) = X^L + 1 in U.OK[X]
  have hpoly_Ω : (∏ ζ ∈ Ω, (X - Polynomial.C ζ : U.OK[X])) = X ^ L + 1 := by
    apply Polynomial.map_injective U.OK.subtype Subtype.val_injective
    rw [Polynomial.map_prod, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    let P : U.K[X] := X ^ L + 1
    have hlt1 : (1 : U.K[X]).natDegree < (X ^ L : U.K[X]).natDegree := by
      rw [natDegree_one, natDegree_X_pow]; omega
    have hPm : P.Monic := (monic_X_pow L).add_of_left (degree_lt_degree hlt1)
    have hP_deg : P.natDegree = L := by rw [natDegree_add_eq_left_of_natDegree_lt hlt1, natDegree_X_pow]
    have hprod_dvd : (∏ ζ ∈ Ω, (X - Polynomial.C (ζ : U.K))) ∣ P := by
      apply Finset.prod_dvd_of_coprime
      · intro ζ₁ _ ζ₂ _ hne
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun h => hne (Subtype.ext h))))
      · intro ζ hζ
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
        simp only [P, eval_add, eval_pow, eval_X, eval_one]
        have h1 := congrArg (fun z : U.OK => (z : U.K)) (hΩ_pow ζ hζ)
        simp only [Subring.coe_pow, Subring.coe_neg, OneMemClass.coe_one] at h1
        rw [h1, neg_add_cancel]
    have hprod_m : (∏ ζ ∈ Ω, (X - Polynomial.C (ζ : U.K))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
    have hprod_deg : (∏ ζ ∈ Ω, (X - Polynomial.C (ζ : U.K))).natDegree = L := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]; simp [hΩ_card]
    rcases hprod_dvd with ⟨Q, hQ⟩
    have hQ_m : Q.Monic := by
      have h1 := congrArg Polynomial.leadingCoeff hQ
      rw [hPm.leadingCoeff, leadingCoeff_mul, hprod_m.leadingCoeff, one_mul] at h1; exact h1.symm
    have hQ_deg0 : Q.natDegree = 0 := by
      have h1 := congrArg Polynomial.natDegree hQ
      rw [hP_deg, natDegree_mul hprod_m.ne_zero hQ_m.ne_zero, hprod_deg] at h1; omega
    change _ = P
    rw [hQ, Polynomial.eq_one_of_monic_natDegree_zero hQ_m hQ_deg0, mul_one]
    exact Finset.prod_congr rfl fun _ _ => by simp
  -- Deduce ∏ (X^E - C(ζ*qOK)*B_OK) = X^(LE) + C(qOK^L) * B_OK^L in PowerSeries U.OK via U.K
  have hprod_ps : ∏ ζ ∈ Ω.attach, (PowerSeries.X ^ E - PowerSeries.C (ζ.1 * qOK) * B_OK) =
      PowerSeries.X ^ (L * E) + PowerSeries.C (qOK ^ L) * B_OK ^ L := by
    have hinj : Function.Injective (PowerSeries.map U.OK.subtype) := by
      intro f g h; ext n
      have := congrArg (PowerSeries.coeff n) h
      simpa using this
    apply hinj
    let qK : U.K := (qOK : U.K)
    let BK : PowerSeries U.K := B_OK.map U.OK.subtype
    have hBK_unit : IsUnit BK := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      have : PowerSeries.constantCoeff BK = 1 := by
        change ((PowerSeries.constantCoeff B_OK : U.OK) : U.K) = 1
        rw [hB0]; rfl
      rw [this]; exact isUnit_one
    let Y : PowerSeries U.K := PowerSeries.C qK * BK
    have hY_unit : IsUnit Y := (isUnit_iff_ne_zero.mpr hqOK_ne).map PowerSeries.C |>.mul hBK_unit
    rcases hY_unit with ⟨uY, huY⟩
    -- Evaluate hpoly_Ω at PowerSeries.X^E * uY⁻¹ in PowerSeries U.K
    let φ : U.OK →+* PowerSeries U.K := PowerSeries.C.comp U.OK.subtype
    let ev : U.OK[X] →+* PowerSeries U.K :=
      Polynomial.eval₂RingHom φ (PowerSeries.X ^ E * (↑(uY⁻¹ : (PowerSeries U.K)ˣ) : PowerSeries U.K))
    have hev := congrArg ev hpoly_Ω
    rw [map_prod, map_add, map_pow, map_one] at hev
    have hevX : ev X = PowerSeries.X ^ E * (↑(uY⁻¹ : (PowerSeries U.K)ˣ) : PowerSeries U.K) := by
      simp [ev]
    rw [hevX] at hev
    have hmul_Y := congrArg (· * Y ^ L) hev
    have hlhs : (∏ ζ ∈ Ω, ev (X - Polynomial.C ζ)) * Y ^ L =
        ∏ ζ ∈ Ω, (PowerSeries.X ^ E - PowerSeries.C (ζ : U.K) * Y) := by
      rw [← hΩ_card, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ζ _ => ?_
      have hev_lin : ev (X - Polynomial.C ζ) =
          PowerSeries.X ^ E * (↑(uY⁻¹ : (PowerSeries U.K)ˣ) : PowerSeries U.K) - PowerSeries.C (ζ : U.K) := by
        simp [ev, φ]
      rw [hev_lin, sub_mul, mul_assoc, ← huY, Units.inv_mul, mul_one]
    have hrhs : ((PowerSeries.X ^ E * (↑(uY⁻¹ : (PowerSeries U.K)ˣ) : PowerSeries U.K)) ^ L + 1) * Y ^ L =
        PowerSeries.X ^ (L * E) + Y ^ L := by
      rw [add_mul, one_mul, mul_pow, mul_assoc, ← mul_pow, ← huY, Units.inv_mul, one_pow,
        mul_one, ← pow_mul, mul_comm E L]
    rw [hlhs, hrhs] at hmul_Y
    have hlhs_map : (PowerSeries.map U.OK.subtype)
        (∏ ζ ∈ Ω.attach, (PowerSeries.X ^ E - PowerSeries.C (ζ.1 * qOK) * B_OK)) =
        ∏ ζ ∈ Ω, (PowerSeries.X ^ E - PowerSeries.C (ζ : U.K) * Y) := by
      rw [map_prod, ← Finset.prod_attach Ω]
      refine Finset.prod_congr rfl fun ζ _ => ?_
      simp only [Y, BK, qK, map_sub, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C]
      rw [mul_assoc]
      rfl
    have hrhs_map : (PowerSeries.map U.OK.subtype)
        (PowerSeries.X ^ (L * E) + PowerSeries.C (qOK ^ L) * B_OK ^ L) =
        PowerSeries.X ^ (L * E) + Y ^ L := by
      simp only [Y, BK, qK, map_add, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C,
        mul_pow]
      rfl
    rw [hlhs_map, hrhs_map]
    exact hmul_Y
  -- Multiply by (1 - X): (P_W : PowerSeries) * ((1 - X) * ∏ Ups) = -(F_OK : PowerSeries)
  have hF_ps : (F_OK : PowerSeries U.OK) =
      (P_W : PowerSeries U.OK) * (-(1 - PowerSeries.X) * ∏ ζ ∈ Ω.attach, Ups ζ.1 ζ.2) := by
    have h1 : (P_W : PowerSeries U.OK) * ∏ ζ ∈ Ω.attach, Ups ζ.1 ζ.2 =
        PowerSeries.X ^ (L * E) + PowerSeries.C (qOK ^ L) * B_OK ^ L := by
      change Polynomial.coeToPowerSeries.ringHom (∏ ζ ∈ Ω.attach, W ζ.1 ζ.2) *
          ∏ ζ ∈ Ω.attach, Ups ζ.1 ζ.2 = _
      rw [map_prod, ← Finset.prod_mul_distrib, ← hprod_ps]
      exact Finset.prod_congr rfl fun ζ _ => (unpack_weierstrass (hWU_spec ζ.1 ζ.2)).2.2.2
    have h2 : (1 - PowerSeries.X) * (PowerSeries.X ^ (L * E) + PowerSeries.C (qOK ^ L) * B_OK ^ L) =
        -(F_OK : PowerSeries U.OK) := by
      rw [mul_add, ← mul_assoc, mul_comm (1 - PowerSeries.X) (PowerSeries.C (qOK ^ L)),
        mul_assoc, hB_pow, mul_one]
      dsimp only [F_OK]
      simp only [Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_mul, Polynomial.coe_X,
        Polynomial.coe_C, pow_succ]
      ring
    calc (F_OK : PowerSeries U.OK) = -(-(F_OK : PowerSeries U.OK)) := (neg_neg _).symm
      _ = -((1 - PowerSeries.X) * ((P_W : PowerSeries U.OK) * ∏ ζ ∈ Ω.attach, Ups ζ.1 ζ.2)) := by
            rw [← h2, ← h1]
      _ = (P_W : PowerSeries U.OK) * (-(1 - PowerSeries.X) * ∏ ζ ∈ Ω.attach, Ups ζ.1 ζ.2) := by ring
  -- Divide F_OK by monic P_W in U.OK[X]: remainder R vanishes by poly_eq_zero_of_dvd_distinguished_ps
  have hdiv := Polynomial.modByMonic_add_div F_OK P_W
  set R := F_OK %ₘ P_W
  set Q := F_OK /ₘ P_W
  have hRdeg : R = 0 ∨ R.natDegree < L * E := by
    by_cases hR0 : R = 0
    · exact Or.inl hR0
    · right
      rw [← hPW_deg]
      exact Polynomial.natDegree_lt_natDegree hR0 (Polynomial.degree_modByMonic_lt F_OK hPW_monic)
  have hRS : (R : PowerSeries U.OK) =
      (P_W : PowerSeries U.OK) * ((-(1 - PowerSeries.X) * ∏ ζ ∈ Ω.attach, Ups ζ.1 ζ.2) - (Q : PowerSeries U.OK)) := by
    have hR_eq : R = F_OK - P_W * Q := eq_sub_of_add_eq hdiv
    rw [hR_eq, Polynomial.coe_sub, Polynomial.coe_mul, hF_ps]; ring
  have hR0 : R = 0 := poly_eq_zero_of_dvd_distinguished_ps U hPW_monic hPW_deg hPW_dist hRdeg hRS
  rw [hR0, zero_add] at hdiv
  exact ⟨Q, hdiv.symm⟩

/-- A monic divisor of a product of monic irreducibles is a subproduct.
This argument treats repetitions as distinct indices. -/
private lemma monic_dvd_prod_subprod {K ι : Type*} [Field K]
    (s : Finset ι) (f : ι → K[X]) (hf : ∀ i ∈ s, (f i).Monic ∧ Irreducible (f i))
    {A : K[X]} (hm : A.Monic) (hd : A ∣ ∏ i ∈ s, f i) :
    ∃ t ⊆ s, A = ∏ i ∈ t, f i := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty =>
    rw [Finset.prod_empty] at hd
    exact ⟨∅, Finset.Subset.refl _, by
      rw [Finset.prod_empty]; exact eq_one_of_monic_natDegree_zero hm
        (natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hd))⟩
  | @insert i s hi ih =>
    have hf' := fun j hj => hf j (Finset.mem_insert_of_mem (b := i) hj)
    obtain ⟨hmi, hirr⟩ := hf i (Finset.mem_insert_self i s)
    rw [Finset.prod_insert hi] at hd
    obtain ⟨B,hB⟩ := hd
    have h₁ : f i ∣ A * B := ⟨_, hB.symm⟩
    rcases hirr.prime.dvd_or_dvd h₁ with ha | hb
    · obtain ⟨A', rfl⟩ := ha
      rw [mul_assoc] at hB
      obtain ⟨t, ht, ht'⟩ := ih hf' (hmi.of_mul_monic_left hm) ⟨B,mul_left_cancel₀ hmi.ne_zero hB⟩
      exact ⟨insert i t, Finset.insert_subset_insert i ht, by
        rw [Finset.prod_insert (fun h => hi (ht h)), ht']⟩
    · obtain ⟨B',rfl⟩ := hb
      rw [mul_left_comm A (f i)] at hB
      obtain ⟨t, ht, ht'⟩ := ih hf' hm ⟨B',mul_left_cancel₀ hmi.ne_zero hB⟩
      exact ⟨t, ht.trans (Finset.subset_insert _ _), ht'⟩


set_option maxHeartbeats 3000000 in
private lemma factors_irreducible {p E H L r_unr : ℕ} [hp : Fact p.Prime]
    (hL : 2 ≤ L) (hpL : ¬ p ∣ L) (hE : 2 ≤ E) (hH : 1 ≤ H) (hcop : Nat.Coprime E H)
    (U : UnramifiedData p r_unr) (Ω : Finset U.OK)
    (W : ∀ ζ : U.OK, ζ ∈ Ω → U.OK[X])
    (hW_props : ∀ ζ (hζ : ζ ∈ Ω),
      (W ζ hζ).Monic ∧ (W ζ hζ).natDegree = E ∧
      (∀ k < E, ((p : U.OK)^H) ∣ (W ζ hζ).coeff k) ∧
      (((p : U.OK)^H) ^ 2 ∣ (W ζ hζ).coeff 0 + ζ * ((p : U.OK)^H)) ∧
      (((p : U.OK)^H) ^ 2 ∣ (W ζ hζ).coeff 1 + ζ * ((p : U.OK)^H) * U.padicIntToOK (invNatPadicInt p L hpL)))
    (hdvd : (∏ ζ ∈ Ω.attach, W ζ.1 ζ.2) ∣
      X ^ (L * E + 1) - X ^ (L * E) - Polynomial.C (((p : U.OK)^H) ^ L)) :
    ∀ ζ (hζ : ζ ∈ Ω), Irreducible ((W ζ hζ).map U.OK.subtype) := by
  classical
  let qOK : U.OK := (p : U.OK) ^ H
  let F_OK : U.OK[X] := X ^ (L * E + 1) - X ^ (L * E) - Polynomial.C (qOK ^ L)
  let P_W : U.OK[X] := ∏ ζ ∈ Ω.attach, W ζ.1 ζ.2
  have hPW_dvd_F : P_W ∣ F_OK := hdvd
  intro ζ hζ
  have hWm : ((W ζ hζ).map U.OK.subtype).Monic := (hW_props ζ hζ).1.map _
  have hWd : ((W ζ hζ).map U.OK.subtype).natDegree = E := by
    rw [(hW_props ζ hζ).1.natDegree_map, (hW_props ζ hζ).2.1]
  have hW_dvd_F : W ζ hζ ∣ F_OK :=
    dvd_trans (Finset.dvd_prod_of_mem (fun x : {x // x ∈ Ω} => W x.1 x.2)
      (Finset.mem_attach Ω ⟨ζ, hζ⟩)) hPW_dvd_F
  -- Pick any root β ∈ PadicAlgCl p of W ζ; show minpoly U.K β has degree E
  have hdeg_pos : 0 < ((W ζ hζ).map U.OK.subtype).degree := by
    rw [Polynomial.degree_eq_natDegree hWm.ne_zero, hWd]; exact_mod_cast (by omega : 0 < E)
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_aeval_eq_zero (PadicAlgCl p) ((W ζ hζ).map U.OK.subtype) (ne_of_gt hdeg_pos)
  have hβ_eval2 : Polynomial.eval₂ U.okVal β (W ζ hζ) = 0 := by
    rw [aeval_def, Polynomial.eval₂_map] at hβ
    exact hβ
  have hβ_lt1 : ‖β‖ < 1 :=
    norm_lt_one_of_distinguished_root U (hW_props ζ hζ).1
      (fun k hk => dvd_trans (dvd_pow_self (p : U.OK) (by omega : H ≠ 0))
        ((hW_props ζ hζ).2.2.1 k (by rw [(hW_props ζ hζ).2.1] at hk; exact hk)))
      hβ_eval2
  have hFβ : β ^ (L * E + 1) - β ^ (L * E) = (((p : ℤ) ^ H) ^ L : PadicAlgCl p) := by
    rcases hW_dvd_F with ⟨T, hT⟩
    have h0 : Polynomial.eval₂ U.okVal β F_OK = 0 := by
      rw [hT, Polynomial.eval₂_mul, hβ_eval2, zero_mul]
    dsimp only [F_OK] at h0
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C] at h0
    have hqL : U.okVal (qOK ^ L) = (((p : ℤ) ^ H) ^ L : PadicAlgCl p) := by
      simp [qOK]
    rw [hqL] at h0
    exact sub_eq_zero.mp h0
  have hβ_norm := norm_trinomial_small_root (by omega) (by omega) hβ_lt1 hFβ
  have hK_vals : ∀ y : U.K, y ≠ 0 → ∃ z : ℤ, ‖(y : PadicAlgCl p)‖ = (p : ℝ) ^ ((z : ℝ) / ((1 : ℕ) : ℝ)) := by
    intro y hy; rcases U.norm_K_mem_zpow y hy with ⟨z, hz⟩; exact ⟨z, by simpa using hz⟩
  have hE_dvd : E ∣ (minpoly U.K β).natDegree :=
    dvd_minpoly_natDegree_of_norm_rpow U.K (d₀ := 1) (D := E) (a := H)
      le_rfl (by omega) hcop.symm hK_vals (by simpa using hβ_norm)
  have hmp_dvd : minpoly U.K β ∣ (W ζ hζ).map U.OK.subtype := minpoly.dvd U.K β hβ
  have hmp_pos : 0 < (minpoly U.K β).natDegree :=
    minpoly.natDegree_pos (Algebra.IsAlgebraic.isAlgebraic β).isIntegral
  have hmp_le : (minpoly U.K β).natDegree ≤ E := by
    rw [← hWd]; exact Polynomial.natDegree_le_of_dvd hmp_dvd hWm.ne_zero
  have hmp_eq_deg : (minpoly U.K β).natDegree = E :=
    le_antisymm hmp_le (Nat.le_of_dvd hmp_pos hE_dvd)
  have hmp_eq : minpoly U.K β = (W ζ hζ).map U.OK.subtype := by
    rcases hmp_dvd with ⟨Q, hQ⟩
    have hmp_m : (minpoly U.K β).Monic := minpoly.monic (Algebra.IsAlgebraic.isAlgebraic β).isIntegral
    have hQ_m : Q.Monic := by
      have h1 := congrArg Polynomial.leadingCoeff hQ
      rw [hWm.leadingCoeff, leadingCoeff_mul, hmp_m.leadingCoeff, one_mul] at h1; exact h1.symm
    have hQ_deg0 : Q.natDegree = 0 := by
      have h1 := congrArg Polynomial.natDegree hQ
      rw [hWd, natDegree_mul hmp_m.ne_zero hQ_m.ne_zero, hmp_eq_deg] at h1; omega
    rw [hQ, Polynomial.eq_one_of_monic_natDegree_zero hQ_m hQ_deg0, mul_one]
  rw [← hmp_eq]
  exact minpoly.irreducible (Algebra.IsAlgebraic.isAlgebraic β).isIntegral

set_option maxHeartbeats 3000000 in
private lemma factor_dvd_over_field {p E H L r_unr : ℕ} [hp : Fact p.Prime]
    (hL : 2 ≤ L) (_hE : 2 ≤ E) (hH : 1 ≤ H)
    (U : UnramifiedData p r_unr) {A C : ℤ[X]} (hAm : A.Monic)
    (hAbar : A.map (Int.castRingHom (ZMod p)) = X ^ A.natDegree)
    (hfac : A * C = X ^ (L * E + 1) - X ^ (L * E) - Polynomial.C (((p : ℤ) ^ H) ^ L))
    (P_W : U.OK[X]) (hPW_monic : P_W.Monic) (hPW_deg : P_W.natDegree = L * E)
    (hPW_dist : ∀ k < L * E, (p : U.OK) ∣ P_W.coeff k)
    (hdvd : P_W ∣ X ^ (L * E + 1) - X ^ (L * E) - Polynomial.C (((p : U.OK)^H) ^ L)) :
    A.map (Int.castRingHom U.K) ∣ P_W.map U.OK.subtype := by
  classical
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  let qOK : U.OK := (p : U.OK) ^ H
  have hqOK_norm : ‖U.okVal qOK‖ = (p : ℝ) ^ (-(H : ℤ)) := by
    simp only [qOK, map_pow, norm_pow, U.okVal_p_norm, inv_pow, zpow_neg, zpow_natCast]
  have hqOK_lt1 : ‖U.okVal qOK‖ < 1 := by
    rw [hqOK_norm, zpow_neg, zpow_natCast]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp_gt1 (by omega : H ≠ 0))
  let F_OK : U.OK[X] := X ^ (L * E + 1) - X ^ (L * E) - Polynomial.C (qOK ^ L)
  let toK : ℤ →+* U.K := Int.castRingHom U.K
  have hPW_dvd_F : P_W ∣ F_OK := hdvd
  rcases hPW_dvd_F with ⟨Q, hQ⟩
  have hQ_m : Q.Monic := by
    have hFm : F_OK.Monic := by
      have hlt : (X ^ (L * E) + Polynomial.C (qOK ^ L) : U.OK[X]).natDegree <
          (X ^ (L * E + 1) : U.OK[X]).natDegree := by
        rw [natDegree_X_pow]
        have h1 : (X ^ (L * E) : U.OK[X]).natDegree ≤ L * E := by rw [natDegree_X_pow]
        have h2 : (Polynomial.C (qOK ^ L) : U.OK[X]).natDegree ≤ L * E := by rw [natDegree_C]; omega
        exact (natDegree_add_le _ _).trans_lt (by omega)
      rw [show F_OK = X ^ (L * E + 1) - (X ^ (L * E) + Polynomial.C (qOK ^ L)) by dsimp only [F_OK]; ring]
      exact (monic_X_pow (L * E + 1)).sub_of_left (degree_lt_degree hlt)
    have h1 := congrArg Polynomial.leadingCoeff hQ
    rw [hFm.leadingCoeff, leadingCoeff_mul, hPW_monic.leadingCoeff, one_mul] at h1; exact h1.symm
  have hQ_deg : Q.natDegree = 1 := by
    have hF_deg : F_OK.natDegree = L * E + 1 := by
      have hlt : (X ^ (L * E) + Polynomial.C (qOK ^ L) : U.OK[X]).natDegree <
          (X ^ (L * E + 1) : U.OK[X]).natDegree := by
        rw [natDegree_X_pow]
        have h1 : (X ^ (L * E) : U.OK[X]).natDegree ≤ L * E := by rw [natDegree_X_pow]
        have h2 : (Polynomial.C (qOK ^ L) : U.OK[X]).natDegree ≤ L * E := by rw [natDegree_C]; omega
        exact (natDegree_add_le _ _).trans_lt (by omega)
      rw [show F_OK = X ^ (L * E + 1) - (X ^ (L * E) + Polynomial.C (qOK ^ L)) by dsimp only [F_OK]; ring]
      rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
    have h1 := congrArg Polynomial.natDegree hQ
    rw [hF_deg, natDegree_mul hPW_monic.ne_zero hQ_m.ne_zero, hPW_deg] at h1; omega
  -- Q has degree 1 and Q(0) is a unit (since Q ≡ X - 1 mod p): show Q.map U.OK.subtype is coprime to A.map toK
  have hQ_coprime : IsCoprime (A.map toK) (Q.map U.OK.subtype) := by
    have hQ_irr : Irreducible (Q.map U.OK.subtype) :=
      Polynomial.irreducible_of_degree_eq_one (by
        rw [Polynomial.degree_eq_natDegree (hQ_m.map _).ne_zero, hQ_m.natDegree_map, hQ_deg]; rfl)
    rw [isCoprime_comm]
    apply hQ_irr.coprime_iff_not_dvd.mpr
    intro hdvd
    -- Root β₀ of Q has ‖β₀‖ = 1 (since Q(X) = X + Q(0) and Q(1) ≡ 0 mod p ⇒ ‖Q(0)‖ = 1)
    have hQ_eq : Q = X + Polynomial.C (Q.coeff 0) := by
      have h1 := Polynomial.eq_X_add_C_of_natDegree_le_one (by omega : Q.natDegree ≤ 1)
      rw [show Q.coeff 1 = 1 by rw [← hQ_deg]; exact hQ_m.coeff_natDegree, map_one, one_mul] at h1
      exact h1
    have hQ1_lt1 : ‖U.okVal (Q.eval 1)‖ < 1 := by
      have hF1 : F_OK.eval 1 = -(qOK ^ L) := by simp [F_OK]
      have hprod1 : P_W.eval 1 * Q.eval 1 = -(qOK ^ L) := by
        rw [← eval_mul, ← hQ, hF1]
      have hPW1_eq1 : ‖U.okVal (P_W.eval 1)‖ = 1 := by
        have h1 : P_W.eval 1 = 1 + ∑ k ∈ Finset.range (L * E), P_W.coeff k := by
          rw [Polynomial.eval_eq_sum_range, hPW_deg, Finset.sum_range_succ,
            show P_W.coeff (L * E) = 1 by rw [← hPW_deg]; exact hPW_monic.coeff_natDegree]
          simp [add_comm]
        rw [h1, map_add, map_one]
        have hsum_lt1 : ‖U.okVal (∑ k ∈ Finset.range (L * E), P_W.coeff k)‖ < 1 := by
          rw [map_sum]
          have hle : ‖∑ k ∈ Finset.range (L * E), U.okVal (P_W.coeff k)‖ ≤ (p : ℝ)⁻¹ := by
            refine norm_finset_sum_le_of_forall _ _ (by positivity) fun k hk => ?_
            rcases hPW_dist k (Finset.mem_range.mp hk) with ⟨t, ht⟩
            rw [ht, map_mul, norm_mul, U.okVal_p_norm]
            exact mul_le_of_le_one_right (by positivity) t.2
          exact hle.trans_lt (inv_lt_one_of_one_lt₀ hp_gt1)
        have := norm_add_eq_left_of_lt (show ‖U.okVal (∑ k ∈ Finset.range (L * E), P_W.coeff k)‖ < ‖(1 : PadicAlgCl p)‖ by simpa using hsum_lt1)
        simpa using this
      have hn := congrArg (fun z => ‖U.okVal z‖) hprod1
      rw [map_mul, norm_mul, hPW1_eq1, one_mul, map_neg, norm_neg, map_pow, norm_pow] at hn
      rw [hn]
      exact pow_lt_one₀ (norm_nonneg _) hqOK_lt1 (by omega)
    -- So β₀ = -Q.coeff 0 has ‖β₀ - 1‖ = ‖Q.eval 1‖ < 1, hence ‖β₀‖ = 1!
    let β₀ : PadicAlgCl p := -U.okVal (Q.coeff 0)
    have hβ₀_norm : ‖β₀‖ = 1 := by
      have hsub : β₀ - 1 = -U.okVal (Q.eval 1) := by
        rw [hQ_eq]; simp [β₀]; ring
      have hlt : ‖β₀ - 1‖ < 1 := by rw [hsub, norm_neg]; exact hQ1_lt1
      have h1 : β₀ = 1 + (β₀ - 1) := by ring
      rw [h1]
      simpa using norm_add_eq_left_of_lt (show ‖β₀ - 1‖ < ‖(1 : PadicAlgCl p)‖ by simpa using hlt)
    -- Yet β₀ is a root of Q, hence a root of A, contradicting norm_lt_one_of_root_mod_X_pow!
    have hβ₀_Q : aeval β₀ (Q.map U.OK.subtype) = 0 := by
      rw [hQ_eq]; simp [β₀, U.okVal_apply]
    have hβ₀_A : aeval β₀ (A.map (Int.castRingHom ℚ_[p])) = 0 := by
      rcases hdvd with ⟨T, hT⟩
      have h1 := congrArg (aeval β₀) hT
      rw [map_mul, hβ₀_Q, zero_mul] at h1
      have hA_eq : aeval β₀ (A.map toK) = aeval β₀ (A.map (Int.castRingHom ℚ_[p])) := by
        simp only [aeval_def, Polynomial.eval₂_map]
        congr 1
      rw [← hA_eq]; exact h1
    have hlt1 := norm_lt_one_of_root_mod_X_pow hAm hAbar hβ₀_A
    linarith
  have hA_dvd_FK : A.map toK ∣ F_OK.map U.OK.subtype := by
    refine ⟨C.map toK, ?_⟩
    have h1 := congrArg (Polynomial.map toK) hfac
    have hF_eq : (X ^ (L * E + 1) - X ^ (L * E) - Polynomial.C (((p : ℤ) ^ H) ^ L) : ℤ[X]).map toK =
        F_OK.map U.OK.subtype := by
      simp [F_OK, qOK, toK]
    rw [← hF_eq, ← Polynomial.map_mul, h1]
  rw [hQ, Polynomial.map_mul] at hA_dvd_FK
  exact hQ_coprime.dvd_of_dvd_mul_right hA_dvd_FK

set_option maxHeartbeats 3000000 in
private lemma subproduct_frobenius {p E H L r_unr : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (hL : 2 ≤ L) (hpL : ¬ p ∣ L) (_hE : 2 ≤ E) (hH : 1 ≤ H)
    (U : UnramifiedData p r_unr) (Ω : Finset U.OK)
    (hΩ_card : Ω.card = L)
    (hΩ_pow : ∀ ζ ∈ Ω, ζ ^ L = -1)
    (hΩ_sep : ∀ ζ₁ ∈ Ω, ∀ ζ₂ ∈ Ω, ζ₁ ≠ ζ₂ → ‖U.okVal (ζ₁ - ζ₂)‖ = 1)
    (W : ∀ ζ : U.OK, ζ ∈ Ω → U.OK[X])
    (hW_props : ∀ ζ (hζ : ζ ∈ Ω),
      (W ζ hζ).Monic ∧ (W ζ hζ).natDegree = E ∧
      (∀ k < E, ((p : U.OK)^H) ∣ (W ζ hζ).coeff k) ∧
      (((p : U.OK)^H) ^ 2 ∣ (W ζ hζ).coeff 0 + ζ * ((p : U.OK)^H)) ∧
      (((p : U.OK)^H) ^ 2 ∣ (W ζ hζ).coeff 1 + ζ * ((p : U.OK)^H) * U.padicIntToOK (invNatPadicInt p L hpL)))
    (hW_irr : ∀ ζ (hζ : ζ ∈ Ω), Irreducible ((W ζ hζ).map U.OK.subtype))
    {A : ℤ[X]} (S : Finset U.OK) (hS_sub : S ⊆ Ω)
    (hA_eq_prod_K : A.map (Int.castRingHom U.K) =
      ∏ ζ ∈ S.attach, (W ζ.1 (hS_sub ζ.2)).map U.OK.subtype) :
    ∀ ζ ∈ S, ζ ^ p ∈ S := by
  classical
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  let qOK : U.OK := (p : U.OK) ^ H
  have hqOK_norm : ‖U.okVal qOK‖ = (p : ℝ) ^ (-(H : ℤ)) := by
    simp only [qOK, map_pow, norm_pow, U.okVal_p_norm, inv_pow, zpow_neg, zpow_natCast]
  have hqOK_lt1 : ‖U.okVal qOK‖ < 1 := by
    rw [hqOK_norm, zpow_neg, zpow_natCast]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp_gt1 (by omega : H ≠ 0))
  let toK : ℤ →+* U.K := Int.castRingHom U.K
  obtain ⟨σ, hσ_isom, hσ_frob⟩ := U.exists_frobenius_aut
  intro ζ hζ
  have hζ_Ω : ζ ∈ Ω := hS_sub hζ
  -- First show ζ^p ∈ Ω
  have hζp_pow : (ζ ^ p) ^ L = -1 := by
    rw [← pow_mul, mul_comm p L, pow_mul, hΩ_pow ζ hζ_Ω]
    have hp_odd : Odd p := hp.out.odd_of_ne_two (by omega)
    exact hp_odd.neg_one_pow
  have hζp_Ω : ζ ^ p ∈ Ω := by
    by_contra hnot
    let P : U.K[X] := X ^ L + 1
    have hP_ne : P ≠ 0 := by
      intro h0
      have := congrArg (fun Q : U.K[X] => Q.coeff L) h0
      simp [P, Polynomial.coeff_one, show L ≠ 0 by omega] at this
    have hsub_roots : ((insert (ζ ^ p) Ω).image (fun x : U.OK => (x : U.K))).val ⊆ P.roots := by
      intro y hy
      rw [Finset.mem_val, Finset.mem_image] at hy
      rcases hy with ⟨x, hx, rfl⟩
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
      simp only [P, eval_add, eval_pow, eval_X, eval_one]
      have hxL : x ^ L = -1 := by
        rcases Finset.mem_insert.mp hx with rfl | hxΩ
        · exact hζp_pow
        · exact hΩ_pow x hxΩ
      have := congrArg (fun z : U.OK => (z : U.K)) hxL
      simp only [Subring.coe_pow, Subring.coe_neg, OneMemClass.coe_one] at this
      rw [this, neg_add_cancel]
    have hcard_le : (insert (ζ ^ p) Ω).card ≤ L := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      calc ((insert (ζ ^ p) Ω).image (fun x : U.OK => (x : U.K))).card
          ≤ P.roots.card := Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub_roots)
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ = L := by
          dsimp only [P]
          have hlt : (1 : U.K[X]).natDegree < (X ^ L : U.K[X]).natDegree := by
            rw [natDegree_one, natDegree_X_pow]; omega
          rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
    rw [Finset.card_insert_of_notMem hnot, hΩ_card] at hcard_le
    omega
  -- Map W_ζ ∣ A under σ : U.K ≃ₐ[ℚ_[p]] U.K
  have hW_dvd_A : (W ζ hζ_Ω).map U.OK.subtype ∣ A.map toK := by
    rw [hA_eq_prod_K]
    exact Finset.dvd_prod_of_mem (fun η : {x // x ∈ S} => (W η.1 (hS_sub η.2)).map U.OK.subtype) (Finset.mem_attach S ⟨ζ, hζ⟩)
  have hA_fix : (A.map toK).map σ.toRingHom = A.map toK := by
    rw [Polynomial.map_map]
    congr 1; ext n; simp [toK]
  have hσW_dvd_A : ((W ζ hζ_Ω).map U.OK.subtype).map σ.toRingHom ∣ A.map toK := by
    rw [← hA_fix]
    exact Polynomial.map_dvd σ.toRingHom hW_dvd_A
  have hσW_irr : Irreducible (((W ζ hζ_Ω).map U.OK.subtype).map σ.toRingHom) :=
    irreducible_map_ringEquiv σ.toRingEquiv (hW_irr ζ hζ_Ω)
  rw [hA_eq_prod_K] at hσW_dvd_A
  obtain ⟨η, _, hσW_dvd_Wη⟩ := hσW_irr.prime.exists_mem_finset_dvd hσW_dvd_A
  have hσW_eq_Wη : ((W ζ hζ_Ω).map U.OK.subtype).map σ.toRingHom = (W η.1 (hS_sub η.2)).map U.OK.subtype := by
    rcases hσW_dvd_Wη with ⟨u, hu⟩
    have hm1 := ((hW_props ζ hζ_Ω).1.map U.OK.subtype).map σ.toRingHom
    have hm2 := (hW_props η.1 (hS_sub η.2)).1.map U.OK.subtype
    have hu_m : u.Monic := by
      have h1 := congrArg Polynomial.leadingCoeff hu
      rw [hm2.leadingCoeff, leadingCoeff_mul, hm1.leadingCoeff, one_mul] at h1; exact h1.symm
    have hu_deg : u.natDegree = 0 := by
      have h1 := congrArg Polynomial.natDegree hu
      rw [(hW_props η.1 (hS_sub η.2)).1.natDegree_map, (hW_props η.1 (hS_sub η.2)).2.1,
        natDegree_mul hm1.ne_zero hu_m.ne_zero,
        ((hW_props ζ hζ_Ω).1.map U.OK.subtype).natDegree_map,
        (hW_props ζ hζ_Ω).1.natDegree_map,
        (hW_props ζ hζ_Ω).2.1] at h1; omega
    rw [hu, Polynomial.eq_one_of_monic_natDegree_zero hu_m hu_deg, mul_one]
  -- Compare constant terms to deduce ‖okVal (ζ^p - η.1)‖ < 1, hence ζ^p = η.1 ∈ S
  have hc0_eq : σ ((W ζ hζ_Ω).coeff 0 : U.K) = ((W η.1 (hS_sub η.2)).coeff 0 : U.K) := by
    have h1 := congrArg (fun P => P.coeff 0) hσW_eq_Wη
    simpa [coeff_map] using h1
  rcases (hW_props ζ hζ_Ω).2.2.2.1 with ⟨u₁, hu₁⟩
  rcases (hW_props η.1 (hS_sub η.2)).2.2.2.1 with ⟨u₂, hu₂⟩
  have hσq : σ (qOK : U.K) = (qOK : U.K) := by
    simp [qOK]
  have hdiff_K : ((σ (ζ : U.K) - (η.1 : U.K)) * (qOK : U.K) : PadicAlgCl p) =
      ((σ (u₁ : U.K) - (u₂ : U.K)) : PadicAlgCl p) * (U.okVal qOK) ^ 2 := by
    have h1 : σ ((W ζ hζ_Ω).coeff 0 : U.K) + σ (ζ : U.K) * (qOK : U.K) =
        (qOK : U.K) ^ 2 * σ (u₁ : U.K) := by
      have := congrArg (fun z : U.OK => σ (z : U.K)) hu₁
      simpa [qOK] using this
    have h2 : ((W η.1 (hS_sub η.2)).coeff 0 : U.K) + (η.1 : U.K) * (qOK : U.K) =
        (qOK : U.K) ^ 2 * (u₂ : U.K) := by
      have := congrArg (fun z : U.OK => (z : U.K)) hu₂
      simpa [qOK] using this
    have h3 : (σ (ζ : U.K) - (η.1 : U.K)) * (qOK : U.K) =
        (σ (u₁ : U.K) - (u₂ : U.K)) * (qOK : U.K) ^ 2 := by
      linear_combination h1 - h2 - hc0_eq
    have := congrArg (fun z : U.K => (z : PadicAlgCl p)) h3
    simpa [U.okVal_apply] using this
  have hnorm_ση_lt1 : ‖(σ (ζ : U.K) : PadicAlgCl p) - (U.okVal η.1)‖ < 1 := by
    have hn := congrArg norm hdiff_K
    rw [norm_mul, norm_mul, norm_pow] at hn
    have hq_pos : 0 < ‖U.okVal qOK‖ := by rw [hqOK_norm]; exact zpow_pos hp_pos _
    have hu_le1 : ‖((σ (u₁ : U.K) - (u₂ : U.K)) : PadicAlgCl p)‖ ≤ 1 := by
      have h1 : ‖((σ (u₁ : U.K) : U.K) : PadicAlgCl p)‖ ≤ 1 := by rw [hσ_isom]; exact u₁.2
      have h2 : ‖((u₂ : U.K) : PadicAlgCl p)‖ ≤ 1 := u₂.2
      change ‖(σ (u₁ : U.K) : PadicAlgCl p) - ((u₂ : U.K) : PadicAlgCl p)‖ ≤ 1
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 (by rw [norm_neg]; exact h2))
    have hq_eq : ‖((qOK : U.K) : PadicAlgCl p)‖ = ‖U.okVal qOK‖ := rfl
    rw [hq_eq] at hn
    have hcancel : ‖(σ (ζ : U.K) : PadicAlgCl p) - U.okVal η.1‖ =
        ‖((σ (u₁ : U.K) - (u₂ : U.K)) : PadicAlgCl p)‖ * ‖U.okVal qOK‖ := by
      have hmul : ‖(σ (ζ : U.K) : PadicAlgCl p) - U.okVal η.1‖ * ‖U.okVal qOK‖ =
          (‖((σ (u₁ : U.K) - (u₂ : U.K)) : PadicAlgCl p)‖ * ‖U.okVal qOK‖) * ‖U.okVal qOK‖ := by
        have : ‖((σ (ζ : U.K) - (η.1 : U.K)) : PadicAlgCl p)‖ =
            ‖(σ (ζ : U.K) : PadicAlgCl p) - U.okVal η.1‖ := rfl
        rw [← this, hn]; ring
      exact mul_right_cancel₀ hq_pos.ne' hmul
    rw [hcancel]
    exact (mul_le_of_le_one_left hq_pos.le hu_le1).trans_lt hqOK_lt1
  have hnorm_ζpη_lt1 : ‖U.okVal (ζ ^ p - η.1)‖ < 1 := by
    have hrew : U.okVal (ζ ^ p - η.1) =
        -((σ (ζ : U.K) : PadicAlgCl p) - (U.okVal ζ) ^ p) +
        ((σ (ζ : U.K) : PadicAlgCl p) - U.okVal η.1) := by
      rw [map_sub, map_pow]; ring
    rw [hrew]
    have h1 : ‖-((σ (ζ : U.K) : PadicAlgCl p) - (U.okVal ζ) ^ p)‖ < 1 := by
      rw [norm_neg]; exact hσ_frob ζ
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 hnorm_ση_lt1)
  have hζp_eq_η : ζ ^ p = η.1 := by
    by_contra hne
    have h1 := hΩ_sep (ζ ^ p) hζp_Ω η.1 (hS_sub η.2) hne
    linarith
  rw [hζp_eq_η]
  exact η.2

set_option maxHeartbeats 3000000 in
private lemma subproduct_congruence {p E H L r r_unr : ℕ} [hp : Fact p.Prime]
    (hpL : ¬ p ∣ L) (hE : 2 ≤ E) (hr1 : 1 ≤ r)
    (U : UnramifiedData p r_unr) (Ω : Finset U.OK)
    (W : ∀ ζ : U.OK, ζ ∈ Ω → U.OK[X])
    (hW_props : ∀ ζ (hζ : ζ ∈ Ω),
      (W ζ hζ).Monic ∧ (W ζ hζ).natDegree = E ∧
      (∀ k < E, ((p : U.OK)^H) ∣ (W ζ hζ).coeff k) ∧
      (((p : U.OK)^H) ^ 2 ∣ (W ζ hζ).coeff 0 + ζ * ((p : U.OK)^H)) ∧
      (((p : U.OK)^H) ^ 2 ∣ (W ζ hζ).coeff 1 + ζ * ((p : U.OK)^H) * U.padicIntToOK (invNatPadicInt p L hpL)))
    {A : ℤ[X]} (hA0 : (A.eval 0).natAbs = (p ^ H) ^ r)
    (S : Finset U.OK) (hS_sub : S ⊆ Ω) (hS_card : S.card = r)
    (hA_eq_prod_OK : A.map (Int.castRingHom U.OK) = ∏ ζ ∈ S.attach, W ζ.1 (hS_sub ζ.2)) :
    (A.eval 0 ∣ A.coeff 1) ∧
    (((p ^ H : ℕ) : ℤ) ∣ (L : ℤ) * (-A.coeff (r * E - 1) + A.coeff 1 / A.eval 0) - (r : ℤ)) := by
  classical
  let qOK : U.OK := (p : U.OK) ^ H
  -- Step 5: Extract A.eval 0 ∣ A.coeff 1 and (p^H : ℤ) ∣ L * D - r
  -- Helper: (p^N : U.OK) ∣ (n : U.OK) ↔ (p^N : ℤ) ∣ n
  have hZ_dvd_iff : ∀ (N : ℕ) (n : ℤ), (p : U.OK) ^ N ∣ (n : U.OK) ↔ ((p : ℤ) ^ N) ∣ n := by
    intro N n
    constructor
    · rintro ⟨t, ht⟩
      have hn_le : ‖((n : ℚ_[p]) : PadicAlgCl p)‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := by
        have h1 : U.okVal (n : U.OK) = ((n : ℚ_[p]) : PadicAlgCl p) := by simp [U.okVal_apply]
        rw [← h1, ht, map_mul, map_pow, norm_mul, norm_pow, U.okVal_p_norm, inv_pow, zpow_neg, zpow_natCast]
        exact mul_le_of_le_one_right (by positivity) t.2
      rw [PadicAlgCl.norm_extends] at hn_le
      exact (Padic.norm_int_le_pow_iff_dvd (p := p) n N).mp hn_le
    · rintro ⟨t, ht⟩
      refine ⟨(t : U.OK), ?_⟩
      have := congrArg (Int.castRingHom U.OK) ht
      simpa using this
  -- 5a: qOK ∣ A.coeff (r * E - 1)
  have hAd1_dvd : ((p ^ H : ℕ) : ℤ) ∣ A.coeff (r * E - 1) := by
    rw [Nat.cast_pow, ← hZ_dvd_iff H]
    have hcoeff_eq : (A.coeff (r * E - 1) : U.OK) = ∑ ζ ∈ S.attach, (W ζ.1 (hS_sub ζ.2)).coeff (E - 1) := by
      have h1 := congrArg (fun P => P.coeff (r * E - 1)) hA_eq_prod_OK
      rw [coeff_map] at h1
      refine h1.trans ?_
      have hcard_eq : S.attach.card * E - 1 = r * E - 1 := by rw [Finset.card_attach, hS_card]
      rw [← hcard_eq]
      have hS_ne : S.attach.Nonempty := Finset.card_pos.mp (by rw [Finset.card_attach, hS_card]; omega)
      exact coeff_prod_monic_pred S.attach hS_ne (fun ζ => W ζ.1 (hS_sub ζ.2)) E (by omega)
        (fun ζ _ => (hW_props ζ.1 (hS_sub ζ.2)).1)
        (fun ζ _ => (hW_props ζ.1 (hS_sub ζ.2)).2.1)
    rw [hcoeff_eq]
    apply Finset.dvd_sum
    intro ζ _
    exact (hW_props ζ.1 (hS_sub ζ.2)).2.2.1 (E - 1) (by omega)
  -- 5b: qOK^(r+1) ∣ L * A.coeff 1 - r * A.coeff 0
  have hLA1_dvd : ((p : ℤ) ^ (H * (r + 1))) ∣ (L : ℤ) * A.coeff 1 - (r : ℤ) * A.coeff 0 := by
    rw [← hZ_dvd_iff (H * (r + 1))]
    have hpow_q : (p : U.OK) ^ (H * (r + 1)) = qOK ^ (r + 1) := by dsimp only [qOK]; rw [pow_mul]
    rw [hpow_q]
    have hA1_eq : (A.coeff 1 : U.OK) =
        ∑ ζ ∈ S.attach, (W ζ.1 (hS_sub ζ.2)).coeff 1 * ∏ η ∈ S.attach.erase ζ, (W η.1 (hS_sub η.2)).coeff 0 := by
      have h1 := congrArg (fun P => P.coeff 1) hA_eq_prod_OK
      rw [coeff_map] at h1
      exact h1.trans (coeff_one_prod S.attach (fun ζ => W ζ.1 (hS_sub ζ.2)))
    have hA0_eq : (A.coeff 0 : U.OK) = ∏ η ∈ S.attach, (W η.1 (hS_sub η.2)).coeff 0 := by
      have h1 := congrArg (fun P => P.coeff 0) hA_eq_prod_OK
      rw [coeff_map] at h1
      refine h1.trans ?_
      rw [coeff_zero_eq_eval_zero, eval_prod]
      exact Finset.prod_congr rfl fun η _ => (coeff_zero_eq_eval_zero (p := W η.1 (hS_sub η.2))).symm
    have hrA0_eq : (r : U.OK) * (A.coeff 0 : U.OK) =
        ∑ ζ ∈ S.attach, (W ζ.1 (hS_sub ζ.2)).coeff 0 * ∏ η ∈ S.attach.erase ζ, (W η.1 (hS_sub η.2)).coeff 0 := by
      have hterm : ∀ ζ ∈ S.attach,
          (W ζ.1 (hS_sub ζ.2)).coeff 0 * ∏ η ∈ S.attach.erase ζ, (W η.1 (hS_sub η.2)).coeff 0 = (A.coeff 0 : U.OK) := by
        intro ζ hζ
        rw [hA0_eq, Finset.mul_prod_erase S.attach (fun η => (W η.1 (hS_sub η.2)).coeff 0) hζ]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_attach, hS_card, nsmul_eq_mul]
    have hcast_eq : (((L : ℤ) * A.coeff 1 - (r : ℤ) * A.coeff 0 : ℤ) : U.OK) =
        ∑ ζ ∈ S.attach, ((L : U.OK) * (W ζ.1 (hS_sub ζ.2)).coeff 1 - (W ζ.1 (hS_sub ζ.2)).coeff 0) *
          ∏ η ∈ S.attach.erase ζ, (W η.1 (hS_sub η.2)).coeff 0 := by
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      rw [hA1_eq, hrA0_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ζ _ => by ring
    rw [hcast_eq]
    apply Finset.dvd_sum
    intro ζ hζ
    have hterm_q2 : qOK ^ 2 ∣ (L : U.OK) * (W ζ.1 (hS_sub ζ.2)).coeff 1 - (W ζ.1 (hS_sub ζ.2)).coeff 0 := by
      rcases (hW_props ζ.1 (hS_sub ζ.2)).2.2.2.1 with ⟨u₀, hu₀⟩
      rcases (hW_props ζ.1 (hS_sub ζ.2)).2.2.2.2 with ⟨u₁, hu₁⟩
      have hLinv : (L : U.OK) * U.padicIntToOK (invNatPadicInt p L hpL) = 1 := by
        have h1 := congrArg U.padicIntToOK (mul_invNatPadicInt p L hpL)
        simpa using h1
      refine ⟨(L : U.OK) * u₁ - u₀, ?_⟩
      linear_combination (L : U.OK) * hu₁ - hu₀ - ζ * qOK * hLinv
    have hprod_qr : qOK ^ (r - 1) ∣ ∏ η ∈ S.attach.erase ζ, (W η.1 (hS_sub η.2)).coeff 0 := by
      have hcard_er : (S.attach.erase ζ).card = r - 1 := by
        rw [Finset.card_erase_of_mem hζ, Finset.card_attach, hS_card]
      rw [← hcard_er, ← Finset.prod_const]
      refine Finset.prod_dvd_prod_of_dvd _ _ ?_
      intro η _
      exact (hW_props η.1 (hS_sub η.2)).2.2.1 0 (by omega)
    have hexp : r + 1 = 2 + (r - 1) := by omega
    rw [hexp, pow_add]
    exact mul_dvd_mul hterm_q2 hprod_qr
  -- 5c: Deduce A.eval 0 ∣ A.coeff 1 and (p^H : ℤ) ∣ L * D - r
  have hA0_eq_coeff : A.eval 0 = A.coeff 0 := (coeff_zero_eq_eval_zero (p := A)).symm
  have hA0_dvd_A1 : A.eval 0 ∣ A.coeff 1 := by
    have hq_r_dvd : ((p : ℤ) ^ (H * r)) ∣ (L : ℤ) * A.coeff 1 - (r : ℤ) * A.coeff 0 :=
      dvd_trans (pow_dvd_pow (p : ℤ) (by nlinarith : H * r ≤ H * (r + 1))) hLA1_dvd
    have hq_r_dvd_A0 : ((p : ℤ) ^ (H * r)) ∣ A.coeff 0 := by
      rw [← hA0_eq_coeff]
      have : ((p ^ (H * r) : ℕ) : ℤ) ∣ A.eval 0 :=
        Int.natCast_dvd.mpr (by rw [hA0, ← pow_mul])
      simpa using this
    have hq_r_dvd_LA1 : ((p : ℤ) ^ (H * r)) ∣ (L : ℤ) * A.coeff 1 := by
      have := dvd_add hq_r_dvd (dvd_mul_of_dvd_right hq_r_dvd_A0 (r : ℤ))
      simpa using this
    have hcopN : Nat.Coprime (p ^ (H * r)) L :=
      (hp.out.coprime_iff_not_dvd.mpr hpL).pow_left (H * r)
    have hq_r_dvd_A1 : ((p : ℤ) ^ (H * r)) ∣ A.coeff 1 := by
      have h1 : p ^ (H * r) ∣ L * (A.coeff 1).natAbs := by
        have h2 : p ^ (H * r) ∣ ((L : ℤ) * A.coeff 1).natAbs :=
          Int.natCast_dvd.mp (by simpa [Nat.cast_pow] using hq_r_dvd_LA1)
        simpa [Int.natAbs_mul, Int.natAbs_natCast] using h2
      have h3 : p ^ (H * r) ∣ (A.coeff 1).natAbs := hcopN.dvd_of_dvd_mul_left h1
      simpa [Nat.cast_pow] using Int.natCast_dvd.mpr h3
    have hA0_abs_eq : (A.eval 0).natAbs = p ^ (H * r) := by rw [hA0, pow_mul]
    rcases Int.natAbs_eq (A.eval 0) with h | h
    · rw [h, hA0_abs_eq]; simpa using hq_r_dvd_A1
    · rw [h, hA0_abs_eq]; exact neg_dvd.mpr (by simpa using hq_r_dvd_A1)
  have hcongr : ((p ^ H : ℕ) : ℤ) ∣ (L : ℤ) * (-A.coeff (r * E - 1) + A.coeff 1 / A.eval 0) - (r : ℤ) := by
    have hA1_eq : A.coeff 1 = A.eval 0 * (A.coeff 1 / A.eval 0) :=
      (Int.mul_ediv_cancel' hA0_dvd_A1).symm
    have hfac_LA1 : (L : ℤ) * A.coeff 1 - (r : ℤ) * A.coeff 0 =
        A.eval 0 * ((L : ℤ) * (A.coeff 1 / A.eval 0) - (r : ℤ)) := by
      rw [← hA0_eq_coeff]
      linear_combination (L : ℤ) * hA1_eq
    rw [hfac_LA1] at hLA1_dvd
    have hA0_abs_eq : (A.eval 0).natAbs = p ^ (H * r) := by rw [hA0, pow_mul]
    have hpow_split : (p : ℤ) ^ (H * (r + 1)) = (p : ℤ) ^ (H * r) * (p : ℤ) ^ H := by
      rw [← pow_add]; congr 1
    have hq_dvd_k1 : ((p ^ H : ℕ) : ℤ) ∣ (L : ℤ) * (A.coeff 1 / A.eval 0) - (r : ℤ) := by
      rw [Nat.cast_pow]
      have hpr_ne : ((p : ℤ) ^ (H * r)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
      rcases Int.natAbs_eq (A.eval 0) with h | h
      · rw [h, hA0_abs_eq, Nat.cast_pow]
        rw [h, hA0_abs_eq, Nat.cast_pow, hpow_split] at hLA1_dvd
        exact (mul_dvd_mul_iff_left hpr_ne).mp hLA1_dvd
      · rw [h, hA0_abs_eq, Nat.cast_pow]
        rw [h, hA0_abs_eq, Nat.cast_pow, hpow_split, neg_mul] at hLA1_dvd
        have hLA1' := dvd_neg.mp hLA1_dvd
        exact (mul_dvd_mul_iff_left hpr_ne).mp hLA1'
    have hrew : (L : ℤ) * (-A.coeff (r * E - 1) + A.coeff 1 / A.eval 0) - (r : ℤ) =
        ((L : ℤ) * (A.coeff 1 / A.eval 0) - (r : ℤ)) - (L : ℤ) * A.coeff (r * E - 1) := by ring
    rw [hrew]
    exact dvd_sub hq_dvd_k1 (dvd_mul_of_dvd_right hAd1_dvd (L : ℤ))
  exact ⟨hA0_dvd_A1, hcongr⟩

set_option maxHeartbeats 3500000 in
/-- **Lemma 3 & Congruence `q ∣ L * D - r` (`¬ p ∣ L`)** (over an explicit unramified extension `U`). -/
private theorem local_weierstrass_and_congr_aux {p L E H r r_unr : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (hL : 2 ≤ L) (hpL : ¬ p ∣ L) (hE : 2 ≤ E) (hH : 1 ≤ H) (hcop : Nat.Coprime E H)
    (hr1 : 1 ≤ r) (_hrL : r < L)
    (U : UnramifiedData p r_unr) (Ω : Finset U.OK)
    (hΩ_card : Ω.card = L)
    (hΩ_pow : ∀ ζ ∈ Ω, ζ ^ L = -1)
    (hΩ_sep : ∀ ζ₁ ∈ Ω, ∀ ζ₂ ∈ Ω, ζ₁ ≠ ζ₂ → ‖U.okVal (ζ₁ - ζ₂)‖ = 1)
    {A C : ℤ[X]} (hAm : A.Monic) (_hCm : C.Monic)
    (hAd : A.natDegree = r * E)
    (hA0 : (A.eval 0).natAbs = (p ^ H) ^ r)
    (hAbar : A.map (Int.castRingHom (ZMod p)) = X ^ A.natDegree)
    (hfac : A * C = X ^ (L * E + 1) - X ^ (L * E) - Polynomial.C (((p : ℤ) ^ H) ^ L)) :
    (A.eval 0 ∣ A.coeff 1) ∧
    (((p ^ H : ℕ) : ℤ) ∣ (L : ℤ) * (-A.coeff (r * E - 1) + A.coeff 1 / A.eval 0) - (r : ℤ)) ∧
    (∃ S : Finset U.OK, S ⊆ Ω ∧ S.card = r ∧ (∀ ζ ∈ S, ζ ^ p ∈ S)) := by
  classical
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  let B_OK : PowerSeries U.OK := (binomNegInv p L hpL).map U.padicIntToOK
  have hB_pow : (1 - PowerSeries.X : PowerSeries U.OK) * B_OK ^ L = 1 := by
    have h1 := congrArg (PowerSeries.map U.padicIntToOK) (one_sub_X_mul_binomNegInv_pow p L hpL)
    simpa [B_OK, map_mul, map_sub, map_one, map_pow, PowerSeries.map_X] using h1
  have hB0 : PowerSeries.constantCoeff B_OK = 1 := by
    change U.padicIntToOK (PowerSeries.constantCoeff (binomNegInv p L hpL)) = 1
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, binomNegInv_coeff_zero, map_one]
  have hB1 : PowerSeries.coeff 1 B_OK = U.padicIntToOK (invNatPadicInt p L hpL) := by
    change U.padicIntToOK (PowerSeries.coeff 1 (binomNegInv p L hpL)) = _
    rw [binomNegInv_coeff_one]
  let qOK : U.OK := (p : U.OK) ^ H
  have hqOK_norm : ‖U.okVal qOK‖ = (p : ℝ) ^ (-(H : ℤ)) := by
    simp only [qOK, map_pow, norm_pow, U.okVal_p_norm, inv_pow, zpow_neg, zpow_natCast]
  have hqOK_lt1 : ‖U.okVal qOK‖ < 1 := by
    rw [hqOK_norm, zpow_neg, zpow_natCast]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp_gt1 (by omega : H ≠ 0))
  have hqOK_ne : (qOK : U.K) ≠ 0 := by
    intro h0
    have h1 : U.okVal qOK = 0 := by rw [U.okVal_apply]; exact congrArg Subtype.val h0
    rw [h1, norm_zero] at hqOK_norm
    exact (zpow_pos hp_pos _).ne hqOK_norm
  have hW_ex : ∀ ζ ∈ Ω, ∃ (W : U.OK[X]) (U_ps : PowerSeries U.OK),
      (PowerSeries.X ^ E - PowerSeries.C (ζ * qOK) * B_OK).IsWeierstrassFactorization W U_ps := by
    intro ζ _
    have hV_mem : ζ * qOK ∈ IsLocalRing.maximalIdeal U.OK := by
      rw [U.OK_maximalIdeal_eq_span_p, Ideal.mem_span_singleton, ← U.OK_norm_lt_one_iff_p_dvd,
        map_mul, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ζ.2).trans_lt hqOK_lt1
    exact weierstrass_factor_exists E hV_mem B_OK
  choose W Ups hWU_spec using hW_ex
  have hW_props : ∀ ζ (hζ : ζ ∈ Ω),
      (W ζ hζ).Monic ∧ (W ζ hζ).natDegree = E ∧
      (∀ k < E, qOK ∣ (W ζ hζ).coeff k) ∧
      (qOK ^ 2 ∣ (W ζ hζ).coeff 0 + ζ * qOK) ∧
      (qOK ^ 2 ∣ (W ζ hζ).coeff 1 + ζ * qOK * U.padicIntToOK (invNatPadicInt p L hpL)) :=
    fun ζ hζ => weierstrass_factor_props hE U ζ qOK (U.padicIntToOK (invNatPadicInt p L hpL))
      B_OK hB0 hB1 hqOK_lt1 (hWU_spec ζ hζ)
  -- Step 2: Product identity P_W = ∏ W_ζ divides F_OK = X^(LE+1) - X^(LE) - qOK^L in U.OK[X]
  let F_OK : U.OK[X] := X ^ (L * E + 1) - X ^ (L * E) - Polynomial.C (qOK ^ L)
  let P_W : U.OK[X] := ∏ ζ ∈ Ω.attach, W ζ.1 ζ.2
  have hPW_monic : P_W.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun ζ _ => (hW_props ζ.1 ζ.2).1
  have hPW_deg : P_W.natDegree = L * E := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun ζ _ => (hW_props ζ.1 ζ.2).1]
    have hsum : ∑ ζ ∈ Ω.attach, (W ζ.1 ζ.2).natDegree = ∑ _ζ ∈ Ω.attach, E :=
      Finset.sum_congr rfl fun ζ _ => (hW_props ζ.1 ζ.2).2.1
    rw [hsum, Finset.sum_const, Finset.card_attach, hΩ_card, smul_eq_mul]
  have hPW_dist : ∀ k < L * E, (p : U.OK) ∣ P_W.coeff k := by
    -- Each W_ζ ≡ X^E (mod p), so P_W ≡ X^(L*E) (mod p)
    have hmod_p : P_W.map (IsLocalRing.residue U.OK) = X ^ (L * E) := by
      dsimp only [P_W]
      rw [Polynomial.map_prod]
      have hprod : ∏ ζ ∈ Ω.attach, (W ζ.1 ζ.2).map (IsLocalRing.residue U.OK) =
          ∏ _ζ ∈ Ω.attach, (X ^ E : (IsLocalRing.ResidueField U.OK)[X]) := by
        refine Finset.prod_congr rfl fun ζ _ => ?_
        ext k; rw [coeff_map, coeff_X_pow]
        by_cases hk : k = E
        · subst hk; rw [if_pos rfl, ← (hW_props ζ.1 ζ.2).2.1, (hW_props ζ.1 ζ.2).1.coeff_natDegree, map_one]
        · rw [if_neg hk]
          by_cases hlt : k < E
          · have hp_dvd : (p : U.OK) ∣ (W ζ.1 ζ.2).coeff k :=
              dvd_trans (dvd_pow_self (p : U.OK) (by omega : H ≠ 0)) ((hW_props ζ.1 ζ.2).2.2.1 k hlt)
            exact (IsLocalRing.residue_eq_zero_iff _).mpr
              (by rw [U.OK_maximalIdeal_eq_span_p, Ideal.mem_span_singleton]; exact hp_dvd)
          · rw [coeff_eq_zero_of_natDegree_lt (by rw [(hW_props ζ.1 ζ.2).2.1]; omega), map_zero]
      rw [hprod, Finset.prod_const, Finset.card_attach, hΩ_card, ← pow_mul, mul_comm E L]
    intro k hk
    have h0 : IsLocalRing.residue U.OK (P_W.coeff k) = 0 := by
      have h1 := congrArg (fun P => P.coeff k) hmod_p
      rw [coeff_map, coeff_X_pow, if_neg (ne_of_lt hk)] at h1
      exact h1
    rw [IsLocalRing.residue_eq_zero_iff, U.OK_maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h0
    exact h0
  have hPW_dvd_F : P_W ∣ F_OK :=
    weierstrass_prod_dvd_trinomial hL U Ω hΩ_card hΩ_pow qOK hqOK_ne B_OK hB_pow hB0
      W Ups hWU_spec hPW_monic hPW_deg hPW_dist
  -- Step 3: Each W ζ mapped to U.K[X] is irreducible, and A_K = ∏_{ζ ∈ S} W_ζ
  let toOK : ℤ →+* U.OK := Int.castRingHom U.OK
  let toK : ℤ →+* U.K := Int.castRingHom U.K
  have htoK_eq : toK = U.OK.subtype.comp toOK := by ext n; simp [toK, toOK]
  have hW_irr := factors_irreducible hL hpL hE hH hcop U Ω W hW_props hPW_dvd_F
  have hA_dvd_PW : A.map toK ∣ P_W.map U.OK.subtype :=
    factor_dvd_over_field hL hE hH U hAm hAbar hfac P_W hPW_monic hPW_deg hPW_dist hPW_dvd_F
  let f : U.OK → U.K[X] := fun ζ =>
    if hζ : ζ ∈ Ω then (W ζ hζ).map U.OK.subtype else 1
  have hf (ζ : U.OK) (hζ : ζ ∈ Ω) : f ζ = (W ζ hζ).map U.OK.subtype := dif_pos hζ
  have hfacW : ∀ ζ ∈ Ω, (f ζ).Monic ∧ Irreducible (f ζ) := by
    intro ζ hζ
    rw [hf ζ hζ]
    exact ⟨(hW_props ζ hζ).1.map _, hW_irr ζ hζ⟩
  have hdvdW : A.map toK ∣ ∏ ζ ∈ Ω, f ζ := by
    have h : P_W.map U.OK.subtype = ∏ ζ ∈ Ω, f ζ := by
      dsimp only [P_W]
      rw [Polynomial.map_prod, ← Finset.prod_attach Ω]
      exact Finset.prod_congr rfl fun ζ _ => (hf ζ.1 ζ.2).symm
    exact h ▸ hA_dvd_PW
  obtain ⟨S, hS_sub, hA_eq⟩ := monic_dvd_prod_subprod Ω f hfacW (hAm.map _) hdvdW
  have hA_eq_prod_K : A.map toK = ∏ ζ ∈ S.attach, (W ζ.1 (hS_sub ζ.2)).map U.OK.subtype := by
    rw [hA_eq, ← Finset.prod_attach S]
    exact Finset.prod_congr rfl fun ζ _ => hf ζ.1 (hS_sub ζ.2)
  have hA_eq_prod_OK : A.map toOK = ∏ ζ ∈ S.attach, W ζ.1 (hS_sub ζ.2) := by
    apply Polynomial.map_injective U.OK.subtype Subtype.val_injective
    rw [Polynomial.map_map, ← htoK_eq, Polynomial.map_prod]
    exact hA_eq_prod_K
  have hS_card : S.card = r := by
    have hdeg := congrArg Polynomial.natDegree hA_eq_prod_OK
    rw [hAm.natDegree_map, hAd,
      Polynomial.natDegree_prod_of_monic _ _ fun ζ _ => (hW_props ζ.1 (hS_sub ζ.2)).1] at hdeg
    have hsum : ∑ ζ ∈ S.attach, (W ζ.1 (hS_sub ζ.2)).natDegree = S.card * E := by
      have h1 : ∑ ζ ∈ S.attach, (W ζ.1 (hS_sub ζ.2)).natDegree = ∑ _ζ ∈ S.attach, E :=
        Finset.sum_congr rfl fun ζ _ => (hW_props ζ.1 (hS_sub ζ.2)).2.1
      rw [h1, Finset.sum_const, Finset.card_attach, smul_eq_mul]
    rw [hsum] at hdeg
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < E) hdeg.symm
  -- Step 4: Frobenius invariance of S
  have hS_frob := subproduct_frobenius hp3 hL hpL hE hH U Ω hΩ_card hΩ_pow hΩ_sep W hW_props
    hW_irr (A := A) S hS_sub hA_eq_prod_K
  obtain ⟨hA0_dvd_A1, hcongr⟩ :=
    subproduct_congruence hpL hE hr1 U Ω W hW_props hA0 S hS_sub hS_card hA_eq_prod_OK
  exact ⟨hA0_dvd_A1, hcongr, ⟨S, hS_sub, hS_card, hS_frob⟩⟩

theorem local_weierstrass_and_congr {p L E H r : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (hL : 2 ≤ L) (hpL : ¬ p ∣ L) (hE : 2 ≤ E) (hH : 1 ≤ H) (hcop : Nat.Coprime E H)
    (hr1 : 1 ≤ r) (hrL : r < L)
    {A C : ℤ[X]} (hAm : A.Monic) (hCm : C.Monic)
    (hAd : A.natDegree = r * E)
    (hA0 : (A.eval 0).natAbs = (p ^ H) ^ r)
    (hAbar : A.map (Int.castRingHom (ZMod p)) = X ^ A.natDegree)
    (hfac : A * C = X ^ (L * E + 1) - X ^ (L * E) - Polynomial.C (((p : ℤ) ^ H) ^ L)) :
    (A.eval 0 ∣ A.coeff 1) ∧
    (((p ^ H : ℕ) : ℤ) ∣ (L : ℤ) * (-A.coeff (r * E - 1) + A.coeff 1 / A.eval 0) - (r : ℤ)) ∧
    (∃ (r_unr : ℕ) (U : UnramifiedData p r_unr) (Ω S : Finset U.OK),
      Ω.card = L ∧ S ⊆ Ω ∧ S.card = r ∧
      (∀ ζ ∈ Ω, ζ ^ L = -1) ∧
      (∀ ζ₁ ∈ Ω, ∀ ζ₂ ∈ Ω, ζ₁ ≠ ζ₂ → ‖U.okVal (ζ₁ - ζ₂)‖ = 1) ∧
      (∀ ζ ∈ S, ζ ^ p ∈ S)) := by
  obtain ⟨r_unr, hr_unr_pos, h2L_dvd⟩ := exists_unramified_deg_for_roots hp.out hp3 (by omega) hpL
  let U : UnramifiedData p r_unr := mkUnramifiedData p hr_unr_pos
  obtain ⟨Ω, hΩ_card, hΩ_pow, hΩ_sep⟩ := exists_neg_one_roots U (by omega) h2L_dvd
  obtain ⟨h1, h2, S, hS_sub, hS_card, hS_frob⟩ :=
    local_weierstrass_and_congr_aux hp3 hL hpL hE hH hcop hr1 hrL U Ω hΩ_card hΩ_pow hΩ_sep
      hAm hCm hAd hA0 hAbar hfac
  exact ⟨h1, h2, ⟨r_unr, U, Ω, S, hΩ_card, hS_sub, hS_card, hΩ_pow, hΩ_sep, hS_frob⟩⟩

/-! ### Part 4: Immediate Frobenius Corollaries for `L = 2` (`b = 1`) and `L = 4` (`b = 2`) -/

/-- For `p ≡ 3 (mod 4)` and `L = 2` (`b = 1`), any Frobenius-invariant subset `S ⊆ Ω`
(`Ω = {ζ : ζ^2 = -1}`, `Ω.card = 2`) has even cardinality, so `1 ≤ S.card < 2` is impossible. -/
theorem frobenius_subset_impossible_L2 {p r_unr : ℕ} [hp : Fact p.Prime] (hp3 : p % 4 = 3)
    (U : UnramifiedData p r_unr) {Ω S : Finset U.OK}
    (_hΩ_card : Ω.card = 2) (hS_sub : S ⊆ Ω)
    (hΩ_pow : ∀ ζ ∈ Ω, ζ ^ 2 = -1)
    (_hΩ_sep : ∀ ζ₁ ∈ Ω, ∀ ζ₂ ∈ Ω, ζ₁ ≠ ζ₂ → ‖U.okVal (ζ₁ - ζ₂)‖ = 1)
    (hS_frob : ∀ ζ ∈ S, ζ ^ p ∈ S) :
    ¬ (1 ≤ S.card ∧ S.card < 2) := by
  rintro ⟨hS1, hS2⟩
  have hcard1 : S.card = 1 := by omega
  rcases Finset.card_eq_one.mp hcard1 with ⟨ζ, rfl⟩
  have hζp_in : ζ ^ p ∈ ({ζ} : Finset U.OK) := hS_frob ζ (Finset.mem_singleton_self ζ)
  have hζp_eq : ζ ^ p = ζ := Finset.mem_singleton.mp hζp_in
  have hζ_sq : ζ ^ 2 = -1 := hΩ_pow ζ (hS_sub (Finset.mem_singleton_self ζ))
  -- Since p = 4t + 3, ζ^p = (ζ^2)^(2t+1) * ζ = (-1)^(2t+1) * ζ = -ζ
  have hp_mod : p = 2 * (p / 2) + 1 := by omega
  have hdiv_odd : Odd (p / 2) := by
    rw [Nat.odd_iff]; omega
  have hζp_neg : ζ ^ p = -ζ := by
    have h1 : ζ ^ p = ζ ^ (2 * (p / 2) + 1) := congrArg (ζ ^ ·) hp_mod
    rw [h1, pow_succ, pow_mul, hζ_sq, hdiv_odd.neg_one_pow]; ring
  rw [hζp_neg] at hζp_eq
  have h2ζ : (2 : U.OK) * ζ = 0 := by linear_combination -hζp_eq
  have h2_ne : (2 : U.OK) ≠ 0 := by
    intro h0
    have h1 := congrArg U.okVal h0
    simp only [map_ofNat, map_zero] at h1
    have h2n := congrArg norm h1
    rw [norm_zero] at h2n
    have hp_not2 : ¬ p ∣ 2 := by intro h; have := Nat.le_of_dvd (by norm_num) h; omega
    have hnorm2 : ‖(2 : PadicAlgCl p)‖ = 1 := by
      simpa using norm_natCast_eq_one_of_not_dvd (p := p) hp_not2
    linarith
  have hζ0 : ζ = 0 := (mul_eq_zero.mp h2ζ).resolve_left h2_ne
  rw [hζ0, zero_pow (by norm_num)] at hζ_sq
  exact one_ne_zero (neg_eq_zero.mp hζ_sq.symm)

/-- For `p ≡ 3 (mod 4)` and `L = 4` (`b = 2`), every Frobenius orbit on `Ω = {ζ : ζ^4 = -1}`
has size 2 (since `ζ^(p^2) = ζ` and `ζ^p ≠ ζ`), so any nonempty proper Frobenius-invariant
subset `S ⊆ Ω` (`1 ≤ S.card < 4`) has `S.card = 2`. -/
theorem frobenius_subset_card_eq_two_L4 {p r_unr : ℕ} [hp : Fact p.Prime] (hp3 : p % 4 = 3)
    (U : UnramifiedData p r_unr) {Ω S : Finset U.OK}
    (_hΩ_card : Ω.card = 4) (hS_sub : S ⊆ Ω)
    (hΩ_pow : ∀ ζ ∈ Ω, ζ ^ 4 = -1)
    (hS_frob : ∀ ζ ∈ S, ζ ^ p ∈ S)
    (hS1 : 1 ≤ S.card) (hS4 : S.card < 4) :
    S.card = 2 := by
  classical
  -- Show ζ^p ≠ ζ and (ζ^p)^p = ζ for every ζ ∈ Ω
  have hne_frob : ∀ ζ ∈ Ω, ζ ^ p ≠ ζ := by
    intro ζ hζ heq
    have hζ4 : ζ ^ 4 = -1 := hΩ_pow ζ hζ
    -- p % 8 = 3 or 7: in both cases ζ^p = ±ζ^3 ≠ ζ (since ζ^2 ≠ ±1)
    have hζ_ne0 : ζ ≠ 0 := fun h0 => by rw [h0, zero_pow (by norm_num)] at hζ4; exact one_ne_zero (neg_eq_zero.mp hζ4.symm)
    have h2_ne : (2 : U.OK) ≠ 0 := by
      intro h0
      have h1 := congrArg U.okVal h0
      simp only [map_ofNat, map_zero] at h1
      have h2n := congrArg norm h1
      rw [norm_zero] at h2n
      have hp_not2 : ¬ p ∣ 2 := by intro h; have := Nat.le_of_dvd (by norm_num) h; omega
      have hnorm2 : ‖(2 : PadicAlgCl p)‖ = 1 := by
        simpa using norm_natCast_eq_one_of_not_dvd (p := p) hp_not2
      linarith
    have hmod8 : p % 8 = 3 ∨ p % 8 = 7 := by omega
    have hζ8 : ζ ^ 8 = 1 := by rw [show (8 : ℕ) = 4 * 2 by norm_num, pow_mul, hζ4]; norm_num
    have hζp_pow : ζ ^ p = ζ ^ (p % 8) := by
      have h1 : ζ ^ p = ζ ^ (8 * (p / 8) + p % 8) := congrArg (ζ ^ ·) (Nat.div_add_mod p 8).symm
      rw [h1, pow_add, pow_mul, hζ8, one_pow, one_mul]
    rw [hζp_pow] at heq
    rcases hmod8 with h3 | h7
    · rw [h3] at heq
      -- ζ^3 = ζ ⇒ ζ * (ζ^2 - 1) = 0 ⇒ ζ^2 = 1 ⇒ ζ^4 = 1, contradicting ζ^4 = -1
      have hsq1 : ζ ^ 2 = 1 := by
        have hfac : ζ * (ζ ^ 2 - 1) = 0 := by linear_combination heq
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hζ_ne0)
      have h4 : ζ ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hsq1, one_pow]
      rw [h4] at hζ4
      exact h2_ne (by linear_combination hζ4)
    · rw [h7] at heq
      -- ζ^7 = ζ ⇒ ζ * (ζ^6 - 1) = 0 ⇒ ζ^6 = 1; also ζ^8 = 1 ⇒ ζ^2 = 1 ⇒ ζ^4 = 1, contradiction!
      have h6 : ζ ^ 6 = 1 := by
        have hfac : ζ * (ζ ^ 6 - 1) = 0 := by linear_combination heq
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hζ_ne0)
      have hsq1 : ζ ^ 2 = 1 := by
        have h1 : ζ ^ 6 * ζ ^ 2 = 1 := by rw [← pow_add]; exact hζ8
        rw [h6, one_mul] at h1; exact h1
      have h4 : ζ ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hsq1, one_pow]
      rw [h4] at hζ4
      exact h2_ne (by linear_combination hζ4)
  have hinv_frob : ∀ ζ ∈ Ω, (ζ ^ p) ^ p = ζ := by
    intro ζ hζ
    have hζ8 : ζ ^ 8 = 1 := by rw [show (8 : ℕ) = 4 * 2 by norm_num, pow_mul, hΩ_pow ζ hζ]; norm_num
    have hp2_mod : (p * p) % 8 = 1 := by
      have : p % 8 = 3 ∨ p % 8 = 7 := by omega
      rcases this with h | h <;> rw [Nat.mul_mod, h]
    rw [← pow_mul]
    have h1 : ζ ^ (p * p) = ζ ^ (8 * ((p * p) / 8) + (p * p) % 8) :=
      congrArg (ζ ^ ·) (Nat.div_add_mod (p * p) 8).symm
    rw [h1, pow_add, pow_mul, hζ8, one_pow, one_mul, hp2_mod, pow_one]
  -- S is a union of disjoint 2-element orbits {ζ, ζ^p}, hence Even S.card!
  have hS_even : Even S.card := by
    have hpair : ∀ T : Finset U.OK, T ⊆ Ω → (∀ ζ ∈ T, ζ ^ p ∈ T) → Even T.card := by
      intro T
      induction hn : T.card using Nat.strong_induction_on generalizing T with
      | h n ih =>
        intro hT_sub hT_frob
        by_cases hne : T.Nonempty
        · rcases hne with ⟨ζ, hζ⟩
          let T' := (T.erase ζ).erase (ζ ^ p)
          have hζp_T : ζ ^ p ∈ T := hT_frob ζ hζ
          have hne_pair : ζ ^ p ≠ ζ := hne_frob ζ (hT_sub hζ)
          have hζp_er : ζ ^ p ∈ T.erase ζ := Finset.mem_erase.mpr ⟨hne_pair, hζp_T⟩
          have hcard' : T'.card + 2 = T.card := by
            have h1 : T'.card + 1 = (T.erase ζ).card := Finset.card_erase_add_one hζp_er
            have h2 : (T.erase ζ).card + 1 = T.card := Finset.card_erase_add_one hζ
            omega
          have hT'_sub : T' ⊆ Ω := fun x hx =>
            hT_sub (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
          have hT'_frob : ∀ x ∈ T', x ^ p ∈ T' := by
            intro x hx
            have hx1 : x ≠ ζ ^ p := (Finset.mem_erase.mp hx).1
            have hx_er : x ∈ T.erase ζ := (Finset.mem_erase.mp hx).2
            have hx2 : x ≠ ζ := (Finset.mem_erase.mp hx_er).1
            have hxT : x ∈ T := (Finset.mem_erase.mp hx_er).2
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hT_frob x hxT⟩⟩
            · intro h; apply hx2
              have := congrArg (· ^ p) h
              rw [hinv_frob x (hT_sub hxT), hinv_frob ζ (hT_sub hζ)] at this
              exact this
            · intro h; apply hx1
              have := congrArg (· ^ p) h
              rw [hinv_frob x (hT_sub hxT)] at this
              exact this
          have hev' : Even T'.card := ih T'.card (by omega) T' rfl hT'_sub hT'_frob
          rw [← hn, ← hcard']
          exact hev'.add ⟨1, rfl⟩
        · rw [← hn, Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
          exact ⟨0, rfl⟩
    exact hpair S hS_sub hS_frob
  rcases hS_even with ⟨k, hk⟩
  omega

#print axioms exists_factor_without_real_roots
#print axioms trinomial_factor_signs_and_eval_one
#print axioms trinomial_factor_deg_and_const
#print axioms local_weierstrass_and_congr
#print axioms frobenius_subset_impossible_L2
#print axioms frobenius_subset_card_eq_two_L4

end Posed5837
