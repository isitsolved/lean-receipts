import Mathlib
import ATGBreakthroughs.ATGInputs
import ATGBreakthroughs.Path4_DynamicalZsigmondy
import ATGBreakthroughs.Path4_CanonicalHeight

/-!
# Path 4 (Part 3): Zero-Caveat Uniform Dynamical Zsigmondy Theorem over `ℚ`

Eliminates ALL abstract hypotheses from Path 4 (`h`, `h_hat`, `N_S`, `hvojta`, `hnonprim`,
`hfloor`) and proves the literal, starting-point-uniform Dynamical Zsigmondy theorem over `ℚ`
conditional **ONLY** on `ATGTheoremB_Proj`:

- **`dynamical_zsigmondy_poly_uniform`**: For **every** integer polynomial `f ∈ ℤ[X]` of degree
  `d ≥ 2` with `f(0) ≠ 0`, `f(f(0)) ≠ 0`, and `f(f(f(0))) ≠ 0`, there exists an explicit
  `N_eff : ℕ` (independent of the starting point `a`) such that for **every** wandering rational
  point `a ∈ ℚ` and every `n > N_eff`, `f^[n](a) ≠ 0` and the numerator of `f^[n](a)` possesses
  a **primitive prime divisor** `p` (dividing `|(f^[n](a)).num|` and not dividing
  `|(f^[j](a)).num|` for any `1 ≤ j < n` with `f^[j](a) ≠ 0`).
- **`dynamical_zsigmondy_unicritical_uniform`**: Immediate specialization to the unicritical
  family `f(x) = x^d + c` for all `d ≥ 2` and `c ∈ ℤ \ {0, -1}`.
-/

open scoped BigOperators
open Polynomial

namespace ATGBreakthroughs.Path4

/-- Iterate composition of a polynomial `f` with itself `m` times (`iterPoly f 0 = X`,
`iterPoly f (m + 1) = f.comp (iterPoly f m)`). -/
noncomputable def iterPoly {R : Type*} [Semiring R] (f : Polynomial R) : ℕ → Polynomial R
  | 0 => X
  | m + 1 => f.comp (iterPoly f m)

lemma eval_iterPoly {R : Type*} [CommRing R] (f : Polynomial R) (m : ℕ) (x : R) :
    (iterPoly f m).eval x = f.eval^[m] x := by
  induction m with
  | zero => simp [iterPoly]
  | succ m ih =>
    rw [iterPoly, Polynomial.eval_comp, ih, Function.iterate_succ_apply']

lemma map_iterPoly (f : Polynomial ℤ) (m : ℕ) :
    (iterPoly f m).map (Int.castRingHom ℚ) = iterPoly (f.map (Int.castRingHom ℚ)) m := by
  induction m with
  | zero => simp [iterPoly]
  | succ m ih =>
    simp [iterPoly, Polynomial.map_comp, ih]

lemma evalQ_iterPoly (f : Polynomial ℤ) (m : ℕ) (x : ℚ) :
    evalQ (iterPoly f m) x = (evalQ f)^[m] x := by
  unfold evalQ
  rw [map_iterPoly, eval_iterPoly]

lemma natDegree_iterPoly {R : Type*} [CommRing R] [IsDomain R] (f : Polynomial R) (m : ℕ) :
    (iterPoly f m).natDegree = f.natDegree ^ m := by
  induction m with
  | zero => simp [iterPoly]
  | succ m ih =>
    rw [iterPoly, Polynomial.natDegree_comp, ih, pow_succ, mul_comm]

/-- A primitive prime divisor of the `n`-th iterate `f^[n](a)` is a prime dividing the numerator
of `f^[n](a)` that does not divide the numerator of any earlier nonzero iterate `f^[j](a)`
(`1 ≤ j < n`). -/
def HasPrimitivePrimeDivisor (f : Polynomial ℤ) (a : ℚ) (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧
    p ∣ ((evalQ f)^[n] a).num.natAbs ∧
    ∀ j : ℕ, 1 ≤ j → j < n → (evalQ f)^[j] a ≠ 0 →
      ¬ (p ∣ ((evalQ f)^[j] a).num.natAbs)

/-! ## Step 1: Purely Algebraic Radical Degree Lower Bound `deg rad(f^[3]) ≥ d²` in `ℚ[X]` -/

lemma poly_div_mul_cancel {P D : Polynomial ℚ} (hD : D ∣ P) :
    P / D * D = P := by
  have h1 := EuclideanDomain.div_add_mod P D
  rw [EuclideanDomain.mod_eq_zero.mpr hD, add_zero, mul_comm] at h1
  exact h1

lemma isCoprime_of_dvd_poly {a b c d : Polynomial ℚ} (h : IsCoprime a b)
    (hc : c ∣ a) (hd : d ∣ b) : IsCoprime c d := by
  rcases h with ⟨u, v, huv⟩
  rcases hc with ⟨a', rfl⟩
  rcases hd with ⟨b', rfl⟩
  exact ⟨u * a', v * b', by linear_combination huv⟩

lemma gcd_mul_dvd_poly {A B C : Polynomial ℚ} :
    EuclideanDomain.gcd A (B * C) ∣ EuclideanDomain.gcd A B * EuclideanDomain.gcd A C := by
  set g := EuclideanDomain.gcd A (B * C)
  have hgA : g ∣ A := EuclideanDomain.gcd_dvd_left A (B * C)
  have hgBC : g ∣ B * C := EuclideanDomain.gcd_dvd_right A (B * C)
  have h1 : EuclideanDomain.gcd A B = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B :=
    EuclideanDomain.gcd_eq_gcd_ab A B
  have h2 : EuclideanDomain.gcd A C = A * EuclideanDomain.gcdA A C + C * EuclideanDomain.gcdB A C :=
    EuclideanDomain.gcd_eq_gcd_ab A C
  have hprod : EuclideanDomain.gcd A B * EuclideanDomain.gcd A C =
      A * (A * EuclideanDomain.gcdA A B * EuclideanDomain.gcdA A C +
        B * EuclideanDomain.gcdB A B * EuclideanDomain.gcdA A C +
        C * EuclideanDomain.gcdA A B * EuclideanDomain.gcdB A C) +
      (B * C) * (EuclideanDomain.gcdB A B * EuclideanDomain.gcdB A C) := by
    rw [h1, h2]; ring
  rw [hprod]
  exact dvd_add (dvd_mul_of_dvd_left hgA _) (dvd_mul_of_dvd_left hgBC _)

lemma gcd_comp_dvd_poly {A B h : Polynomial ℚ} :
    EuclideanDomain.gcd (A.comp h) (B.comp h) ∣ (EuclideanDomain.gcd A B).comp h := by
  have hbez : EuclideanDomain.gcd A B = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B :=
    EuclideanDomain.gcd_eq_gcd_ab A B
  have hcomp : (EuclideanDomain.gcd A B).comp h =
      (A.comp h) * ((EuclideanDomain.gcdA A B).comp h) +
      (B.comp h) * ((EuclideanDomain.gcdB A B).comp h) := by
    conv_lhs => rw [hbez]
    rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.mul_comp]
  rw [hcomp]
  exact dvd_add
    (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left _ _) _)
    (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right _ _) _)

lemma isCoprime_comp_of_eval_zero_ne {P H : Polynomial ℚ} (hP0 : P.eval 0 ≠ 0) :
    IsCoprime (P.comp H) H := by
  have hsplit : X * P.divX + C (P.eval 0) = P := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    exact Polynomial.X_mul_divX_add P
  have hcomp : H * (P.divX.comp H) + C (P.eval 0) = P.comp H := by
    have h := congrArg (fun u => u.comp H) hsplit
    simpa [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.C_comp] using h
  refine ⟨C (P.eval 0)⁻¹, -C (P.eval 0)⁻¹ * (P.divX.comp H), ?_⟩
  have hinv : C (P.eval 0)⁻¹ * C (P.eval 0) = (1 : Polynomial ℚ) := by
    rw [← map_mul, inv_mul_cancel₀ hP0, map_one]
  calc
    C (P.eval 0)⁻¹ * P.comp H + -C (P.eval 0)⁻¹ * (P.divX.comp H) * H
        = C (P.eval 0)⁻¹ * (P.comp H - H * (P.divX.comp H)) := by ring
    _ = C (P.eval 0)⁻¹ * C (P.eval 0) := by congr 1; linear_combination -hcomp
    _ = 1 := hinv

/-- Elementary proof that `P / gcd(P, P')` is squarefree for every nonzero `P ∈ ℚ[X]`. -/
lemma squarefree_div_gcd_derivative {P : Polynomial ℚ} (hP : P ≠ 0) :
    Squarefree (P / EuclideanDomain.gcd P (derivative P)) := by
  set D := EuclideanDomain.gcd P (derivative P)
  set Q := P / D
  have hDP : D ∣ P := EuclideanDomain.gcd_dvd_left P (derivative P)
  have hDP' : D ∣ derivative P := EuclideanDomain.gcd_dvd_right P (derivative P)
  have hPQD : P = Q * D := (poly_div_mul_cancel hDP).symm
  have hD_ne : D ≠ 0 := fun h0 => hP (by rw [hPQD, h0, mul_zero])
  have hQ_ne : Q ≠ 0 := fun h0 => hP (by rw [hPQD, h0, zero_mul])
  intro r hr
  by_contra hnotu
  have hr_ne : r ≠ 0 := by
    intro hr0
    rw [hr0, mul_zero] at hr
    exact hQ_ne (zero_dvd_iff.mp hr)
  have hr_deg : 1 ≤ r.natDegree := by
    by_contra hlt
    have hdeg0 : r.natDegree = 0 := by omega
    have hrc : r = C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : r.coeff 0 ≠ 0 := fun h => hr_ne (by rw [hrc, h, map_zero])
    exact hnotu (by rw [hrc]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
  have hex_not : ∃ k : ℕ, ¬ r ^ k ∣ D := by
    refine ⟨D.natDegree + 1, fun hdvd => ?_⟩
    have hle := Polynomial.natDegree_le_of_dvd hdvd hD_ne
    rw [Polynomial.natDegree_pow] at hle
    nlinarith
  classical
  set k₀ := Nat.find hex_not
  have hk0_not : ¬ r ^ k₀ ∣ D := Nat.find_spec hex_not
  have hk0_pos : 1 ≤ k₀ := by
    by_contra h0
    have hk0 : k₀ = 0 := by omega
    rw [hk0, pow_zero] at hk0_not
    exact hk0_not (one_dvd D)
  set m := k₀ - 1
  have hm_dvd : r ^ m ∣ D := by
    have h := Nat.find_min hex_not (show m < k₀ by omega)
    push Not at h
    exact h
  have hm1_not : ¬ r ^ (m + 1) ∣ D := by rwa [show m + 1 = k₀ by omega]
  have hr2_dvd : r ^ 2 ∣ Q := by simpa [sq] using hr
  have hrm2_dvd : r ^ (m + 2) ∣ P := by
    rw [hPQD, add_comm, pow_add]
    exact mul_dvd_mul hr2_dvd hm_dvd
  obtain ⟨W, hPW⟩ := hrm2_dvd
  have hrm1_dvd_P : r ^ (m + 1) ∣ P :=
    dvd_trans (pow_dvd_pow r (by omega : m + 1 ≤ m + 2)) ⟨W, hPW⟩
  have hrm1_dvd_P' : r ^ (m + 1) ∣ derivative P := by
    rw [hPW, derivative_mul, derivative_pow]
    have hpow_split : r ^ (m + 2) = r ^ (m + 1) * r := by rw [pow_succ]
    refine ⟨C ((m + 2 : ℕ) : ℚ) * derivative r * W + r * derivative W, ?_⟩
    rw [show m + 2 - 1 = m + 1 by omega, hpow_split]
    ring
  exact hm1_not (EuclideanDomain.dvd_gcd hrm1_dvd_P hrm1_dvd_P')

/-- In characteristic 0, `P / gcd(P, P')` has the exact same rational roots as `P`. -/
lemma eval_div_gcd_derivative_eq_zero_iff {P : Polynomial ℚ} (hP : P ≠ 0) (x : ℚ) :
    (P / EuclideanDomain.gcd P (derivative P)).eval x = 0 ↔ P.eval x = 0 := by
  set D := EuclideanDomain.gcd P (derivative P)
  set Q := P / D
  have hDP : D ∣ P := EuclideanDomain.gcd_dvd_left P (derivative P)
  have hDP' : D ∣ derivative P := EuclideanDomain.gcd_dvd_right P (derivative P)
  have hPQD : P = Q * D := (poly_div_mul_cancel hDP).symm
  have hD_ne : D ≠ 0 := fun h0 => hP (by rw [hPQD, h0, mul_zero])
  constructor
  · intro hQx
    rw [hPQD, Polynomial.eval_mul, hQx, zero_mul]
  · intro hPx
    by_contra hQne
    set r : Polynomial ℚ := X - C x
    have hr_prime : Prime r := (Polynomial.irreducible_X_sub_C x).prime
    have hr_not_Q : ¬ r ∣ Q := fun h => hQne (Polynomial.dvd_iff_isRoot.mp h)
    have hr_P : r ∣ P := Polynomial.dvd_iff_isRoot.mpr hPx
    have hr_deg : r.natDegree = 1 := Polynomial.natDegree_X_sub_C x
    have hex_not : ∃ k : ℕ, ¬ r ^ k ∣ D := by
      refine ⟨D.natDegree + 1, fun hdvd => ?_⟩
      have hle := Polynomial.natDegree_le_of_dvd hdvd hD_ne
      rw [Polynomial.natDegree_pow, hr_deg, mul_one] at hle
      omega
    classical
    set k₀ := Nat.find hex_not
    have hk0_not : ¬ r ^ k₀ ∣ D := Nat.find_spec hex_not
    have hr_D : r ∣ D := by
      rw [hPQD] at hr_P
      rcases hr_prime.dvd_or_dvd hr_P with hQ | hD
      · exact (hr_not_Q hQ).elim
      · exact hD
    have hk0_ge2 : 2 ≤ k₀ := by
      by_contra hlt
      have hcases : k₀ = 0 ∨ k₀ = 1 := by omega
      rcases hcases with h0 | h1
      · rw [h0, pow_zero] at hk0_not; exact hk0_not (one_dvd D)
      · rw [h1, pow_one] at hk0_not; exact hk0_not hr_D
    set m := k₀ - 1
    have hm1 : 1 ≤ m := by omega
    have hm_dvd_D : r ^ m ∣ D := by
      have h := Nat.find_min hex_not (show m < k₀ by omega)
      push Not at h
      exact h
    have hm1_not_D : ¬ r ^ (m + 1) ∣ D := by rwa [show m + 1 = k₀ by omega]
    have hm_dvd_P : r ^ m ∣ P := dvd_trans hm_dvd_D hDP
    obtain ⟨W, hPW⟩ := hm_dvd_P
    have hr_not_W : ¬ r ∣ W := by
      intro hrW
      obtain ⟨W', rfl⟩ := hrW
      have hrm1_P : r ^ (m + 1) ∣ P := ⟨W', by rw [hPW, pow_succ]; ring⟩
      rw [hPQD] at hrm1_P
      have hcop : IsCoprime (r ^ (m + 1)) Q :=
        (hr_prime.irreducible.coprime_iff_not_dvd.mpr hr_not_Q).pow_left
      exact hm1_not_D (hcop.dvd_of_dvd_mul_left hrm1_P)
    have hrm_dvd_P' : r ^ m ∣ derivative P := dvd_trans hm_dvd_D hDP'
    rw [hPW, derivative_mul, derivative_pow] at hrm_dvd_P'
    have hder_r : derivative r = 1 := by simp [r]
    rw [hder_r, mul_one] at hrm_dvd_P'
    have hrm_dvd_first : r ^ m ∣ C (m : ℚ) * r ^ (m - 1) * W := by
      have h2 : r ^ m ∣ r ^ m * derivative W := dvd_mul_right _ _
      have hsub := dvd_sub hrm_dvd_P' h2
      simpa [add_sub_cancel_right] using hsub
    have hsplit : r ^ m = r ^ (m - 1) * r := by
      conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ]
    rw [hsplit] at hrm_dvd_first
    have hrm1_ne : r ^ (m - 1) ≠ 0 := pow_ne_zero _ hr_prime.ne_zero
    have hr_dvd_mW : r ∣ C (m : ℚ) * W := by
      obtain ⟨Z, hZ⟩ := hrm_dvd_first
      refine ⟨Z, ?_⟩
      apply mul_left_cancel₀ hrm1_ne
      linear_combination hZ
    rcases hr_prime.dvd_or_dvd hr_dvd_mW with hCm | hW
    · have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hunit : IsUnit (C (m : ℚ)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hm_ne)
      exact hr_prime.not_isUnit (isUnit_of_dvd_unit hCm hunit)
    · exact hr_not_W hW

/-- Clearing denominators of a single polynomial `U ∈ ℚ[X]`. -/
lemma clear_denoms_rat_poly (U : Polynomial ℚ) :
    ∃ (c : ℕ) (U_int : Polynomial ℤ), 1 ≤ c ∧ U_int.map (Int.castRingHom ℚ) = C (c : ℚ) * U := by
  set c : ℕ := ∏ i ∈ U.support, (U.coeff i).den
  have hc_pos : 1 ≤ c := Finset.prod_pos fun i _ => (U.coeff i).den_pos
  have hden_dvd : ∀ i : ℕ, (U.coeff i).den ∣ c := by
    intro i
    by_cases hi : i ∈ U.support
    · exact Finset.dvd_prod_of_mem (fun j => (U.coeff j).den) hi
    · have hc0 : U.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      simp [hc0]
  set U_int : Polynomial ℤ :=
    ∑ i ∈ U.support, C ((U.coeff i).num * ((c / (U.coeff i).den : ℕ) : ℤ)) * X ^ i
  refine ⟨c, U_int, hc_pos, ?_⟩
  ext i
  simp only [U_int, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero, Int.coe_castRingHom]
  by_cases hi : i ∈ U.support
  · rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, Int.cast_mul, Int.cast_natCast]
      have hdvd := hden_dvd i
      have hmul_div : ((U.coeff i).den : ℚ) * ((c / (U.coeff i).den : ℕ) : ℚ) = (c : ℚ) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      have hnum : (U.coeff i) * ((U.coeff i).den : ℚ) = ((U.coeff i).num : ℚ) :=
        Rat.mul_den_eq_num (U.coeff i)
      calc
        ((U.coeff i).num : ℚ) * ((c / (U.coeff i).den : ℕ) : ℚ)
            = (U.coeff i * ((U.coeff i).den : ℚ)) * ((c / (U.coeff i).den : ℕ) : ℚ) := by rw [hnum]
        _ = U.coeff i * (((U.coeff i).den : ℚ) * ((c / (U.coeff i).den : ℕ) : ℚ)) := by ring
        _ = U.coeff i * (c : ℚ) := by rw [hmul_div]
        _ = (c : ℚ) * U.coeff i := by ring
    · intro j _ hji; simp [hji.symm]
    · intro hnot; exact (hnot hi).elim
  · have hc0 : U.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
    rw [hc0, mul_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp [hji.symm]

/-- **Theorem 4.8 (Purely Algebraic Depth-3 Radical Kernel & Degree Lower Bound)**:
For any `f ∈ ℤ[X]` with `d = f.natDegree ≥ 2`, `f(0) ≠ 0`, and `(f.comp f)(0) ≠ 0`, there exist
`G₃, H₃ ∈ ℤ[X]` and `L ≥ 1` such that:
1. `C (L : ℤ) * iterPoly f 3 = G₃ * H₃`;
2. `Squarefree (G₃.map (Int.castRingHom ℚ))`;
3. `d ^ 2 ≤ G₃.natDegree` (in particular `4 ≤ G₃.natDegree`);
4. `∀ x : ℚ, evalQ G₃ x = 0 ↔ evalQ (iterPoly f 3) x = 0`. -/
theorem exists_sqfree_kernel_iter3 {f : Polynomial ℤ} (hd : 2 ≤ f.natDegree)
    (h0_1 : f.eval 0 ≠ 0) (h0_2 : (f.comp f).eval 0 ≠ 0) :
    ∃ (L : ℕ) (G₃ H₃ : Polynomial ℤ), 1 ≤ L ∧
      C (L : ℤ) * iterPoly f 3 = G₃ * H₃ ∧
      Squarefree (G₃.map (Int.castRingHom ℚ)) ∧
      f.natDegree ^ 2 ≤ G₃.natDegree ∧
      (∀ x : ℚ, evalQ G₃ x = 0 ↔ evalQ (iterPoly f 3) x = 0) := by
  have hf_ne : f ≠ 0 := by intro h0; subst h0; simp at hd
  set d := f.natDegree
  set p : Polynomial ℚ := f.map (Int.castRingHom ℚ)
  have hp_deg : p.natDegree = d :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective f
  have hp_ne : p ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hp_deg; omega
  have hp0_1 : p.eval 0 ≠ 0 := by
    have h : p.eval 0 = ((f.eval 0 : ℤ) : ℚ) := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.coeff_map]
      simp
    rw [h]; exact Int.cast_ne_zero.mpr h0_1
  have hp0_2 : (p.comp p).eval 0 ≠ 0 := by
    have hmap : (f.comp f).map (Int.castRingHom ℚ) = p.comp p := Polynomial.map_comp _ _ _
    have h : (p.comp p).eval 0 = (((f.comp f).eval 0 : ℤ) : ℚ) := by
      rw [← hmap, ← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.coeff_map]
      simp
    rw [h]; exact Int.cast_ne_zero.mpr h0_2
  set p1 := p
  set p2 := p.comp p
  set p3 := p.comp p2
  have hp3_eq : p3 = (iterPoly f 3).map (Int.castRingHom ℚ) := by
    simp [iterPoly, p3, p2, p, Polynomial.map_comp]
  have hp2_deg : p2.natDegree = d ^ 2 := by
    rw [Polynomial.natDegree_comp, hp_deg, sq]
  have hp3_deg : p3.natDegree = d ^ 3 := by
    rw [Polynomial.natDegree_comp, hp_deg, hp2_deg]; ring
  have hp3_ne : p3 ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hp3_deg
    have : 1 ≤ d ^ 3 := pow_pos (by omega : 0 < d) 3
    omega
  have hcop12 : IsCoprime p2 p1 := isCoprime_comp_of_eval_zero_ne hp0_1
  have hcop23 : IsCoprime p3 p2 := isCoprime_comp_of_eval_zero_ne hp0_1
  have hcop13 : IsCoprime p3 p1 := by
    have hrew : p3 = p2.comp p1 := by simp [p3, p2, p1, Polynomial.comp_assoc]
    rw [hrew]
    exact isCoprime_comp_of_eval_zero_ne hp0_2
  set g1 := EuclideanDomain.gcd p1 (derivative p)
  set g2 := EuclideanDomain.gcd p2 (derivative p)
  set g3 := EuclideanDomain.gcd p3 (derivative p)
  have hdp_ne : derivative p ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun u => u.coeff (d - 1)) h0
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, Nat.sub_add_cancel (by omega : 1 ≤ d),
      ← hp_deg, Polynomial.coeff_natDegree, hp_deg] at hcoeff
    have hd_cast : ((d - 1 : ℕ) : ℚ) + 1 = (d : ℚ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ d)
    rw [hd_cast] at hcoeff
    have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlc_ne : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp_ne
    exact mul_ne_zero hlc_ne hd_ne hcoeff
  have hcop_g12 : IsCoprime g1 g2 :=
    isCoprime_of_dvd_poly hcop12.symm (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _)
  have hcop_g13 : IsCoprime g1 g3 :=
    isCoprime_of_dvd_poly hcop13.symm (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _)
  have hcop_g23 : IsCoprime g2 g3 :=
    isCoprime_of_dvd_poly hcop23.symm (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _)
  have hg12_dvd : g1 * g2 ∣ derivative p :=
    hcop_g12.mul_dvd (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _)
  have hg123_dvd : g1 * g2 * g3 ∣ derivative p :=
    (hcop_g13.mul_left hcop_g23).mul_dvd hg12_dvd (EuclideanDomain.gcd_dvd_right _ _)
  have hg1_ne : g1 ≠ 0 := fun h0 => hdp_ne (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right _ _))
  have hg2_ne : g2 ≠ 0 := fun h0 => hdp_ne (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right _ _))
  have hg3_ne : g3 ≠ 0 := fun h0 => hdp_ne (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right _ _))
  have hsum_g_deg : g1.natDegree + g2.natDegree + g3.natDegree ≤ d - 1 := by
    have hle := Polynomial.natDegree_le_of_dvd hg123_dvd hdp_ne
    rw [Polynomial.natDegree_mul (mul_ne_zero hg1_ne hg2_ne) hg3_ne,
      Polynomial.natDegree_mul hg1_ne hg2_ne] at hle
    exact le_trans hle (by rw [← hp_deg]; exact Polynomial.natDegree_derivative_le p)
  have hdp3 : derivative p3 = (derivative p).comp p2 * ((derivative p).comp p1 * derivative p) := by
    have h1 : derivative p2 = derivative p1 * (derivative p).comp p1 :=
      Polynomial.derivative_comp p p
    have h2 : derivative p3 = derivative p2 * (derivative p).comp p2 :=
      Polynomial.derivative_comp p p2
    rw [h2, h1]; ring
  set D := EuclideanDomain.gcd p3 (derivative p3)
  have hD_dvd_prod : D ∣ (g1.comp p2) * (g2.comp p1) * g3 := by
    have h1 : D ∣ EuclideanDomain.gcd p3 ((derivative p).comp p2) *
        EuclideanDomain.gcd p3 ((derivative p).comp p1 * derivative p) := by
      unfold D; rw [hdp3]; exact gcd_mul_dvd_poly
    have h2 : EuclideanDomain.gcd p3 ((derivative p).comp p1 * derivative p) ∣
        EuclideanDomain.gcd p3 ((derivative p).comp p1) * g3 := gcd_mul_dvd_poly
    have h3 : EuclideanDomain.gcd p3 ((derivative p).comp p2) ∣ g1.comp p2 := by
      have : p3 = p1.comp p2 := rfl
      rw [this]; exact gcd_comp_dvd_poly
    have h4 : EuclideanDomain.gcd p3 ((derivative p).comp p1) ∣ g2.comp p1 := by
      have : p3 = p2.comp p1 := by simp [p3, p2, p1, Polynomial.comp_assoc]
      rw [this]; exact gcd_comp_dvd_poly
    have h5 := dvd_trans h1 (mul_dvd_mul h3 (dvd_trans h2 (mul_dvd_mul h4 (dvd_refl g3))))
    simpa [mul_assoc] using h5
  have hg1c_ne : g1.comp p2 ≠ 0 := by
    intro h0
    have hne : p2.natDegree ≠ 0 := by rw [hp2_deg]; exact (pow_pos (by omega : 0 < d) 2).ne'
    exact hg1_ne ((Polynomial.comp_eq_zero_iff.mp h0).resolve_right fun h =>
      hne (by rw [h.2, natDegree_C]))
  have hg2c_ne : g2.comp p1 ≠ 0 := by
    intro h0
    have hne : p1.natDegree ≠ 0 := by rw [hp_deg]; omega
    exact hg2_ne ((Polynomial.comp_eq_zero_iff.mp h0).resolve_right fun h =>
      hne (by rw [h.2, natDegree_C]))
  have hD_deg_le : D.natDegree ≤ d ^ 2 * (d - 1) := by
    have hle := Polynomial.natDegree_le_of_dvd hD_dvd_prod
      (mul_ne_zero (mul_ne_zero hg1c_ne hg2c_ne) hg3_ne)
    rw [Polynomial.natDegree_mul (mul_ne_zero hg1c_ne hg2c_ne) hg3_ne,
      Polynomial.natDegree_mul hg1c_ne hg2c_ne] at hle
    have hdeg1 : (g1.comp p2).natDegree = g1.natDegree * d ^ 2 := by
      rw [Polynomial.natDegree_comp, hp2_deg]
    have hdeg2 : (g2.comp p1).natDegree = g2.natDegree * d := by
      rw [Polynomial.natDegree_comp, hp_deg]
    rw [hdeg1, hdeg2] at hle
    have hbound1 : g2.natDegree * d ≤ g2.natDegree * d ^ 2 :=
      Nat.mul_le_mul_left _ (by nlinarith : d ≤ d ^ 2)
    have hbound2 : g3.natDegree ≤ g3.natDegree * d ^ 2 :=
      Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < d) 2)
    have hsum_mul : g1.natDegree * d ^ 2 + g2.natDegree * d ^ 2 + g3.natDegree * d ^ 2 =
        d ^ 2 * (g1.natDegree + g2.natDegree + g3.natDegree) := by ring
    have hle_mul := Nat.mul_le_mul_left (d ^ 2) hsum_g_deg
    omega
  set Q := p3 / D
  have hDP3 : D ∣ p3 := EuclideanDomain.gcd_dvd_left p3 (derivative p3)
  have hp3_QD : p3 = Q * D := (poly_div_mul_cancel hDP3).symm
  have hQ_ne : Q ≠ 0 := fun h0 => hp3_ne (by rw [hp3_QD, h0, zero_mul])
  have hD_ne : D ≠ 0 := fun h0 => hp3_ne (by rw [hp3_QD, h0, mul_zero])
  have hQ_deg_ge : d ^ 2 ≤ Q.natDegree := by
    have hdeg_add : p3.natDegree = Q.natDegree + D.natDegree := by
      rw [hp3_QD, Polynomial.natDegree_mul hQ_ne hD_ne]
    rw [hp3_deg] at hdeg_add
    have hcube : d ^ 3 = d ^ 2 * (d - 1) + d ^ 2 := by
      have : d = (d - 1) + 1 := by omega
      calc d ^ 3 = d ^ 2 * d := by ring
        _ = d ^ 2 * ((d - 1) + 1) := by rw [← this]
        _ = d ^ 2 * (d - 1) + d ^ 2 := by ring
    omega
  obtain ⟨c₁, G₃, hc1, hG₃⟩ := clear_denoms_rat_poly Q
  obtain ⟨c₂, H₃, hc2, hH₃⟩ := clear_denoms_rat_poly D
  refine ⟨c₁ * c₂, G₃, H₃, Nat.mul_pos hc1 hc2, ?_, ?_, ?_, ?_⟩
  · apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul, hG₃, hH₃, ← hp3_eq, hp3_QD]
    simp only [Int.coe_castRingHom, Int.cast_natCast, Nat.cast_mul, map_mul]
    ring
  · rw [hG₃]
    have hQ_sqf : Squarefree Q := squarefree_div_gcd_derivative hp3_ne
    have hc1_ne : (c₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    intro r hr
    apply hQ_sqf r
    rcases hr with ⟨w, hw⟩
    refine ⟨C (c₁ : ℚ)⁻¹ * w, ?_⟩
    have hinv : C (c₁ : ℚ)⁻¹ * C (c₁ : ℚ) = (1 : Polynomial ℚ) := by
      rw [← map_mul, inv_mul_cancel₀ hc1_ne, map_one]
    calc Q = 1 * Q := (one_mul Q).symm
      _ = (C (c₁ : ℚ)⁻¹ * C (c₁ : ℚ)) * Q := by rw [hinv]
      _ = C (c₁ : ℚ)⁻¹ * (C (c₁ : ℚ) * Q) := by ring
      _ = C (c₁ : ℚ)⁻¹ * (r * r * w) := by rw [hw]
      _ = r * r * (C (c₁ : ℚ)⁻¹ * w) := by ring
  · have hdegG : G₃.natDegree = (G₃.map (Int.castRingHom ℚ)).natDegree :=
      (Polynomial.natDegree_map_eq_of_injective Int.cast_injective G₃).symm
    rw [hdegG, hG₃, Polynomial.natDegree_C_mul (Nat.cast_ne_zero.mpr (by omega))]
    exact hQ_deg_ge
  · intro x
    unfold evalQ
    rw [hG₃, Polynomial.eval_mul, Polynomial.eval_C, ← hp3_eq]
    have hc1_ne : (c₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_eq_zero, or_iff_right hc1_ne]
    exact eval_div_gcd_derivative_eq_zero_iff hp3_ne x

/-! ## Step 2: Homogenized Product Identity & Modular Non-Primitive Radical Bound -/

lemma evalHomog_rat_cast (P : Polynomial ℤ) (a : ℤ) {b : ℤ} (hb : b ≠ 0) :
    (evalHomog P a b : ℚ) =
      (P.map (Int.castRingHom ℚ)).eval ((a : ℚ) / (b : ℚ)) * (b : ℚ) ^ P.natDegree := by
  set d := P.natDegree
  have hdecomp : P = ∑ i ∈ Finset.range (d + 1), C (P.coeff i) * X ^ i :=
    P.as_sum_range_C_mul_X_pow
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hlhs : (P.map (Int.castRingHom ℚ)).eval ((a : ℚ) / (b : ℚ)) =
      ∑ i ∈ Finset.range (d + 1), (P.coeff i : ℚ) * ((a : ℚ) / (b : ℚ)) ^ i := by
    conv_lhs => rw [hdecomp]
    simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Int.coe_castRingHom]
  rw [hlhs, Finset.sum_mul]
  unfold evalHomog
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsplit : (b : ℚ) ^ d = (b : ℚ) ^ i * (b : ℚ) ^ (d - i) := by
    rw [← pow_add, Nat.add_sub_of_le hi_le]
  rw [show P.natDegree = d from rfl, hsplit, div_pow]
  field_simp

lemma evalHomog_mul {P Q : Polynomial ℤ} (hP : P ≠ 0) (hQ : Q ≠ 0) (a : ℤ) {b : ℤ} (hb : b ≠ 0) :
    evalHomog (P * Q) a b = evalHomog P a b * evalHomog Q a b := by
  have hdeg : (P * Q).natDegree = P.natDegree + Q.natDegree := Polynomial.natDegree_mul hP hQ
  have hcast : (evalHomog (P * Q) a b : ℚ) = (evalHomog P a b : ℚ) * (evalHomog Q a b : ℚ) := by
    rw [evalHomog_rat_cast (P * Q) a hb, evalHomog_rat_cast P a hb, evalHomog_rat_cast Q a hb,
      Polynomial.map_mul, Polynomial.eval_mul, hdeg, pow_add]
    ring
  exact_mod_cast hcast

lemma evalHomog_C_mul {L : ℤ} (hL : L ≠ 0) (P : Polynomial ℤ) (a b : ℤ) :
    evalHomog (C L * P) a b = L * evalHomog P a b := by
  have hdeg : (C L * P).natDegree = P.natDegree := Polynomial.natDegree_C_mul hL
  unfold evalHomog
  rw [hdeg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_C_mul]
  ring

/-- Non-primitive dichotomy at depth `1 ≤ m ≤ 3`: if a prime `p` divides the numerators of
both `f^[j](a)` and `f^[j + m](a)`, then `p ∣ ((iterPoly f m).eval 0).natAbs`. -/
lemma prime_dvd_iterPoly_zero_of_dvd_two_terms (f : Polynomial ℤ) (a : ℚ) {p j m : ℕ}
    (hp : p.Prime)
    (hj : p ∣ ((evalQ f)^[j] a).num.natAbs)
    (hjm : p ∣ ((evalQ f)^[j + m] a).num.natAbs) :
    p ∣ ((iterPoly f m).eval 0).natAbs := by
  set x := (evalQ f)^[j] a
  set y := (evalQ f)^[j + m] a
  set P := iterPoly f m
  have hy_eq : y = evalQ P x := by
    unfold y P
    rw [evalQ_iterPoly, ← Function.iterate_add_apply, add_comm]
  have hcross := evalQ_natAbs_mul_den_pow_eq P x
  rw [← hy_eq] at hcross
  have hp_rhs : p ∣ (evalHomog P x.num (x.den : ℤ)).natAbs * y.den := by
    rw [← hcross]; exact dvd_mul_of_dvd_left hjm _
  have hp_not_yden : ¬ p ∣ y.den := fun hd =>
    hp.not_dvd_one (y.reduced.gcd_eq_one ▸ Nat.dvd_gcd hjm hd)
  have hp_hom : p ∣ (evalHomog P x.num (x.den : ℤ)).natAbs :=
    (hp.dvd_mul.mp hp_rhs).resolve_right hp_not_yden
  have hp_homZ : (p : ℤ) ∣ evalHomog P x.num (x.den : ℤ) :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hp_hom)
  have hsplit : evalHomog P x.num (x.den : ℤ) =
      P.eval 0 * (x.den : ℤ) ^ P.natDegree +
        ∑ i ∈ Finset.Icc 1 P.natDegree, P.coeff i * x.num ^ i * (x.den : ℤ) ^ (P.natDegree - i) := by
    unfold evalHomog
    have hrange : Finset.range (P.natDegree + 1) = insert 0 (Finset.Icc 1 P.natDegree) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h0not : 0 ∉ Finset.Icc 1 P.natDegree := by simp
    rw [hrange, Finset.sum_insert h0not, pow_zero, mul_one, Nat.sub_zero,
      Polynomial.coeff_zero_eq_eval_zero]
  have hp_xnumZ : (p : ℤ) ∣ x.num := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hj)
  have hp_tailZ : (p : ℤ) ∣
      ∑ i ∈ Finset.Icc 1 P.natDegree, P.coeff i * x.num ^ i * (x.den : ℤ) ^ (P.natDegree - i) := by
    refine Finset.dvd_sum fun i hi => ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hpow_dvd : x.num ∣ x.num ^ i := dvd_pow_self x.num (by omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans hp_xnumZ hpow_dvd) _) _
  rw [hsplit] at hp_homZ
  have hp_constZ : (p : ℤ) ∣ P.eval 0 * (x.den : ℤ) ^ P.natDegree := by
    have h := dvd_sub hp_homZ hp_tailZ
    simpa using h
  have hp_const : p ∣ (P.eval 0).natAbs * x.den ^ P.natDegree := by
    have h := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hp_constZ)
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h
  have hp_not_xden : ¬ p ∣ x.den := fun hd =>
    hp.not_dvd_one (x.reduced.gcd_eq_one ▸ Nat.dvd_gcd hj hd)
  have hp_not_xden_pow : ¬ p ∣ x.den ^ P.natDegree := fun hd =>
    hp_not_xden (hp.dvd_of_dvd_pow hd)
  exact (hp.dvd_mul.mp hp_const).resolve_right hp_not_xden_pow

/-- Geometric sum bound: `∑ j ∈ Icc 1 k, d^j ≤ d^(k+1) / (d - 1)` for `d ≥ 2`. -/
lemma sum_Icc_pow_le {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, (d : ℝ) ^ j ≤ (d : ℝ) ^ (k + 1) / ((d : ℝ) - 1) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  rw [le_div_iff₀ hd1_pos]
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hsplit, Finset.sum_insert hnot, add_mul]
    have hpow : (d : ℝ) ^ (k + 1) * ((d : ℝ) - 1) + (d : ℝ) ^ (k + 1) = (d : ℝ) ^ (k + 2) := by
      rw [pow_succ]; ring
    linarith

/-- Modular helper: exponential vs. linear contradiction `d^(n - 3 - M) ≤ A_tot * n`. -/
lemma exp_linear_contradiction {d M n : ℕ} {A_tot : ℝ} (hd : 2 ≤ d)
    (_hA_pos : 0 < A_tot)
    (hn : M + 3 + (2 * ⌈A_tot⌉₊ + 2 * (M + 5) + 4) < n)
    (hdk_le : (d : ℝ) ^ (n - 3 - M) ≤ A_tot * (n : ℝ)) : False := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  set k := n - 3 - M
  set m := k / 2
  have hm_big : ⌈A_tot⌉₊ + (M + 5) ≤ m := by omega
  have hm_lt_dm : (m : ℝ) < (d : ℝ) ^ m := by exact_mod_cast nat_lt_pow_of_ge_two hd m
  have hA_lt_dm : A_tot < (d : ℝ) ^ m := by
    have h1 : A_tot ≤ (⌈A_tot⌉₊ : ℝ) := Nat.le_ceil A_tot
    have h2 : (⌈A_tot⌉₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show ⌈A_tot⌉₊ ≤ m by omega)
    linarith
  have hn_le_dm2 : (n : ℝ) ≤ (d : ℝ) ^ (k - m) := by
    have h3t_le_pow : ∀ t : ℕ, 4 ≤ t → 3 * t ≤ d ^ t := by
      intro t ht
      induction t with
      | zero => omega
      | succ t iht =>
        by_cases ht4 : 4 ≤ t
        · have hprev := iht ht4
          calc 3 * (t + 1) ≤ 2 * (3 * t) := by omega
            _ ≤ 2 * d ^ t := Nat.mul_le_mul_left 2 hprev
            _ ≤ d * d ^ t := Nat.mul_le_mul_right _ hd
            _ = d ^ (t + 1) := by rw [pow_succ, mul_comm]
        · have hteq : t = 3 := by omega
          subst hteq
          have : 12 ≤ d ^ 4 := le_trans (by norm_num : 12 ≤ 2 ^ 4) (Nat.pow_le_pow_left hd 4)
          omega
    have hm4 : 4 ≤ m := by omega
    have hn_le_3m : n ≤ 3 * m := by omega
    have hdm_le : d ^ m ≤ d ^ (k - m) := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast le_trans hn_le_3m (le_trans (h3t_le_pow m hm4) hdm_le)
  have hprod_lt : A_tot * (n : ℝ) < (d : ℝ) ^ k := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsplit : (d : ℝ) ^ k = (d : ℝ) ^ m * (d : ℝ) ^ (k - m) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega : m ≤ k)]
    rw [hsplit]
    calc A_tot * (n : ℝ) < (d : ℝ) ^ m * (n : ℝ) := mul_lt_mul_of_pos_right hA_lt_dm hn_pos
      _ ≤ (d : ℝ) ^ m * (d : ℝ) ^ (k - m) :=
          mul_le_mul_of_nonneg_left hn_le_dm2 (pow_nonneg hd_pos.le m)
  linarith

/-- Modular helper: if `f^[n](a) ≠ 0` has no primitive prime divisor, then
`log(radical(u.den * |evalHomog G₃ u.num u.den|))` is bounded by the geometric sum of
earlier canonical heights up to `n - 4`. -/
lemma nonprim_radical_log_bound {f G₃ H₃ : Polynomial ℤ} {L n : ℕ} {C₁ : ℝ}
    (hd : 2 ≤ f.natDegree) (hLpos : 1 ≤ L)
    (hG₃_ne : G₃ ≠ 0) (hH₃_ne : H₃ ≠ 0)
    (hfactor : C (L : ℤ) * iterPoly f 3 = G₃ * H₃)
    (h0_1 : f.eval 0 ≠ 0) (h0_2 : (f.comp f).eval 0 ≠ 0) (h0_3 : (f.comp (f.comp f)).eval 0 ≠ 0)
    (hC₁ : 0 ≤ C₁) (hdiff : ∀ x : ℚ, |ratHeight x - canonicalHeight f x| ≤ C₁)
    (hnonneg : ∀ x : ℚ, 0 ≤ canonicalHeight f x)
    (hiter_hhat : ∀ (a : ℚ) (k : ℕ), canonicalHeight f ((evalQ f)^[k] a) =
      (f.natDegree : ℝ) ^ k * canonicalHeight f a)
    {a : ℚ} (hn5 : 5 ≤ n) (hfn_ne : (evalQ f)^[n] a ≠ 0)
    (hno_prim : ¬ HasPrimitivePrimeDivisor f a n) :
    let u : ℚ := (evalQ f)^[n - 3] a
    let S_prod : ℕ := (f.eval 0).natAbs * ((f.comp f).eval 0).natAbs *
      ((f.comp (f.comp f)).eval 0).natAbs
    Real.log (radical (u.den * (evalHomog G₃ u.num (u.den : ℤ)).natAbs) : ℝ) ≤
      Real.log (L : ℝ) + Real.log (S_prod : ℝ) + canonicalHeight f a +
      ((f.natDegree : ℝ) ^ (n - 3) / ((f.natDegree : ℝ) - 1)) * canonicalHeight f a +
      C₁ * ((n : ℝ) + 1) := by
  classical
  intro u S_prod
  set d := f.natDegree
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  set y : ℚ := (evalQ f)^[n] a
  have hy_eq : y = evalQ (iterPoly f 3) u := by
    unfold y u
    rw [evalQ_iterPoly, ← Function.iterate_add_apply, show 3 + (n - 3) = n by omega]
  have hSprod_pos : 1 ≤ S_prod := by
    exact Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.mpr h0_1) (Int.natAbs_pos.mpr h0_2))
      (Int.natAbs_pos.mpr h0_3)
  have hy_num_pos : 0 < y.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hfn_ne)
  have hhom_dvd : (evalHomog G₃ u.num (u.den : ℤ)).natAbs ∣
      L * y.num.natAbs * u.den ^ (d ^ 3) := by
    have hu_den_neZ : (u.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr u.den_pos.ne'
    have hL_neZ : (L : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
    have hhom_fac : (L : ℤ) * evalHomog (iterPoly f 3) u.num (u.den : ℤ) =
        evalHomog G₃ u.num (u.den : ℤ) * evalHomog H₃ u.num (u.den : ℤ) := by
      rw [← evalHomog_C_mul hL_neZ (iterPoly f 3) u.num (u.den : ℤ), hfactor,
        evalHomog_mul hG₃_ne hH₃_ne u.num hu_den_neZ]
    have hhom_fac_nat : L * (evalHomog (iterPoly f 3) u.num (u.den : ℤ)).natAbs =
        (evalHomog G₃ u.num (u.den : ℤ)).natAbs * (evalHomog H₃ u.num (u.den : ℤ)).natAbs := by
      have h := congrArg Int.natAbs hhom_fac
      simpa [Int.natAbs_mul] using h
    have hcross := evalQ_natAbs_mul_den_pow_eq (iterPoly f 3) u
    rw [← hy_eq, natDegree_iterPoly] at hcross
    have hdvd1 : (evalHomog G₃ u.num (u.den : ℤ)).natAbs ∣
        L * (evalHomog (iterPoly f 3) u.num (u.den : ℤ)).natAbs :=
      ⟨(evalHomog H₃ u.num (u.den : ℤ)).natAbs, hhom_fac_nat⟩
    have hdvd2 : (evalHomog (iterPoly f 3) u.num (u.den : ℤ)).natAbs ∣
        y.num.natAbs * u.den ^ (d ^ 3) :=
      ⟨y.den, hcross⟩
    exact dvd_trans hdvd1 (by simpa [mul_assoc] using mul_dvd_mul_left L hdvd2)
  set J_nz : Finset ℕ := (Finset.Icc 1 (n - 4)).filter fun j => (evalQ f)^[j] a ≠ 0
  set P_early : ℕ := ∏ j ∈ J_nz, ((evalQ f)^[j] a).num.natAbs
  have hPearly_pos : 0 < P_early :=
    Finset.prod_pos fun j hj => Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr (Finset.mem_filter.mp hj).2)
  have hrad_y_le : radical y.num.natAbs ≤ S_prod * P_early := by
    have hsub_pf : y.num.natAbs.primeFactors ⊆ (S_prod * P_early).primeFactors := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp ⊢
      refine ⟨hp.1, ?_, (Nat.mul_pos hSprod_pos hPearly_pos).ne'⟩
      have hex_early : ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ (evalQ f)^[j] a ≠ 0 ∧
          p ∣ ((evalQ f)^[j] a).num.natAbs := by
        by_contra hnone
        push Not at hnone
        exact hno_prim ⟨p, hp.1, hp.2.1, fun j hj1 hjn hne => hnone j hj1 hjn hne⟩
      obtain ⟨j, hj1, hjn, hj_ne, hp_j⟩ := hex_early
      by_cases hclose : n - 3 ≤ j
      · have hm_eq : j + (n - j) = n := Nat.add_sub_of_le hjn.le
        have hyn : p ∣ ((evalQ f)^[j + (n - j)] a).num.natAbs := by rw [hm_eq]; exact hp.2.1
        have hpm := prime_dvd_iterPoly_zero_of_dvd_two_terms f a hp.1 hp_j hyn
        have hcases : n - j = 1 ∨ n - j = 2 ∨ n - j = 3 := by omega
        have hp_S : p ∣ S_prod := by
          rcases hcases with h1 | h2 | h3
          · rw [h1] at hpm
            have hev : (iterPoly f 1).eval 0 = f.eval 0 := by simp [iterPoly]
            rw [hev] at hpm
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpm _) _
          · rw [h2] at hpm
            have hev : (iterPoly f 2).eval 0 = (f.comp f).eval 0 := by simp [iterPoly]
            rw [hev] at hpm
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpm _) _
          · rw [h3] at hpm
            have hev : (iterPoly f 3).eval 0 = (f.comp (f.comp f)).eval 0 := by simp [iterPoly]
            rw [hev] at hpm
            exact dvd_mul_of_dvd_right hpm _
        exact dvd_mul_of_dvd_left hp_S P_early
      · have hj_mem : j ∈ J_nz := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, by omega⟩, hj_ne⟩
        have hmem_dvd : ((evalQ f)^[j] a).num.natAbs ∣ P_early :=
          Finset.dvd_prod_of_mem (fun k => ((evalQ f)^[k] a).num.natAbs) hj_mem
        exact dvd_mul_of_dvd_right (dvd_trans hp_j hmem_dvd) S_prod
    have hrad_dvd : radical y.num.natAbs ∣ radical (S_prod * P_early) :=
      Finset.prod_dvd_prod_of_subset _ _ id hsub_pf
    exact le_trans (Nat.le_of_dvd (radical_pos _) hrad_dvd)
      (radical_le_self (Nat.mul_pos hSprod_pos hPearly_pos))
  have hrad_total : radical (u.den * (evalHomog G₃ u.num (u.den : ℤ)).natAbs) ≤
      L * a.den * S_prod * P_early := by
    have hsub : (u.den * (evalHomog G₃ u.num (u.den : ℤ)).natAbs).primeFactors ⊆
        (L * u.den * y.num.natAbs).primeFactors := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp ⊢
      refine ⟨hp.1, ?_, (Nat.mul_pos (Nat.mul_pos hLpos u.den_pos) hy_num_pos).ne'⟩
      rcases hp.1.dvd_mul.mp hp.2.1 with hpu | hphom
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpu L) _
      · have h1 := dvd_trans hphom hhom_dvd
        rcases hp.1.dvd_mul.mp h1 with hLy | hupow
        · rcases hp.1.dvd_mul.mp hLy with hpL | hpy
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpL _) _
          · exact dvd_mul_of_dvd_right hpy _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.1.dvd_of_dvd_pow hupow) L) _
    have hrad_dvd : radical (u.den * (evalHomog G₃ u.num (u.den : ℤ)).natAbs) ∣
        radical (L * u.den * y.num.natAbs) :=
      Finset.prod_dvd_prod_of_subset _ _ id hsub
    have h1 := Nat.le_of_dvd (radical_pos _) hrad_dvd
    have h2 : radical (L * u.den * y.num.natAbs) ≤ radical L * radical u.den * radical y.num.natAbs :=
      le_trans (radical_mul_le (L * u.den) y.num.natAbs)
        (Nat.mul_le_mul_right _ (radical_mul_le L u.den))
    have h3 : radical L ≤ L := radical_le_self hLpos
    have h4 : radical u.den ≤ a.den := radical_den_evalQ_iter_le f a (n - 3)
    calc
      radical (u.den * (evalHomog G₃ u.num (u.den : ℤ)).natAbs)
          ≤ radical L * radical u.den * radical y.num.natAbs := le_trans h1 h2
      _ ≤ L * a.den * (S_prod * P_early) :=
            Nat.mul_le_mul (Nat.mul_le_mul h3 h4) hrad_y_le
      _ = L * a.den * S_prod * P_early := by ring
  have hlog_Pearly : Real.log (P_early : ℝ) ≤
      (d : ℝ) ^ (n - 3) / ((d : ℝ) - 1) * canonicalHeight f a + C₁ * (n : ℝ) := by
    have hprod_cast : (P_early : ℝ) = ∏ j ∈ J_nz, (((evalQ f)^[j] a).num.natAbs : ℝ) := by
      unfold P_early; push_cast; rfl
    rw [hprod_cast, Real.log_prod (fun j hj => Nat.cast_ne_zero.mpr
      (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr (Finset.mem_filter.mp hj).2)))]
    have hterm_le : ∀ j ∈ J_nz,
        Real.log (((evalQ f)^[j] a).num.natAbs : ℝ) ≤ (d : ℝ) ^ j * canonicalHeight f a + C₁ := by
      intro j hj
      have hj_pos : (0 : ℝ) < (((evalQ f)^[j] a).num.natAbs : ℝ) :=
        Nat.cast_pos.mpr (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr (Finset.mem_filter.mp hj).2))
      have h1 : Real.log (((evalQ f)^[j] a).num.natAbs : ℝ) ≤ ratHeight ((evalQ f)^[j] a) :=
        Real.log_le_log hj_pos (le_max_left _ _)
      have h2 := (abs_le.mp (hdiff ((evalQ f)^[j] a))).2
      rw [hiter_hhat a j] at h2
      linarith
    calc
      ∑ j ∈ J_nz, Real.log (((evalQ f)^[j] a).num.natAbs : ℝ)
          ≤ ∑ j ∈ J_nz, ((d : ℝ) ^ j * canonicalHeight f a + C₁) := Finset.sum_le_sum hterm_le
      _ ≤ ∑ j ∈ Finset.Icc 1 (n - 4), ((d : ℝ) ^ j * canonicalHeight f a + C₁) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun j _ _ => add_nonneg (mul_nonneg (pow_nonneg hd_pos.le _) (hnonneg a)) hC₁)
      _ = (∑ j ∈ Finset.Icc 1 (n - 4), (d : ℝ) ^ j) * canonicalHeight f a +
            ∑ _j ∈ Finset.Icc 1 (n - 4), C₁ := by
            rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ ((d : ℝ) ^ (n - 3) / ((d : ℝ) - 1)) * canonicalHeight f a + C₁ * (n : ℝ) := by
            have hgeom := sum_Icc_pow_le hd (n - 4)
            rw [show n - 4 + 1 = n - 3 by omega] at hgeom
            have hmul := mul_le_mul_of_nonneg_right hgeom (hnonneg a)
            have hcard : ∑ _j ∈ Finset.Icc 1 (n - 4), C₁ ≤ C₁ * (n : ℝ) := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
              have hle_n : ((n - 4 + 1 - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
                exact_mod_cast (by omega : n - 4 + 1 - 1 ≤ n)
              nlinarith
            linarith
  have hlog_aden : Real.log (a.den : ℝ) ≤ canonicalHeight f a + C₁ := by
    have h1 : Real.log (a.den : ℝ) ≤ ratHeight a :=
      Real.log_le_log (Nat.cast_pos.mpr a.den_pos) (le_max_right _ _)
    have h2 := (abs_le.mp (hdiff a)).2
    linarith
  have hrad_posR : (0 : ℝ) < (radical (u.den * (evalHomog G₃ u.num (u.den : ℤ)).natAbs) : ℝ) :=
    Nat.cast_pos.mpr (radical_pos _)
  have hleR : (radical (u.den * (evalHomog G₃ u.num (u.den : ℤ)).natAbs) : ℝ) ≤
      (L : ℝ) * (a.den : ℝ) * (S_prod : ℝ) * (P_early : ℝ) := by exact_mod_cast hrad_total
  have h1 := Real.log_le_log hrad_posR hleR
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha_ne : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_pos.ne'
  have hS_ne : (S_prod : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hP_ne : (P_early : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hPearly_pos.ne'
  rw [Real.log_mul (mul_ne_zero (mul_ne_zero hL_ne ha_ne) hS_ne) hP_ne,
    Real.log_mul (mul_ne_zero hL_ne ha_ne) hS_ne,
    Real.log_mul hL_ne ha_ne] at h1
  linarith

/-! ## Step 3: Headline Zero-Caveat Uniform Dynamical Zsigmondy Theorem over `ℚ` -/

/-- **Headline Theorem 4.9 (Zero-Caveat Starting-Point-Uniform Dynamical Zsigmondy over `ℚ`)**:
Conditional **ONLY** on `ATGTheoremB_Proj`, for **every** integer polynomial `f ∈ ℤ[X]` of
degree `d ≥ 2` with `f(0) ≠ 0`, `(f.comp f)(0) ≠ 0`, and `(f.comp (f.comp f))(0) ≠ 0`, there
exists an explicit `N_eff : ℕ` (independent of `a`) such that for **every** wandering rational
point `a ∈ ℚ` and every `n > N_eff`:
1. `f^[n](a) ≠ 0`, and
2. `HasPrimitivePrimeDivisor f a n` (there exists a prime `p ∣ |(f^[n](a)).num|` that divides
   no earlier nonzero iterate numerator `|(f^[j](a)).num|` for `1 ≤ j < n`). -/
theorem dynamical_zsigmondy_poly_uniform (hB : ATGTheoremB_Proj)
    {f : Polynomial ℤ} (hd : 2 ≤ f.natDegree)
    (h0_1 : f.eval 0 ≠ 0)
    (h0_2 : (f.comp f).eval 0 ≠ 0)
    (h0_3 : (f.comp (f.comp f)).eval 0 ≠ 0) :
    ∃ N_eff : ℕ, ∀ (a : ℚ),
      (∀ i j : ℕ, i < j → (evalQ f)^[i] a ≠ (evalQ f)^[j] a) →
      ∀ n : ℕ, N_eff < n →
        (evalQ f)^[n] a ≠ 0 ∧ HasPrimitivePrimeDivisor f a n := by
  classical
  have hd_pos : (0 : ℝ) < (f.natDegree : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ge2 : (2 : ℝ) ≤ (f.natDegree : ℝ) := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (f.natDegree : ℝ) - 1 := by linarith
  have hprops := canonicalHeight_properties hd
  have hnonneg : ∀ x : ℚ, 0 ≤ canonicalHeight f x := hprops.1
  have hscale : ∀ x : ℚ, canonicalHeight f (evalQ f x) = (f.natDegree : ℝ) * canonicalHeight f x :=
    hprops.2.1
  obtain ⟨C₁, M, hC₁, hdiff, hfloor⟩ := canonicalHeight_uniform_floor hd
  have hiter_hhat : ∀ (a : ℚ) (k : ℕ), canonicalHeight f ((evalQ f)^[k] a) =
      (f.natDegree : ℝ) ^ k * canonicalHeight f a := by
    intro a k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', hscale, ih, pow_succ]; ring
  obtain ⟨L, G₃, H₃, hLpos, hfactor, hG₃_sqf, hG₃_deg, hG₃_roots⟩ :=
    exists_sqfree_kernel_iter3 hd h0_1 h0_2
  have hr_ge4 : 4 ≤ G₃.natDegree := le_trans (by nlinarith : 4 ≤ f.natDegree ^ 2) hG₃_deg
  have hr_ge2 : 2 ≤ G₃.natDegree := by omega
  have hG₃_ne : G₃ ≠ 0 := by intro h0; subst h0; simp at hr_ge2
  have hf3_ne : iterPoly f 3 ≠ 0 := by
    intro h0
    have hdeg := natDegree_iterPoly f 3
    rw [h0, natDegree_zero] at hdeg
    have : 1 ≤ f.natDegree ^ 3 := pow_pos (by omega : 0 < f.natDegree) 3
    omega
  have hH₃_ne : H₃ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hfactor
    have hL_ne : C (L : ℤ) ≠ 0 := by rw [ne_eq, Polynomial.C_eq_zero]; omega
    exact mul_ne_zero hL_ne hf3_ne hfactor
  set S_prod : ℕ := (f.eval 0).natAbs * ((f.comp f).eval 0).natAbs *
    ((f.comp (f.comp f)).eval 0).natAbs
  have hSprod_pos : 1 ≤ S_prod :=
    Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.mpr h0_1) (Int.natAbs_pos.mpr h0_2))
      (Int.natAbs_pos.mpr h0_3)
  set C_B : ℝ := hB.C G₃.natDegree (1 / 2) * (1 + polyCoeffHeight G₃)
  have hCB_nonneg : 0 ≤ C_B := by
    have h1 : 0 < hB.C G₃.natDegree (1 / 2) := hB.C_pos G₃.natDegree (1 / 2) (by norm_num)
    have h2 : 0 ≤ polyCoeffHeight G₃ := by
      unfold polyCoeffHeight
      exact Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (polyMaxCoeff G₃)])
    positivity
  set K_tot : ℝ := Real.log (L : ℝ) + Real.log (S_prod : ℝ) + C_B + ((G₃.natDegree : ℝ) + 1) * C₁
  have hKtot_nonneg : 0 ≤ K_tot := by
    have h1 : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast hLpos)
    have h2 : 0 ≤ Real.log (S_prod : ℝ) := Real.log_nonneg (by exact_mod_cast hSprod_pos)
    positivity
  set A_tot : ℝ := C₁ + K_tot + 1
  have hAtot_pos : 0 < A_tot := by linarith
  set N_zero : ℕ := M + ⌈canonicalHeight f 0⌉₊ + 1
  set N_zsig : ℕ := M + 3 + (2 * ⌈A_tot⌉₊ + 2 * (M + 5) + 4)
  refine ⟨max N_zero N_zsig, fun a hwand n hn => ?_⟩
  have hn_zero : N_zero < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hn_zsig : N_zsig < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hfl : ((f.natDegree : ℝ) ^ M)⁻¹ ≤ canonicalHeight f a := hfloor a hwand
  -- Part 1: Automatic non-vanishing (evalQ f)^[n] a ≠ 0 for all n > N_zero
  have hfn_ne : (evalQ f)^[n] a ≠ 0 := by
    intro h0
    have hhat_eq : (f.natDegree : ℝ) ^ n * canonicalHeight f a = canonicalHeight f 0 := by
      rw [← hiter_hhat a n, h0]
    set k0 := n - M
    have hsplit : n = k0 + M := by omega
    have hdk0_le : (f.natDegree : ℝ) ^ k0 ≤ canonicalHeight f 0 := by
      rw [← hhat_eq, hsplit, pow_add, mul_assoc]
      have h1 : 1 ≤ (f.natDegree : ℝ) ^ M * canonicalHeight f a := by
        have := mul_le_mul_of_nonneg_left hfl (pow_nonneg hd_pos.le M)
        rwa [mul_inv_cancel₀ (pow_pos hd_pos M).ne'] at this
      calc (f.natDegree : ℝ) ^ k0 = (f.natDegree : ℝ) ^ k0 * 1 := (mul_one _).symm
        _ ≤ (f.natDegree : ℝ) ^ k0 * ((f.natDegree : ℝ) ^ M * canonicalHeight f a) :=
            mul_le_mul_of_nonneg_left h1 (pow_nonneg hd_pos.le k0)
    have hk0_lt_pow : (k0 : ℝ) < (f.natDegree : ℝ) ^ k0 := by
      exact_mod_cast nat_lt_pow_of_ge_two hd k0
    have hceil : canonicalHeight f 0 ≤ (⌈canonicalHeight f 0⌉₊ : ℝ) := Nat.le_ceil _
    have hk0_gt : (⌈canonicalHeight f 0⌉₊ : ℝ) < (k0 : ℝ) := by
      exact_mod_cast (show ⌈canonicalHeight f 0⌉₊ < k0 by omega)
    linarith only [hdk0_le, hk0_lt_pow, hceil, hk0_gt]
  refine ⟨hfn_ne, ?_⟩
  -- Part 2: Primitive prime divisor via ATGTheoremB_Proj at u = f^[n - 3](a)
  by_contra hno_prim
  have hn5 : 5 ≤ n := by omega
  set u : ℚ := (evalQ f)^[n - 3] a
  have hy_eq : (evalQ f)^[n] a = evalQ (iterPoly f 3) u := by
    unfold u
    rw [evalQ_iterPoly, ← Function.iterate_add_apply, show 3 + (n - 3) = n by omega]
  have hG₃_u_ne : evalQ G₃ u ≠ 0 := by
    rw [ne_eq, hG₃_roots u, ← hy_eq]; exact hfn_ne
  have hhomG₃_ne : evalHomog G₃ u.num (u.den : ℤ) ≠ 0 := by
    intro h0
    have h1 := evalQ_mul_den_pow G₃ u
    rw [h0, Int.cast_zero] at h1
    have hden_ne : (u.den : ℚ) ^ G₃.natDegree ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr u.den_pos.ne')
    exact hG₃_u_ne ((mul_eq_zero.mp h1).resolve_right hden_ne)
  have hthmB := hB.bound G₃.natDegree hr_ge2 (1 / 2) (by norm_num) G₃ rfl hG₃_sqf
    u.num u.den u.den_pos u.reduced hhomG₃_ne
  have hlog_rad := nonprim_radical_log_bound hd hLpos hG₃_ne hH₃_ne hfactor h0_1 h0_2 h0_3
    hC₁ hdiff hnonneg hiter_hhat hn5 hfn_ne hno_prim
  have hhu_lower : (f.natDegree : ℝ) ^ (n - 3) * canonicalHeight f a - C₁ ≤ ratHeight u := by
    have h1 := (abs_le.mp (hdiff u)).1
    have h2 : canonicalHeight f u = (f.natDegree : ℝ) ^ (n - 3) * canonicalHeight f a :=
      hiter_hhat a (n - 3)
    linarith only [h1, h2]
  have hr4R : (4 : ℝ) ≤ (G₃.natDegree : ℝ) := by exact_mod_cast hr_ge4
  have hLHS : ((G₃.natDegree : ℝ) - 3 / 2) * ((f.natDegree : ℝ) ^ (n - 3) * canonicalHeight f a - C₁) ≤
      Real.log (radical (u.den * (evalHomog G₃ u.num (u.den : ℤ)).natAbs) : ℝ) + C_B := by
    have h1 := mul_le_mul_of_nonneg_left hhu_lower (by linarith only [hr4R] : (0 : ℝ) ≤ (G₃.natDegree : ℝ) - 3 / 2)
    have hB' : ((G₃.natDegree : ℝ) - 3 / 2) * ratHeight u ≤
        Real.log (radical (u.den * (evalHomog G₃ u.num (u.den : ℤ)).natAbs) : ℝ) + C_B := by
      unfold ratHeight C_B; linarith only [hthmB]
    exact le_trans h1 hB'
  have hsurplus : (f.natDegree : ℝ) ^ (n - 3) * canonicalHeight f a ≤ C₁ * (n : ℝ) + K_tot := by
    have hdn3_ge4 : (4 : ℝ) ≤ (f.natDegree : ℝ) ^ (n - 3) := by
      have hnat : 4 ≤ f.natDegree ^ (n - 3) := le_trans (by nlinarith : 4 ≤ f.natDegree ^ 2)
        (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ n - 3))
      exact_mod_cast hnat
    have ha_le_quarter : canonicalHeight f a ≤
        (1 / 4 : ℝ) * ((f.natDegree : ℝ) ^ (n - 3) * canonicalHeight f a) := by
      have h1 := mul_le_mul_of_nonneg_right hdn3_ge4 (hnonneg a)
      linarith only [h1]
    have hterm_d : ((f.natDegree : ℝ) ^ (n - 3) / ((f.natDegree : ℝ) - 1)) * canonicalHeight f a ≤
        (f.natDegree : ℝ) ^ (n - 3) * canonicalHeight f a := by
      have h1 : (f.natDegree : ℝ) ^ (n - 3) / ((f.natDegree : ℝ) - 1) ≤ (f.natDegree : ℝ) ^ (n - 3) := by
        rw [div_le_iff₀ hd1_pos]
        have hp : 0 ≤ (f.natDegree : ℝ) ^ (n - 3) := pow_nonneg hd_pos.le _
        have h2 := mul_le_mul_of_nonneg_left (by linarith only [hd_ge2] : (1 : ℝ) ≤ (f.natDegree : ℝ) - 1) hp
        linarith only [h2]
      exact mul_le_mul_of_nonneg_right h1 (hnonneg a)
    have hcoeff_ge : (5 / 2 : ℝ) * ((f.natDegree : ℝ) ^ (n - 3) * canonicalHeight f a) ≤
        ((G₃.natDegree : ℝ) - 3 / 2) * ((f.natDegree : ℝ) ^ (n - 3) * canonicalHeight f a) :=
      mul_le_mul_of_nonneg_right (by linarith only [hr4R])
        (mul_nonneg (pow_nonneg hd_pos.le _) (hnonneg a))
    have hC1_term : ((G₃.natDegree : ℝ) - 3 / 2) * C₁ ≤ (G₃.natDegree : ℝ) * C₁ := by
      linarith only [hC₁]
    have hK_def : K_tot = Real.log (L : ℝ) + Real.log (S_prod : ℝ) + C_B +
        ((G₃.natDegree : ℝ) + 1) * C₁ := rfl
    have hprod_nonneg : 0 ≤ (f.natDegree : ℝ) ^ (n - 3) * canonicalHeight f a :=
      mul_nonneg (pow_nonneg hd_pos.le _) (hnonneg a)
    dsimp only at hlog_rad
    rw [mul_sub] at hLHS
    linarith only [hLHS, hlog_rad, ha_le_quarter, hterm_d, hcoeff_ge, hC1_term, hK_def, hprod_nonneg]
  have hdk_le : (f.natDegree : ℝ) ^ (n - 3 - M) ≤ A_tot * (n : ℝ) := by
    have hpow_floor : (f.natDegree : ℝ) ^ (n - 3 - M) ≤
        (f.natDegree : ℝ) ^ (n - 3) * canonicalHeight f a := by
      have hn_split : n - 3 = (n - 3 - M) + M := by omega
      conv_rhs => rw [hn_split, pow_add, mul_assoc]
      have h1 : 1 ≤ (f.natDegree : ℝ) ^ M * canonicalHeight f a := by
        have := mul_le_mul_of_nonneg_left hfl (pow_nonneg hd_pos.le M)
        rwa [mul_inv_cancel₀ (pow_pos hd_pos M).ne'] at this
      calc (f.natDegree : ℝ) ^ (n - 3 - M) = (f.natDegree : ℝ) ^ (n - 3 - M) * 1 := (mul_one _).symm
        _ ≤ (f.natDegree : ℝ) ^ (n - 3 - M) * ((f.natDegree : ℝ) ^ M * canonicalHeight f a) :=
            mul_le_mul_of_nonneg_left h1 (pow_nonneg hd_pos.le _)
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hRHS : C₁ * (n : ℝ) + K_tot ≤ A_tot * (n : ℝ) := by
      have hA_def : A_tot = C₁ + K_tot + 1 := rfl
      have hK_mul : K_tot ≤ K_tot * (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left hn1R hKtot_nonneg
        linarith only [this]
      linarith only [hA_def, hK_mul, hn1R]
    linarith only [hpow_floor, hsurplus, hRHS]
  exact exp_linear_contradiction hd hAtot_pos hn_zsig hdk_le

/-! ## Step 4: Concrete Unicritical Family Corollary (`f(x) = x^d + c`) -/

/-- **Corollary 4.10 (Uniform Dynamical Zsigmondy for Unicritical Polynomials `x^d + c`)**:
Conditional ONLY on `ATGTheoremB_Proj`, for every `d ≥ 2` and every `c ∈ ℤ` with `c ≠ 0` and
`c ≠ -1`, there exists an explicit `N_eff : ℕ` (independent of `a`) such that for every
wandering `a ∈ ℚ` and every `n > N_eff`, the `n`-th iterate of `x ↦ x^d + c` starting at `a`
is nonzero and possesses a primitive prime divisor. -/
theorem dynamical_zsigmondy_unicritical_uniform (hB : ATGTheoremB_Proj)
    {d : ℕ} (hd : 2 ≤ d) {c : ℤ} (hc0 : c ≠ 0) (hcm1 : c ≠ -1) :
    let f : Polynomial ℤ := X ^ d + C c
    ∃ N_eff : ℕ, ∀ (a : ℚ),
      (∀ i j : ℕ, i < j → (evalQ f)^[i] a ≠ (evalQ f)^[j] a) →
      ∀ n : ℕ, N_eff < n →
        (evalQ f)^[n] a ≠ 0 ∧ HasPrimitivePrimeDivisor f a n := by
  intro f
  have hdeg : f.natDegree = d := by
    unfold f
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow d
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega
  have h0_1 : f.eval 0 ≠ 0 := by
    simp [f, zero_pow (by omega : d ≠ 0), hc0]
  have h0_2 : (f.comp f).eval 0 ≠ 0 := by
    rw [Polynomial.eval_comp]
    have h1 : f.eval 0 = c := by simp [f, zero_pow (by omega : d ≠ 0)]
    rw [h1]
    simp only [f, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    intro heq
    have hpow : c ^ d = -c := by linarith
    have habs : c.natAbs ^ d = c.natAbs := by
      have h := congrArg Int.natAbs hpow
      simpa [Int.natAbs_pow, Int.natAbs_neg] using h
    have hc_pos : 1 ≤ c.natAbs := Int.natAbs_pos.mpr hc0
    by_cases hc1 : c.natAbs = 1
    · have hcases : c = 1 ∨ c = -1 := by omega
      rcases hcases with rfl | rfl
      · norm_num at heq
      · exact hcm1 rfl
    · have hc2 : 2 ≤ c.natAbs := by omega
      have hgt : c.natAbs < c.natAbs ^ d := by
        calc c.natAbs < c.natAbs * c.natAbs := by nlinarith
          _ = c.natAbs ^ 2 := (sq _).symm
          _ ≤ c.natAbs ^ d := Nat.pow_le_pow_right (by omega) hd
      omega
  have h0_3 : (f.comp (f.comp f)).eval 0 ≠ 0 := by
    rw [Polynomial.eval_comp, Polynomial.eval_comp]
    have h1 : f.eval 0 = c := by simp [f, zero_pow (by omega : d ≠ 0)]
    rw [h1]
    simp only [f, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    intro heq
    set w : ℤ := c ^ d + c
    have hw_ne : w ≠ 0 := by
      simpa [f, Polynomial.eval_comp, zero_pow (by omega : d ≠ 0)] using h0_2
    have hpow : w ^ d = -c := by linarith
    have habs : w.natAbs ^ d = c.natAbs := by
      have h := congrArg Int.natAbs hpow
      simpa [Int.natAbs_pow, Int.natAbs_neg] using h
    have hw_pos : 1 ≤ w.natAbs := Int.natAbs_pos.mpr hw_ne
    by_cases hc1 : c.natAbs = 1
    · have hcases : c = 1 ∨ c = -1 := by omega
      rcases hcases with rfl | rfl
      · have hw2 : w = 2 := by simp [w]
        rw [hw2] at hpow
        have : (2 : ℤ) ^ 2 ≤ (2 : ℤ) ^ d := pow_le_pow_right₀ (by norm_num) hd
        linarith
      · exact hcm1 rfl
    · have hc2 : 2 ≤ c.natAbs := by omega
      have hcd_ge : c.natAbs ^ d ≥ 2 * c.natAbs := by
        calc c.natAbs ^ d ≥ c.natAbs ^ 2 := Nat.pow_le_pow_right (by omega) hd
          _ = c.natAbs * c.natAbs := sq _
          _ ≥ 2 * c.natAbs := Nat.mul_le_mul_right _ hc2
      have hw_ge_c : c.natAbs ≤ w.natAbs := by
        have htri : (c ^ d).natAbs ≤ w.natAbs + c.natAbs := by
          have hsub : c ^ d = w - c := by simp [w]
          rw [hsub]
          exact Int.natAbs_sub_le w c
        rw [Int.natAbs_pow] at htri
        omega
      have hwd_gt : c.natAbs < w.natAbs ^ d := by
        calc c.natAbs < 2 * c.natAbs := by omega
          _ ≤ c.natAbs ^ d := hcd_ge
          _ ≤ w.natAbs ^ d := Nat.pow_le_pow_left hw_ge_c d
      omega
  exact dynamical_zsigmondy_poly_uniform hB (by omega : 2 ≤ f.natDegree) h0_1 h0_2 h0_3

end ATGBreakthroughs.Path4
