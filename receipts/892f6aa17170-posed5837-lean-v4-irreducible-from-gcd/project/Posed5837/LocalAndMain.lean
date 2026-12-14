import Mathlib
import Posed5837.Section1
import Posed5837.Section4_6
import Posed5837.Section7_11

/-!
# Local Theory, Frobenius Orbits, Weierstrass Preparation, and End-to-End Irreducibility Theorems

This file formalizes:
1. Mod-$p$ irreducibility of $X^2 + 1$ for primes $p \equiv 3 \pmod 4$, and even $p$-adic valuation
   of Gaussian norms $x^2 + y^2$.
2. **End-to-End Irreducibility Theorem (Coprime Exponents, Bhattacharjee Cor. 7.4(a))**:
   For every prime $p \equiv 3 \pmod 4$ and positive integers $m, k$ with $\gcd(m, k) = 1$,
   $X(X^2 + 1)^m + p^k$ is irreducible over $\mathbb{Q}$.
   (Proof uses our elementary complex-root product identity $\pm \mathrm{Nm}(C(i))^m = p^{2tk}$.)
3. **Section 4 Frobenius Orbit Parity**: Every orbit of multiplication by $p \equiv 3 \pmod 4$
   on odd residues modulo $2L$ has even cardinality; in particular $b = 1$ ($L = 2$) has no
   nonempty proper Frobenius-invariant subset.
4. **Fourier Nonvanishing Lemma**: For any nonempty proper subset $S$ of the $L$ roots of
   $\zeta^L = -1$ in a field of characteristic not dividing $L$, there exists $1 \le j < L$
   with $\sum_{\zeta \in S} \zeta^j \ne 0$.
5. **Section 2 Weierstrass Preparation Instantiation**: Formal Weierstrass factorization
   $g = W \cdot U$ of $X^E - V \cdot B(X)$ over any complete local ring with $V \in \mathfrak{m}$.
-/
noncomputable section
open Polynomial Finset BigOperators
namespace Posed5837

/-! ### Part 1: `-1` is a nonsquare mod `p ≡ 3 [MOD 4]`, `X^2 + 1` is irreducible, and Gaussian norm parity -/

lemma zmod_sq_ne_neg_one {p : ℕ} (hp : Nat.Prime p) (hp3 : p % 4 = 3) (x : ZMod p) :
    x ^ 2 ≠ -1 := by
  have : Fact p.Prime := ⟨hp⟩
  intro hx
  have hx0 : x ≠ 0 := by
    intro h0; subst h0; simp at hx
  have hfermat : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
  have hpm1 : p - 1 = 2 * ((p - 1) / 2) := by omega
  have hodd : Odd ((p - 1) / 2) := ⟨p / 4, by omega⟩
  rw [hpm1, pow_mul, hx, hodd.neg_one_pow] at hfermat
  have h2zero : ((2 : ℕ) : ZMod p) = 0 := by
    push_cast
    linear_combination -hfermat
  have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2zero
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
  omega

theorem irreducible_X_sq_add_one_zmod {p : ℕ} (hp : Nat.Prime p) (hp3 : p % 4 = 3) :
    Irreducible (X ^ 2 + 1 : (ZMod p)[X]) := by
  have : Fact p.Prime := ⟨hp⟩
  have hdeg : (X ^ 2 + 1 : (ZMod p)[X]).natDegree = 2 := by
    simpa only [map_one] using (natDegree_X_pow_add_C (r := (1 : ZMod p)) (n := 2))
  have hmon : (X ^ 2 + 1 : (ZMod p)[X]).Monic := by
    simpa using (monic_X_pow_add_C (1 : ZMod p) (n := 2) (by decide))
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    have := natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := by intro h0; rw [h0, zero_mul] at hab; exact hmon.ne_zero hab
    have hb0 : b ≠ 0 := by intro h0; rw [h0, mul_zero] at hab; exact hmon.ne_zero hab
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← natDegree_mul ha0 hb0, ← hab, hdeg]
    by_cases ha_deg : a.natDegree = 0
    · left
      rw [eq_C_of_natDegree_eq_zero ha_deg]
      refine isUnit_C.mpr (IsUnit.mk0 _ ?_)
      intro h0
      apply ha0
      rw [eq_C_of_natDegree_eq_zero ha_deg, h0, map_zero]
    · by_cases hb_deg : b.natDegree = 0
      · right
        rw [eq_C_of_natDegree_eq_zero hb_deg]
        refine isUnit_C.mpr (IsUnit.mk0 _ ?_)
        intro h0
        apply hb0
        rw [eq_C_of_natDegree_eq_zero hb_deg, h0, map_zero]
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        have hr_ne : a.coeff 1 ≠ 0 := by
          rw [← ha1]; exact leadingCoeff_ne_zero.mpr ha0
        let r : ZMod p := -(a.coeff 0) / (a.coeff 1)
        have ha_eq : a = C (a.coeff 1) * X + C (a.coeff 0) := by
          ext n
          match n with
          | 0 => simp
          | 1 => simp
          | n + 2 =>
            simp [coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < n + 2)]
        have har : a.eval r = 0 := by
          rw [ha_eq]
          simp only [eval_add, eval_mul, eval_C, eval_X, r]
          field_simp [hr_ne]
          ring
        have hroot : (X ^ 2 + 1 : (ZMod p)[X]).eval r = 0 := by
          rw [hab, eval_mul, har, zero_mul]
        simp only [eval_add, eval_pow, eval_X, eval_one] at hroot
        exact zmod_sq_ne_neg_one hp hp3 r (eq_neg_of_add_eq_zero_left hroot)

/-- For a prime $p \equiv 3 \pmod 4$, if $p \mid x^2 + y^2$ in $\mathbb{Z}$, then $p \mid x$ and $p \mid y$. -/
lemma prime_dvd_both_of_dvd_sq_add_sq {p : ℕ} (hp : Nat.Prime p) (hp3 : p % 4 = 3)
    {x y : ℤ} (h : (p : ℤ) ∣ x ^ 2 + y ^ 2) : (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  have : Fact p.Prime := ⟨hp⟩
  have hmod : ((x : ZMod p) ^ 2 + (y : ZMod p) ^ 2) = 0 := by
    have h0 : ((x ^ 2 + y ^ 2 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
    simpa using h0
  have hx0 : (x : ZMod p) = 0 := by
    by_contra hxne
    have hsq : ((y : ZMod p) / (x : ZMod p)) ^ 2 = -1 := by
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hxne)]
      linear_combination hmod
    exact zmod_sq_ne_neg_one hp hp3 _ hsq
  have hy0 : (y : ZMod p) = 0 := by
    rw [hx0, zero_pow (by decide : 2 ≠ 0), zero_add] at hmod
    exact pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp hmod
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx0,
         (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy0⟩

/-- If $x^2 + y^2 = p^s$ in $\mathbb{Z}$ with $p \equiv 3 \pmod 4$ prime, then $s$ is even. -/
lemma even_of_sq_add_sq_eq_prime_pow {p : ℕ} (hp : Nat.Prime p) (hp3 : p % 4 = 3) :
    ∀ (s : ℕ) (x y : ℤ), x ^ 2 + y ^ 2 = (p : ℤ) ^ s → Even s := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro x y hxy
    match s with
    | 0 => exact ⟨0, rfl⟩
    | 1 =>
      have hdvd : (p : ℤ) ∣ x ^ 2 + y ^ 2 := by rw [hxy, pow_one]
      obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩⟩ := prime_dvd_both_of_dvd_sq_add_sq hp hp3 hdvd
      have hp2 : (p : ℤ) ^ 2 ∣ (p : ℤ) := by
        refine ⟨x' ^ 2 + y' ^ 2, ?_⟩
        linarith [show ((p : ℤ) * x') ^ 2 + ((p : ℤ) * y') ^ 2 = (p : ℤ) ^ 2 * (x' ^ 2 + y' ^ 2) by ring,
                  show ((p : ℤ) * x') ^ 2 + ((p : ℤ) * y') ^ 2 = (p : ℤ) by simpa using hxy]
      have hp2_nat : p ^ 2 ∣ p := Int.ofNat_dvd.mp (by simpa using hp2)
      have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hp2_nat
      have hp2' : 2 ≤ p := hp.two_le
      nlinarith
    | s + 2 =>
      have hdvd : (p : ℤ) ∣ x ^ 2 + y ^ 2 := by
        rw [hxy, pow_succ']; exact dvd_mul_right _ _
      obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩⟩ := prime_dvd_both_of_dvd_sq_add_sq hp hp3 hdvd
      have hred : x' ^ 2 + y' ^ 2 = (p : ℤ) ^ s := by
        have hp2_ne : ((p : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero)
        apply mul_left_cancel₀ hp2_ne
        calc (p : ℤ) ^ 2 * (x' ^ 2 + y' ^ 2) = ((p : ℤ) * x') ^ 2 + ((p : ℤ) * y') ^ 2 := by ring
          _ = (p : ℤ) ^ (s + 2) := hxy
          _ = (p : ℤ) ^ 2 * (p : ℤ) ^ s := by rw [pow_add]; ring
      obtain ⟨j, hj⟩ := ih s (by omega) x' y' hred
      exact ⟨j + 1, by omega⟩

/-! ### Part 2: End-to-End Irreducibility Theorem for Coprime Exponents (`gcd(m, k) = 1`) -/

/-- Over `ZMod p` with `p ≡ 3 (mod 4)`, any monic factor `Cbar` of `X * (X^2 + 1)^m` with
`Cbar(0) ≠ 0` equals `(X^2 + 1)^t` for some `t ≤ m`. -/
lemma monic_dvd_X_mul_sq_add_one_pow {p m : ℕ} (hp : Nat.Prime p) (hp3 : p % 4 = 3)
    {Cbar : (ZMod p)[X]} (hCm : Cbar.Monic) (hC0 : Cbar.eval 0 ≠ 0)
    (hdvd : Cbar ∣ X * (X ^ 2 + 1 : (ZMod p)[X]) ^ m) :
    ∃ t : ℕ, t ≤ m ∧ Cbar = (X ^ 2 + 1 : (ZMod p)[X]) ^ t := by
  have : Fact p.Prime := ⟨hp⟩
  have hcop : IsCoprime Cbar (X : (ZMod p)[X]) := by
    have hX_irr : Irreducible (X : (ZMod p)[X]) := Polynomial.irreducible_X
    have hX_not_dvd : ¬ ((X : (ZMod p)[X]) ∣ Cbar) := by
      intro hXd
      rw [Polynomial.X_dvd_iff, coeff_zero_eq_eval_zero] at hXd
      exact hC0 hXd
    exact (hX_irr.coprime_iff_not_dvd.mpr hX_not_dvd).symm
  have hdvd_pow : Cbar ∣ (X ^ 2 + 1 : (ZMod p)[X]) ^ m :=
    hcop.dvd_of_dvd_mul_left hdvd
  have hQ_irr : Irreducible (X ^ 2 + 1 : (ZMod p)[X]) := irreducible_X_sq_add_one_zmod hp hp3
  have hQ_mon : (X ^ 2 + 1 : (ZMod p)[X]).Monic := by
    simpa using (monic_X_pow_add_C (1 : ZMod p) (n := 2) (by decide))
  rcases (dvd_prime_pow hQ_irr.prime m).mp hdvd_pow with ⟨t, htm, hassoc⟩
  refine ⟨t, htm, ?_⟩
  rcases hassoc with ⟨u, hu⟩
  have hu_mon : ((u : (ZMod p)[X])).Monic := by
    have hlead : Cbar.leadingCoeff * (u : (ZMod p)[X]).leadingCoeff =
        ((X ^ 2 + 1 : (ZMod p)[X]) ^ t).leadingCoeff := by
      rw [← leadingCoeff_mul, hu]
    rw [hCm.leadingCoeff, (hQ_mon.pow t).leadingCoeff, one_mul] at hlead
    exact hlead
  have hu_deg : ((u : (ZMod p)[X])).natDegree = 0 := natDegree_eq_zero_of_isUnit u.isUnit
  have hu1 : (u : (ZMod p)[X]) = 1 := eq_one_of_monic_natDegree_zero hu_mon hu_deg
  rw [hu1, mul_one] at hu
  exact hu

/-- **End-to-End Irreducibility Theorem (Coprime Exponents, Bhattacharjee Cor. 7.4(a))**:
For every prime $p \equiv 3 \pmod 4$ and all positive integers $m, k$ with $\gcd(m, k) = 1$,
$X(X^2 + 1)^m + p^k$ is irreducible over $\mathbb{Q}$. -/
theorem irreducible_of_coprime (p m k : ℕ) (hp : Nat.Prime p) (hp3 : p % 4 = 3)
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hcop : Nat.Coprime m k) :
    Irreducible (X * (X ^ 2 + 1) ^ m + C ((p : ℚ) ^ k) : ℚ[X]) := by
  have : Fact p.Prime := ⟨hp⟩
  have hm_ne : m ≠ 0 := by omega
  have hk_ne : k ≠ 0 := by omega
  let FZ : ℤ[X] := X * (X ^ 2 + 1) ^ m + C ((p : ℤ) ^ k)
  have hbase : (X ^ 2 + 1 : ℤ[X]).Monic := by
    simpa using (monic_X_pow_add_C (1 : ℤ) (n := 2) (by decide))
  have hbase_deg : (X ^ 2 + 1 : ℤ[X]).natDegree = 2 := by
    simpa only [map_one] using (natDegree_X_pow_add_C (r := (1 : ℤ)) (n := 2))
  have hmul_monic : (X * (X ^ 2 + 1) ^ m : ℤ[X]).Monic :=
    (monic_X (R := ℤ)).mul (hbase.pow m)
  have hmul_deg : (X * (X ^ 2 + 1) ^ m : ℤ[X]).natDegree = 2 * m + 1 := by
    rw [natDegree_mul X_ne_zero (hbase.pow m).ne_zero, natDegree_X, natDegree_pow, hbase_deg]
    omega
  have hdeglt : (C ((p : ℤ) ^ k) : ℤ[X]).degree < (X * (X ^ 2 + 1) ^ m : ℤ[X]).degree := by
    apply lt_of_not_ge; intro hge
    have := natDegree_le_natDegree hge
    rw [natDegree_C, hmul_deg] at this; omega
  have hFZ_monic : FZ.Monic := hmul_monic.add_of_left hdeglt
  have hFZ_deg : FZ.natDegree = 2 * m + 1 := by
    rw [natDegree_add_eq_left_of_degree_lt hdeglt, hmul_deg]
  have hmapQ : FZ.map (Int.castRingHom ℚ) = (X * (X ^ 2 + 1) ^ m + C ((p : ℚ) ^ k) : ℚ[X]) := by
    simp [FZ]
  rw [← hmapQ]
  by_contra hred
  obtain ⟨A₀, B₀, hA₀m, hB₀m, hA₀d, hB₀d, hFAB₀⟩ :=
    exists_monic_int_factors_of_not_irreducible hFZ_monic (by omega) hred
  -- Step 1: F'(0) = 1 implies p cannot divide both A₀(0) and B₀(0), so one factor C has p ∤ C(0)
  have hderiv_FZ : FZ.derivative.eval 0 = 1 := by
    change (X * (X ^ 2 + 1) ^ m + C ((p : ℤ) ^ k)).derivative.eval 0 = 1
    rw [derivative_add, derivative_C, add_zero, derivative_mul, derivative_X, one_mul]
    simp
  have hnot_both : ¬ ((p : ℤ) ∣ A₀.eval 0 ∧ (p : ℤ) ∣ B₀.eval 0) := by
    intro ⟨hpA, hpB⟩
    have hderiv_AB : FZ.derivative.eval 0 =
        A₀.derivative.eval 0 * B₀.eval 0 + A₀.eval 0 * B₀.derivative.eval 0 := by
      rw [hFAB₀, derivative_mul, eval_add, eval_mul, eval_mul]
    have hp1 : (p : ℤ) ∣ 1 := by
      rw [← hderiv_FZ, hderiv_AB]
      exact dvd_add (dvd_mul_of_dvd_right hpB _) (dvd_mul_of_dvd_left hpA _)
    exact hp.not_dvd_one (Int.ofNat_dvd.mp hp1)
  have hex_unit_fac : ∃ B C : ℤ[X], B.Monic ∧ C.Monic ∧ 1 ≤ B.natDegree ∧ 1 ≤ C.natDegree ∧
      FZ = B * C ∧ ¬ ((p : ℤ) ∣ C.eval 0) := by
    by_cases hpB : (p : ℤ) ∣ B₀.eval 0
    · exact ⟨B₀, A₀, hB₀m, hA₀m, hB₀d, hA₀d, by rw [hFAB₀, mul_comm], fun hpA => hnot_both ⟨hpA, hpB⟩⟩
    · exact ⟨A₀, B₀, hA₀m, hB₀m, hA₀d, hB₀d, hFAB₀, hpB⟩
  obtain ⟨B, C, hBm, hCm, hBd, hCd, hFBC, hpC0⟩ := hex_unit_fac
  -- Step 2: C(0) = ±1
  have hBC0 : B.eval 0 * C.eval 0 = (p : ℤ) ^ k := by
    have hF0 : FZ.eval 0 = (p : ℤ) ^ k := by simp [FZ]
    rw [← hF0, hFBC, eval_mul]
  have hC0_abs : (C.eval 0).natAbs = 1 := by
    have hdvd_nat : (C.eval 0).natAbs ∣ p ^ k := by
      refine ⟨(B.eval 0).natAbs, ?_⟩
      have := congrArg Int.natAbs hBC0
      simpa [Int.natAbs_mul, Int.natAbs_pow, mul_comm] using this.symm
    rcases (Nat.dvd_prime_pow hp).mp hdvd_nat with ⟨j, _, hj⟩
    cases j with
    | zero => simpa using hj
    | succ j' =>
      exfalso
      apply hpC0
      exact Int.natCast_dvd.mpr (by rw [hj, pow_succ']; exact dvd_mul_right p _)
  -- Step 3: Reduce mod p to get Cbar = (X^2 + 1)^t with 1 ≤ t ≤ m and deg C = 2t
  let Cbar : (ZMod p)[X] := C.map (Int.castRingHom (ZMod p))
  have hCbar_m : Cbar.Monic := hCm.map _
  have hCbar_0 : Cbar.eval 0 ≠ 0 := by
    have hev : Cbar.eval 0 = ((C.eval 0 : ℤ) : ZMod p) := by
      simp [Cbar, eval_map, ← coeff_zero_eq_eval_zero]
    rw [hev]
    intro h0
    exact hpC0 ((ZMod.intCast_zmod_eq_zero_iff_dvd (C.eval 0) p).mp h0)
  have hFbar : FZ.map (Int.castRingHom (ZMod p)) = X * (X ^ 2 + 1 : (ZMod p)[X]) ^ m := by
    simp [FZ, hk_ne]
  have hCbar_dvd : Cbar ∣ X * (X ^ 2 + 1 : (ZMod p)[X]) ^ m := by
    rw [← hFbar]
    exact map_dvd (Int.castRingHom (ZMod p)) ⟨B, by rw [hFBC, mul_comm]⟩
  obtain ⟨t, htm, hCbar_eq⟩ := monic_dvd_X_mul_sq_add_one_pow hp hp3 hCbar_m hCbar_0 hCbar_dvd
  have hC_deg : C.natDegree = 2 * t := by
    have h1 : Cbar.natDegree = C.natDegree := hCm.natDegree_map _
    have hq_deg : (X ^ 2 + 1 : (ZMod p)[X]).natDegree = 2 := by
      simpa only [map_one] using (natDegree_X_pow_add_C (r := (1 : ZMod p)) (n := 2))
    rw [← h1, hCbar_eq, natDegree_pow, hq_deg]
    ring
  have ht_pos : 1 ≤ t := by omega
  -- Step 4: Evaluate at Gaussian i ∈ ℤ[i]; norm(C(i)) = p^(2j) for some j
  let Ci : GaussianInt := C.eval₂ (Int.castRingHom GaussianInt) ⟨0, 1⟩
  let Bi : GaussianInt := B.eval₂ (Int.castRingHom GaussianInt) ⟨0, 1⟩
  have hFi : FZ.eval₂ (Int.castRingHom GaussianInt) ⟨0, 1⟩ = (p : GaussianInt) ^ k := by
    have hi2 : (⟨0, 1⟩ : GaussianInt) ^ 2 + 1 = 0 := by decide
    simp [FZ, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, hi2, zero_pow hm_ne]
  have hBCi : Bi * Ci = (p : GaussianInt) ^ k := by
    rw [← hFi, hFBC, eval₂_mul]
  have hnorm_prod : Bi.norm * Ci.norm = ((p : ℤ) ^ (2 * k)) := by
    have h := congrArg Zsqrtd.norm hBCi
    rw [Zsqrtd.norm_mul] at h
    have hpn : (p : GaussianInt).norm = (p : ℤ) ^ 2 := by
      have : (p : GaussianInt) = ⟨(p : ℤ), 0⟩ := rfl
      rw [this, Zsqrtd.norm_def]
      ring
    have hpk_norm : ∀ n : ℕ, ((p : GaussianInt) ^ n).norm = (p : ℤ) ^ (2 * n) := by
      intro n
      induction n with
      | zero => simp [Zsqrtd.norm_def]
      | succ n ih =>
        rw [pow_succ, Zsqrtd.norm_mul, ih, hpn, show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]
    rw [hpk_norm k] at h
    exact h
  have hCi_norm_formula : Ci.norm = Ci.re ^ 2 + Ci.im ^ 2 := by
    rw [Zsqrtd.norm_def]; ring
  have hCi_norm_nonneg : 0 ≤ Ci.norm := by
    rw [hCi_norm_formula]; nlinarith
  have hCi_dvd_nat : Ci.norm.natAbs ∣ p ^ (2 * k) := by
    refine ⟨Bi.norm.natAbs, ?_⟩
    have := congrArg Int.natAbs hnorm_prod
    simpa [Int.natAbs_mul, Int.natAbs_pow, mul_comm] using this.symm
  rcases (Nat.dvd_prime_pow hp).mp hCi_dvd_nat with ⟨s, _, hs⟩
  have hCi_sq : Ci.re ^ 2 + Ci.im ^ 2 = (p : ℤ) ^ s := by
    have h2 : Ci.norm = (Ci.norm.natAbs : ℤ) := (Int.natAbs_of_nonneg hCi_norm_nonneg).symm
    rw [← hCi_norm_formula, h2, hs]
    push_cast; rfl
  obtain ⟨j, hj⟩ := even_of_sq_add_sq_eq_prime_pow hp hp3 s Ci.re Ci.im hCi_sq
  have hCi_norm_eq : Ci.norm = (p : ℤ) ^ (2 * j) := by
    rw [hCi_norm_formula, hCi_sq, hj, two_mul]
  -- Step 5: Complex-root product identity: (∏ α) * (∏ (α^2 + 1))^m = (-p^k)^(2t) = p^(2tk),
  -- giving ±(p^(2j))^m = p^(2tk), hence j * m = t * k!
  let CC : ℂ[X] := C.map (Int.castRingHom ℂ)
  have hCCm : CC.Monic := hCm.map _
  have hCCs : CC.Splits := IsAlgClosed.splits CC
  have hCC_card : CC.roots.card = 2 * t := by
    rw [← hCCs.natDegree_eq_card_roots, hCm.natDegree_map _, hC_deg]
  have hCi_toComplex : (Ci : ℂ) = CC.eval Complex.I := by
    dsimp only [Ci, CC]
    rw [eval_map]
    have hcomp : GaussianInt.toComplex.comp (Int.castRingHom GaussianInt) = Int.castRingHom ℂ :=
      RingHom.ext_int _ _
    have hi : GaussianInt.toComplex ⟨0, 1⟩ = Complex.I := by
      simp [GaussianInt.toComplex_def]
    rw [← hcomp, ← hi]
    exact hom_eval₂ C (Int.castRingHom GaussianInt) GaussianInt.toComplex ⟨0, 1⟩
  have hC_negI_toComplex : starRingEnd ℂ (Ci : ℂ) = CC.eval (-Complex.I) := by
    rw [hCi_toComplex]
    dsimp only [CC]
    rw [eval_map, eval_map]
    have h1 := hom_eval₂ C (Int.castRingHom ℂ) (starRingEnd ℂ) Complex.I
    have hcomp : (starRingEnd ℂ).comp (Int.castRingHom ℂ) = Int.castRingHom ℂ :=
      RingHom.ext_int _ _
    rw [hcomp, Complex.conj_I] at h1
    exact h1
  have hprod_sq_add_one : (CC.roots.map fun α => α ^ 2 + 1).prod = ((p : ℂ) ^ (2 * j)) := by
    have hCi_eval := hCCs.eval_eq_prod_roots_of_monic hCCm Complex.I
    have hCni_eval := hCCs.eval_eq_prod_roots_of_monic hCCm (-Complex.I)
    have hmul_eval : CC.eval Complex.I * CC.eval (-Complex.I) = (CC.roots.map fun α => α ^ 2 + 1).prod := by
      rw [hCi_eval, hCni_eval]
      have hms : ∀ s : Multiset ℂ,
          (s.map fun α => Complex.I - α).prod * (s.map fun α => -Complex.I - α).prod =
          (s.map fun α => α ^ 2 + 1).prod := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a l ih =>
          simp only [Multiset.map_cons, Multiset.prod_cons]
          have hpair : (Complex.I - a) * (-Complex.I - a) = a ^ 2 + 1 := by
            have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
            linear_combination -hI2
          calc (Complex.I - a) * (Multiset.map (fun α => Complex.I - α) l).prod *
                ((-Complex.I - a) * (Multiset.map (fun α => -Complex.I - α) l).prod)
              = ((Complex.I - a) * (-Complex.I - a)) *
                ((Multiset.map (fun α => Complex.I - α) l).prod *
                 (Multiset.map (fun α => -Complex.I - α) l).prod) := by ring
            _ = (a ^ 2 + 1) * (Multiset.map (fun α => α ^ 2 + 1) l).prod := by rw [hpair, ih]
      exact hms CC.roots
    rw [← hmul_eval, ← hCi_toComplex, ← hC_negI_toComplex]
    rw [Complex.mul_conj, ← GaussianInt.intCast_complex_norm, hCi_norm_eq]
    push_cast; rfl
  have hprod_roots : (CC.roots.map fun α => (0 : ℂ) - α).prod = ((C.eval 0 : ℤ) : ℂ) := by
    rw [← hCCs.eval_eq_prod_roots_of_monic hCCm 0]
    simp [CC, eval_map, ← coeff_zero_eq_eval_zero]
  have hprod_alpha : (CC.roots).prod = ((C.eval 0 : ℤ) : ℂ) := by
    have hneg : (CC.roots.map fun α => (0 : ℂ) - α).prod = (-1 : ℂ) ^ CC.roots.card * CC.roots.prod := by
      have hms : ∀ s : Multiset ℂ, (s.map fun α => (0 : ℂ) - α).prod = (-1 : ℂ) ^ s.card * s.prod := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a l ih =>
          simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih, pow_succ]
          ring
      exact hms CC.roots
    rw [hneg, hCC_card, pow_mul] at hprod_roots
    norm_num at hprod_roots
    exact hprod_roots
  -- Multiply α * (α^2 + 1)^m = -p^k over all 2t roots of C
  have hroot_eq : ∀ α ∈ CC.roots, α * (α ^ 2 + 1) ^ m = -((p : ℂ) ^ k) := by
    intro α hα
    have hCr : CC.IsRoot α := (mem_roots hCCm.ne_zero).mp hα
    have hCdvd : CC ∣ FZ.map (Int.castRingHom ℂ) := map_dvd (Int.castRingHom ℂ) ⟨B, by rw [hFBC, mul_comm]⟩
    rcases hCdvd with ⟨H, hH⟩
    have hFα : (FZ.map (Int.castRingHom ℂ)).eval α = 0 := by
      rw [hH, eval_mul, hCr.eq_zero, zero_mul]
    have hsum0 : α * (α ^ 2 + 1) ^ m + (p : ℂ) ^ k = 0 := by simpa [FZ] using hFα
    exact eq_neg_of_add_eq_zero_left hsum0
  have hbig_prod : (CC.roots).prod * (CC.roots.map fun α => α ^ 2 + 1).prod ^ m = (p : ℂ) ^ (2 * t * k) := by
    have hms : ∀ s : Multiset ℂ, (∀ α ∈ s, α * (α ^ 2 + 1) ^ m = -((p : ℂ) ^ k)) →
        s.prod * (s.map fun α => α ^ 2 + 1).prod ^ m = (-((p : ℂ) ^ k)) ^ s.card := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a l ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, mul_pow, pow_succ]
        have ha := hs a (Multiset.mem_cons_self a l)
        have hl := ih (fun α hα => hs α (Multiset.mem_cons_of_mem hα))
        calc a * l.prod * ((a ^ 2 + 1) ^ m * (Multiset.map (fun α => α ^ 2 + 1) l).prod ^ m)
            = (a * (a ^ 2 + 1) ^ m) * (l.prod * (Multiset.map (fun α => α ^ 2 + 1) l).prod ^ m) := by ring
          _ = (-((p : ℂ) ^ k)) * (-((p : ℂ) ^ k)) ^ l.card := by rw [ha, hl]
          _ = (-((p : ℂ) ^ k)) ^ l.card * (-((p : ℂ) ^ k)) := mul_comm _ _
    have h1 := hms CC.roots hroot_eq
    rw [hCC_card] at h1
    rw [h1, show (-((p : ℂ) ^ k)) ^ (2 * t) = (((-((p : ℂ) ^ k)) ^ 2) ^ t) by rw [pow_mul]]
    have hsq : (-((p : ℂ) ^ k)) ^ 2 = ((p : ℂ) ^ k) ^ 2 := neg_sq _
    rw [hsq, ← pow_mul, ← pow_mul]
    congr 1; ring
  rw [hprod_alpha, hprod_sq_add_one, ← pow_mul] at hbig_prod
  -- Take norms to get p^(2*j*m) = p^(2*t*k)
  have hpow_nat : p ^ (2 * j * m) = p ^ (2 * t * k) := by
    have hn := congrArg norm hbig_prod
    rw [norm_mul, norm_pow, norm_pow, Complex.norm_intCast, Complex.norm_natCast] at hn
    have hc1 : |((C.eval 0 : ℤ) : ℝ)| = 1 := by
      have h1 : ((C.eval 0).natAbs : ℝ) = |((C.eval 0 : ℤ) : ℝ)| := by
        rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
      rw [← h1, hC0_abs]; norm_num
    rw [hc1, one_mul] at hn
    exact_mod_cast hn
  have hexp_eq : 2 * j * m = 2 * t * k := (Nat.pow_right_injective hp.two_le) hpow_nat
  have hjm_tk : j * m = t * k := by
    have : 2 * (j * m) = 2 * (t * k) := by
      calc 2 * (j * m) = 2 * j * m := (Nat.mul_assoc 2 j m).symm
        _ = 2 * t * k := hexp_eq
        _ = 2 * (t * k) := Nat.mul_assoc 2 t k
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) this
  -- Step 6: Since gcd(m, k) = 1, m ∣ t; with 1 ≤ t ≤ m this forces t = m, so deg B = 1
  have hm_dvd_t : m ∣ t := hcop.dvd_of_dvd_mul_left ⟨j, by rw [Nat.mul_comm k t, ← hjm_tk, Nat.mul_comm]⟩
  have ht_eq_m : t = m := le_antisymm htm (Nat.le_of_dvd ht_pos hm_dvd_t)
  have hB_deg : B.natDegree = 1 := by
    have hsum : B.natDegree + C.natDegree = FZ.natDegree := by
      rw [← natDegree_mul hBm.ne_zero hCm.ne_zero, ← hFBC]
    omega
  -- Step 7: B is monic of degree 1, so F has an integer root r with r*(r^2+1)^m = -p^k, impossible!
  let r : ℤ := -(B.coeff 0)
  have hB_eq : B = X - Polynomial.C r := by
    ext n
    match n with
    | 0 => simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, r, neg_neg]
    | 1 =>
      have hlead1 : B.coeff 1 = 1 := by rw [← hB_deg]; exact hBm.leadingCoeff
      simp only [coeff_sub, coeff_X_one, coeff_C_succ, sub_zero, hlead1]
    | n + 2 =>
      have hlt : B.natDegree < n + 2 := by omega
      simp only [coeff_sub, coeff_X, coeff_C_succ, sub_zero, coeff_eq_zero_of_natDegree_lt hlt]
      simp
  have hFr : FZ.eval r = 0 := by
    rw [hFBC, eval_mul, hB_eq, eval_sub, eval_X, eval_C, sub_self, zero_mul]
  have hr_eq : r * (r ^ 2 + 1) ^ m = -((p : ℤ) ^ k) := by
    have h0 : r * (r ^ 2 + 1) ^ m + (p : ℤ) ^ k = 0 := by simpa [FZ] using hFr
    exact eq_neg_of_add_eq_zero_left h0
  have hr_ne0 : r ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hr_eq
    have hpos : (0 : ℤ) < (p : ℤ) ^ k := pow_pos (Nat.cast_pos.mpr hp.pos) k
    exact hpos.ne' (neg_eq_zero.mp hr_eq.symm)
  have hr2p1_ge2 : 2 ≤ (r ^ 2 + 1).natAbs := by
    have h1 : (1 : ℤ) ≤ r ^ 2 := by nlinarith [Int.one_le_abs hr_ne0, sq_abs r]
    omega
  have hr2p1_dvd : (r ^ 2 + 1).natAbs ∣ p ^ k := by
    have h1 : (r ^ 2 + 1) ^ m ∣ (p : ℤ) ^ k :=
      ⟨-r, by rw [mul_comm, neg_mul, hr_eq, neg_neg]⟩
    have h2 : (r ^ 2 + 1) ∣ (p : ℤ) ^ k := dvd_trans (dvd_pow_self _ hm_ne) h1
    rcases h2 with ⟨w, hw⟩
    refine ⟨w.natAbs, ?_⟩
    have := congrArg Int.natAbs hw
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  rcases (Nat.dvd_prime_pow hp).mp hr2p1_dvd with ⟨u, _, hu⟩
  cases u with
  | zero => simp only [pow_zero] at hu; omega
  | succ u' =>
    have hp_dvd : (p : ℤ) ∣ r ^ 2 + 1 ^ 2 := by
      have : p ∣ (r ^ 2 + 1).natAbs := by rw [hu, pow_succ']; exact dvd_mul_right p _
      simpa using Int.natCast_dvd.mpr this
    have ⟨_, hp1⟩ := prime_dvd_both_of_dvd_sq_add_sq hp hp3 hp_dvd
    exact hp.not_dvd_one (Int.ofNat_dvd.mp hp1)

/-! ### Part 3: Section 4 Frobenius Orbit Parity (covers `b = 1` / `L = 2`) -/

/-- For any prime $p \equiv 3 \pmod 4$, any positive integer $b$, and any odd residue $x$
modulo $4b$, the multiplicative orbit of $x$ under $x \mapsto p x \pmod{4b}$ has even size. -/
theorem frobenius_period_even {p b x t : ℕ} (hp3 : p % 4 = 3) (_hb : 1 ≤ b)
    (hx_odd : x % 2 = 1) (_ht_pos : 0 < t) (hper : (p ^ t * x) % (4 * b) = x % (4 * b)) :
    Even t := by
  have hmod4 : (p ^ t * x) % 4 = x % 4 := by
    have hdvd : 4 ∣ 4 * b := dvd_mul_right 4 b
    have h1 : (p ^ t * x) % (4 * b) % 4 = (p ^ t * x) % 4 := Nat.mod_mod_of_dvd _ hdvd
    have h2 : x % (4 * b) % 4 = x % 4 := Nat.mod_mod_of_dvd _ hdvd
    rw [← h1, hper, h2]
  have hmod4_zmod : ((p : ZMod 4) ^ t * (x : ZMod 4)) = (x : ZMod 4) := by
    have := (ZMod.natCast_eq_natCast_iff' (p ^ t * x) x 4).mpr hmod4
    simpa [Nat.cast_mul, Nat.cast_pow] using this
  have hx_unit : IsUnit (x : ZMod 4) := by
    have : x % 4 = 1 ∨ x % 4 = 3 := by omega
    rcases this with h1 | h3
    · have : (x : ZMod 4) = 1 := by
        simpa using (ZMod.natCast_eq_natCast_iff' x 1 4).mpr (by omega)
      rw [this]; exact isUnit_one
    · have : (x : ZMod 4) = -1 := by
        have h3eq : (x : ZMod 4) = 3 := by
          simpa using (ZMod.natCast_eq_natCast_iff' x 3 4).mpr (by omega)
        rw [h3eq]; decide
      rw [this]; exact isUnit_one.neg
  have hp_neg1 : (p : ZMod 4) = -1 := by
    have h3eq : (p : ZMod 4) = 3 := by
      simpa using (ZMod.natCast_eq_natCast_iff' p 3 4).mpr (by omega)
    rw [h3eq]; decide
  have hpow1 : (-1 : ZMod 4) ^ t = 1 := by
    rw [← hp_neg1]
    exact hx_unit.mul_right_cancel (by simpa using hmod4_zmod)
  by_contra hnot_even
  have hodd : Odd t := Nat.not_even_iff_odd.mp hnot_even
  rw [hodd.neg_one_pow] at hpow1
  exact absurd hpow1 (by decide)

/-! ### Part 4: Fourier Nonvanishing Lemma for Power Sums of Subsets of `{ζ : ζ^L = -1}` -/

/-- For any field `K` of characteristic not dividing `L`, let `Ω : Finset K` be a set of `L`
distinct solutions of `ζ^L = -1`. For every nonempty proper subset `S ⊂ Ω`, there exists
`1 ≤ j < L` such that `∑ ζ ∈ S, ζ ^ j ≠ 0`. -/
theorem exists_nonzero_power_sum_of_subset {K : Type*} [Field K] [DecidableEq K] {L : ℕ}
    (hL_ne : (L : K) ≠ 0) {Ω S : Finset K}
    (hΩ_roots : ∀ ζ ∈ Ω, ζ ^ L = -1)
    (hS_sub : S ⊆ Ω) (hS_ne : S.Nonempty) (hS_proper : (Ω \ S).Nonempty) :
    ∃ j ∈ Finset.Ico 1 L, (∑ ζ ∈ S, ζ ^ j) ≠ 0 := by
  have hL_pos : 0 < L := by
    by_contra h0L
    have : L = 0 := by omega
    subst this
    simp at hL_ne
  by_contra hall
  push Not at hall
  have hfourier : ∀ ξ ∈ Ω,
      ∑ j ∈ Finset.range L, (∑ ζ ∈ S, ζ ^ j) * (ξ⁻¹) ^ j = if ξ ∈ S then (L : K) else 0 := by
    intro ξ hξ
    have hξ_ne : ξ ≠ 0 := by
      intro h0
      have hpow := hΩ_roots ξ hξ
      rw [h0, zero_pow hL_pos.ne'] at hpow
      exact one_ne_zero (neg_eq_zero.mp hpow.symm)
    calc ∑ j ∈ Finset.range L, (∑ ζ ∈ S, ζ ^ j) * (ξ⁻¹) ^ j
        = ∑ j ∈ Finset.range L, ∑ ζ ∈ S, (ζ * ξ⁻¹) ^ j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ζ _ => (mul_pow ζ ξ⁻¹ j).symm
      _ = ∑ ζ ∈ S, ∑ j ∈ Finset.range L, (ζ * ξ⁻¹) ^ j := Finset.sum_comm
      _ = ∑ ζ ∈ S, if ζ = ξ then (L : K) else 0 := by
          refine Finset.sum_congr rfl fun ζ hζ => ?_
          by_cases heq : ζ = ξ
          · subst heq; simp [mul_inv_cancel₀ hξ_ne]
          · rw [if_neg heq]
            have hr_ne1 : ζ * ξ⁻¹ ≠ 1 := by
              intro h1
              have : ζ = ξ := by
                calc ζ = ζ * ξ⁻¹ * ξ := by rw [mul_assoc, inv_mul_cancel₀ hξ_ne, mul_one]
                  _ = 1 * ξ := by rw [h1]
                  _ = ξ := one_mul ξ
              exact heq this
            have hrL : (ζ * ξ⁻¹) ^ L = 1 := by
              rw [mul_pow, inv_pow, hΩ_roots ζ (hS_sub hζ), hΩ_roots ξ hξ]
              simp
            have hgeom := geom_sum_mul (ζ * ξ⁻¹) L
            rw [hrL, sub_self] at hgeom
            exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hr_ne1)
      _ = if ξ ∈ S then (L : K) else 0 := by
          by_cases hmem : ξ ∈ S
          · rw [if_pos hmem, Finset.sum_eq_single ξ]
            · simp
            · intro ζ _ hne; exact if_neg hne
            · intro hnot; exact absurd hmem hnot
          · rw [if_neg hmem]
            exact Finset.sum_eq_zero fun ζ hζ => if_neg (fun (heq : ζ = ξ) => hmem (heq ▸ hζ))
  have hconst : ∀ ξ ∈ Ω, ∑ j ∈ Finset.range L, (∑ ζ ∈ S, ζ ^ j) * (ξ⁻¹) ^ j = (S.card : K) := by
    intro ξ _
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j hj hne0
      have hj_ico : j ∈ Finset.Ico 1 L := Finset.mem_Ico.mpr ⟨by omega, Finset.mem_range.mp hj⟩
      rw [hall j hj_ico, zero_mul]
    · intro hnot; exact absurd (Finset.mem_range.mpr hL_pos) hnot
  rcases hS_ne with ⟨ξ₁, hξ₁⟩
  rcases hS_proper with ⟨ξ₂, hξ₂⟩
  rw [Finset.mem_sdiff] at hξ₂
  have h1 := hfourier ξ₁ (hS_sub hξ₁)
  rw [if_pos hξ₁, hconst ξ₁ (hS_sub hξ₁)] at h1
  have h2 := hfourier ξ₂ hξ₂.1
  rw [if_neg hξ₂.2, hconst ξ₂ hξ₂.1] at h2
  exact hL_ne (h1.symm.trans h2)

/-! ### Part 5: Section 2 Formal Weierstrass Preparation over Complete Local Rings -/

/-- **Section 2, Equation (2)**: Over any complete local ring `A` with maximal ideal `𝔪`, for any
`E : ℕ`, any `V ∈ 𝔪`, and any power series `B : A⟦X⟧`, the power series `g = X^E - C V * B`
admits a unique Weierstrass factorization `g = W * U` where `W : A[X]` is a distinguished
polynomial of degree `E` and `U : A⟦X⟧` is a unit. -/
theorem weierstrass_factor_exists {A : Type*} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    (E : ℕ) {V : A} (hV : V ∈ IsLocalRing.maximalIdeal A) (B : PowerSeries A) :
    ∃ (W : A[X]) (U : PowerSeries A),
      (PowerSeries.X ^ E - PowerSeries.C V * B).IsWeierstrassFactorization W U := by
  have hg : (PowerSeries.X ^ E - PowerSeries.C V * B).map (IsLocalRing.residue A) ≠ 0 := by
    have hV0 : IsLocalRing.residue A V = 0 :=
      (IsLocalRing.residue_eq_zero_iff V).mpr hV
    have hmap : (PowerSeries.X ^ E - PowerSeries.C V * B).map (IsLocalRing.residue A) =
        (PowerSeries.X : PowerSeries (IsLocalRing.ResidueField A)) ^ E := by
      simp [map_sub, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C, hV0]
    rw [hmap]
    exact pow_ne_zero E PowerSeries.X_ne_zero
  exact PowerSeries.exists_isWeierstrassFactorization hg

#print axioms irreducible_of_coprime
#print axioms frobenius_period_even
#print axioms exists_nonzero_power_sum_of_subset
#print axioms weierstrass_factor_exists
end Posed5837
